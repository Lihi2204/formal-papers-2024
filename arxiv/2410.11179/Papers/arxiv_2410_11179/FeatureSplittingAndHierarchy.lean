module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kola Ayonrinde, Michael T. Pearce, Lee
   Sharkey, "Interpretability as Compression: Reconsidering SAE Explanations of Neural
   Activations with MDL-SAEs", arXiv:2410.11179 (v1), https://arxiv.org/abs/2410.11179. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.DeletionChannel.Capacity

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Feature Splitting Phase Boundary and Hierarchical Coding Description Length

This module formalizes the binary-feature coding models of Sections 6 and 7 of
Ayonrinde, Pearce, and Sharkey (`arXiv:2410.11179v1`), comparing $L_0$ sparsity against
base-$2$ Bernoulli description length $DL = \sum_i H_2(p_i)$:

1. **Feature splitting (`TwoBooleanFeatureLaw`)**:
   models a joint distribution over two Boolean features $A, B$ with marginal activations
   $p_A, p_B$ and joint activation $p_{AB}$ satisfying Fréchet–Hoeffding bounds
   $\max(0, p_A + p_B - 1) \le p_{AB} \le \min(p_A, p_B)$. Splitting $A \wedge B$ into a third
   mutually exclusive feature strictly lowers expected sparsity ($L_0^{(3)} = p_A + p_B - p_{AB}
   < p_A + p_B = L_0^{(2)}$ whenever $p_{AB} > 0$), yet increases description length whenever
   $0 < p_{AB} \le p_A p_B$ (non-positive Pearson correlation $\rho \le 0$). For equal marginals
   $p_A = p_B = p \in (0, 1)$, strict concavity of $c \mapsto 2 H_2(p - c) + H_2(c)$ yields a
   unique phase boundary $c^* \in (p^2, p)$ (corresponding to a correlation threshold $\rho_0 < 1$)
   separating the non-splitting regime from the splitting regime.
2. **Hierarchical features (`HierarchicalBooleanFeatureLaw`)**:
   models nested features $B \implies A$ parameterized by $p_A \in [0, 1]$ and conditional
   probability $p_{B \mid A} \in [0, 1]$ with $p_B = p_A p_{B \mid A}$. Although conditional
   hierarchical coding has higher expected active-feature count ($L_0^{\mathrm{hier}} = p_A + p_B >
   p_A = L_0^{\mathrm{sep}}$ for $p_A, p_{B \mid A} > 0$), concavity of $x \mapsto -x \log x$
   implies $DL_{\mathrm{hier}} = H_2(p_A) + p_A H_2(p_{B \mid A}) \le H_2(p_A - p_B) + H_2(p_B)
   = DL_{\mathrm{sep}}$ everywhere, with strict inequality whenever $0 < p_A$ and
   $0 < p_{B \mid A} < 1$.

## Main declarations

* `Papers.arxiv_2410_11179.TwoBooleanFeatureLaw`: joint probability law of two Boolean features
  with marginals `pA`, `pB` and joint probability `pAB`.
* `Papers.arxiv_2410_11179.TwoBooleanFeatureLaw.noSplitDL_lt_splitDL_of_le_prod`,
  `Papers.arxiv_2410_11179.TwoBooleanFeatureLaw.noSplitDL_lt_splitDL_of_nonpos_corr`:
  description-length dominance of the unsplit two-feature code when $0 < p_{AB} \le p_A p_B$
  ($\rho \le 0$).
* `Papers.arxiv_2410_11179.exists_unique_symmetric_phase_boundary`,
  `Papers.arxiv_2410_11179.exists_corr_threshold_splitDL_lt_noSplitDL`:
  existence and uniqueness of the symmetric phase boundary $c^* \in (p^2, p)$ and high-correlation
  splitting threshold $\rho_0 < 1$.
* `Papers.arxiv_2410_11179.HierarchicalBooleanFeatureLaw`: joint probability law of a parent
  feature $A$ and child feature $B \implies A$ parameterized by $p_A$ and $p_{B \mid A}$.
* `Papers.arxiv_2410_11179.HierarchicalBooleanFeatureLaw.hierarchicalDL_le_separateDL`,
  `Papers.arxiv_2410_11179.HierarchicalBooleanFeatureLaw.hierarchicalDL_lt_separateDL`:
  universal description-length dominance $DL_{\mathrm{hier}} \le DL_{\mathrm{sep}}$ and strict
  inequality on the non-degenerate interior.

## Source correspondence

* `main.tex`, Section 6:
  `TwoBooleanFeatureLaw`, `splitSparsity_eq`, `splitSparsity_lt_noSplitSparsity`,
  `noSplitDL_lt_splitDL_of_le_prod`, `noSplitDL_lt_splitDL_of_nonpos_corr`,
  `splitDL_lt_noSplitDL_of_perfect_corr`, `exists_unique_symmetric_phase_boundary`,
  `exists_corr_threshold_splitDL_lt_noSplitDL`.
* `main.tex`, Section 7:
  `HierarchicalBooleanFeatureLaw`, `separateSparsity_eq`,
  `separateSparsity_lt_hierarchicalSparsity`, `hierarchicalDL_le_separateDL`,
  `hierarchicalDL_lt_separateDL`.
-/

public section

namespace Papers.arxiv_2410_11179

open PaperLib.InformationTheory InformationTheory Real Set

/-! ### Section 1: Joint Law of Two Boolean Features and Feature Splitting -/

/-- A valid joint probability law for two Boolean features $A$ and $B$, specified by the marginal
activation probabilities `pA`, `pB` and the joint activation probability `pAB` subject to the
Fréchet–Hoeffding consistency bounds $\max(0, p_A + p_B - 1) \le p_{AB} \le \min(p_A, p_B)$. -/
@[ext] structure TwoBooleanFeatureLaw where
  /-- Marginal activation probability $p_A = \mathbb{P}(A = 1)$. -/
  pA : ℝ
  /-- Marginal activation probability $p_B = \mathbb{P}(B = 1)$. -/
  pB : ℝ
  /-- Joint activation probability $p_{AB} = \mathbb{P}(A = 1, B = 1)$. -/
  pAB : ℝ
  /-- Nonnegativity $0 \le p_{AB}$. -/
  pAB_nonneg : 0 ≤ pAB
  /-- Fréchet upper bound $p_{AB} \le p_A$. -/
  pAB_le_pA : pAB ≤ pA
  /-- Fréchet upper bound $p_{AB} \le p_B$. -/
  pAB_le_pB : pAB ≤ pB
  /-- Fréchet lower bound $p_A + p_B - 1 \le p_{AB}$. -/
  pA_add_pB_sub_one_le_pAB : pA + pB - 1 ≤ pAB

namespace TwoBooleanFeatureLaw

/-- Nonnegativity of the marginal probability $p_A$. -/
theorem pA_nonneg (L : TwoBooleanFeatureLaw) : 0 ≤ L.pA :=
  L.pAB_nonneg.trans L.pAB_le_pA

/-- Nonnegativity of the marginal probability $p_B$. -/
theorem pB_nonneg (L : TwoBooleanFeatureLaw) : 0 ≤ L.pB :=
  L.pAB_nonneg.trans L.pAB_le_pB

/-- Upper bound $p_A \le 1$ implied by Fréchet–Hoeffding consistency. -/
theorem pA_le_one (L : TwoBooleanFeatureLaw) : L.pA ≤ 1 := by
  linarith [L.pAB_le_pB, L.pA_add_pB_sub_one_le_pAB]

/-- Upper bound $p_B \le 1$ implied by Fréchet–Hoeffding consistency. -/
theorem pB_le_one (L : TwoBooleanFeatureLaw) : L.pB ≤ 1 := by
  linarith [L.pAB_le_pA, L.pA_add_pB_sub_one_le_pAB]

/-- Upper bound $p_{AB} \le 1$ implied by $p_{AB} \le p_A \le 1$. -/
theorem pAB_le_one (L : TwoBooleanFeatureLaw) : L.pAB ≤ 1 :=
  L.pAB_le_pA.trans L.pA_le_one

/-- Nonnegativity of the neither-active probability $1 - p_A - p_B + p_{AB}$. -/
theorem p00_nonneg (L : TwoBooleanFeatureLaw) : 0 ≤ 1 - L.pA - L.pB + L.pAB := by
  linarith [L.pA_add_pB_sub_one_le_pAB]

/-- Probability $p_{A \wedge \neg B} = p_A - p_{AB}$ that only feature $A$ is active. -/
def pAOnly (L : TwoBooleanFeatureLaw) : ℝ := L.pA - L.pAB

theorem pAOnly_def : pAOnly = fun L ↦ L.pA - L.pAB := by rfl

@[simp] theorem pAOnly_apply (L : TwoBooleanFeatureLaw) : L.pAOnly = L.pA - L.pAB := by rfl

/-- Nonnegativity of $p_{A \wedge \neg B}$. -/
theorem pAOnly_nonneg (L : TwoBooleanFeatureLaw) : 0 ≤ L.pAOnly :=
  sub_nonneg.mpr L.pAB_le_pA

/-- Upper bound $p_{A \wedge \neg B} \le 1$. -/
theorem pAOnly_le_one (L : TwoBooleanFeatureLaw) : L.pAOnly ≤ 1 := by
  rw [pAOnly_apply]
  linarith [L.pA_le_one, L.pAB_nonneg]

/-- Probability $p_{B \wedge \neg A} = p_B - p_{AB}$ that only feature $B$ is active. -/
def pBOnly (L : TwoBooleanFeatureLaw) : ℝ := L.pB - L.pAB

theorem pBOnly_def : pBOnly = fun L ↦ L.pB - L.pAB := by rfl

@[simp] theorem pBOnly_apply (L : TwoBooleanFeatureLaw) : L.pBOnly = L.pB - L.pAB := by rfl

/-- Nonnegativity of $p_{B \wedge \neg A}$. -/
theorem pBOnly_nonneg (L : TwoBooleanFeatureLaw) : 0 ≤ L.pBOnly :=
  sub_nonneg.mpr L.pAB_le_pB

/-- Upper bound $p_{B \wedge \neg A} \le 1$. -/
theorem pBOnly_le_one (L : TwoBooleanFeatureLaw) : L.pBOnly ≤ 1 := by
  rw [pBOnly_apply]
  linarith [L.pB_le_one, L.pAB_nonneg]

/-- Probability $p_{\neg A \wedge \neg B} = 1 - p_A - p_B + p_{AB}$ that neither feature is
active. -/
def pNeither (L : TwoBooleanFeatureLaw) : ℝ := 1 - L.pA - L.pB + L.pAB

theorem pNeither_def : pNeither = fun L ↦ 1 - L.pA - L.pB + L.pAB := by rfl

@[simp] theorem pNeither_apply (L : TwoBooleanFeatureLaw) :
    L.pNeither = 1 - L.pA - L.pB + L.pAB := by rfl

/-- Nonnegativity of $p_{\neg A \wedge \neg B}$. -/
theorem pNeither_nonneg (L : TwoBooleanFeatureLaw) : 0 ≤ L.pNeither :=
  L.p00_nonneg

/-- Upper bound $p_{\neg A \wedge \neg B} \le 1$. -/
theorem pNeither_le_one (L : TwoBooleanFeatureLaw) : L.pNeither ≤ 1 := by
  rw [pNeither_apply]
  linarith [L.pAB_le_pA, L.pB_nonneg]

/-- Pearson correlation coefficient
$\rho = (p_{AB} - p_A p_B) / \sqrt{p_A (1 - p_A) p_B (1 - p_B)}$ between Bernoulli indicators of
$A$ and $B$ (taking the totalized value $0$ on degenerate marginals). -/
noncomputable def pearsonCorr (L : TwoBooleanFeatureLaw) : ℝ :=
  (L.pAB - L.pA * L.pB) / Real.sqrt (L.pA * (1 - L.pA) * (L.pB * (1 - L.pB)))

theorem pearsonCorr_def :
    pearsonCorr = fun L ↦
      (L.pAB - L.pA * L.pB) / Real.sqrt (L.pA * (1 - L.pA) * (L.pB * (1 - L.pB))) := by rfl

@[simp] theorem pearsonCorr_apply (L : TwoBooleanFeatureLaw) :
    L.pearsonCorr =
      (L.pAB - L.pA * L.pB) / Real.sqrt (L.pA * (1 - L.pA) * (L.pB * (1 - L.pB))) := by rfl

/-- Expected $L_0$ sparsity $L_0^{(2)} = p_A + p_B$ of the two-feature representation without
feature splitting. -/
def noSplitSparsity (L : TwoBooleanFeatureLaw) : ℝ := L.pA + L.pB

theorem noSplitSparsity_def : noSplitSparsity = fun L ↦ L.pA + L.pB := by rfl

@[simp] theorem noSplitSparsity_apply (L : TwoBooleanFeatureLaw) :
    L.noSplitSparsity = L.pA + L.pB := by rfl

/-- Expected $L_0$ sparsity $L_0^{(3)} = p_{A \wedge \neg B} + p_{B \wedge \neg A} + p_{AB}$ of
the three-feature representation with explicit composite feature $A \wedge B$. -/
def splitSparsity (L : TwoBooleanFeatureLaw) : ℝ := L.pAOnly + L.pBOnly + L.pAB

theorem splitSparsity_def : splitSparsity = fun L ↦ L.pAOnly + L.pBOnly + L.pAB := by rfl

@[simp] theorem splitSparsity_apply (L : TwoBooleanFeatureLaw) :
    L.splitSparsity = L.pAOnly + L.pBOnly + L.pAB := by rfl

/-- Base-$2$ description length $DL_2 = H_2(p_A) + H_2(p_B)$ of the unsplit two-feature code. -/
noncomputable def noSplitDL (L : TwoBooleanFeatureLaw) : ℝ :=
  binEntropyBase2 L.pA + binEntropyBase2 L.pB

theorem noSplitDL_def :
    noSplitDL = fun L ↦ binEntropyBase2 L.pA + binEntropyBase2 L.pB := by rfl

@[simp] theorem noSplitDL_apply (L : TwoBooleanFeatureLaw) :
    L.noSplitDL = binEntropyBase2 L.pA + binEntropyBase2 L.pB := by rfl

/-- Base-$2$ description length
$DL_3 = H_2(p_{A \wedge \neg B}) + H_2(p_{B \wedge \neg A}) + H_2(p_{AB})$ of the split
three-feature code. -/
noncomputable def splitDL (L : TwoBooleanFeatureLaw) : ℝ :=
  binEntropyBase2 L.pAOnly + binEntropyBase2 L.pBOnly + binEntropyBase2 L.pAB

theorem splitDL_def :
    splitDL = fun L ↦
      binEntropyBase2 L.pAOnly + binEntropyBase2 L.pBOnly + binEntropyBase2 L.pAB := by rfl

@[simp] theorem splitDL_apply (L : TwoBooleanFeatureLaw) :
    L.splitDL =
      binEntropyBase2 L.pAOnly + binEntropyBase2 L.pBOnly + binEntropyBase2 L.pAB := by rfl

/-- Construct a symmetric `TwoBooleanFeatureLaw` with equal marginal probabilities $p_A = p_B = p$
and joint probability $p_{AB} = c$. -/
def symmetricLaw (p c : ℝ) (hc0 : 0 ≤ c) (hcp : c ≤ p) (hc2 : 2 * p - 1 ≤ c) :
    TwoBooleanFeatureLaw where
  pA := p
  pB := p
  pAB := c
  pAB_nonneg := hc0
  pAB_le_pA := hcp
  pAB_le_pB := hcp
  pA_add_pB_sub_one_le_pAB := by linarith

@[simp] theorem symmetricLaw_pA (p c : ℝ) (hc0 : 0 ≤ c) (hcp : c ≤ p) (hc2 : 2 * p - 1 ≤ c) :
    (symmetricLaw p c hc0 hcp hc2).pA = p := by rfl

@[simp] theorem symmetricLaw_pB (p c : ℝ) (hc0 : 0 ≤ c) (hcp : c ≤ p) (hc2 : 2 * p - 1 ≤ c) :
    (symmetricLaw p c hc0 hcp hc2).pB = p := by rfl

@[simp] theorem symmetricLaw_pAB (p c : ℝ) (hc0 : 0 ≤ c) (hcp : c ≤ p) (hc2 : 2 * p - 1 ≤ c) :
    (symmetricLaw p c hc0 hcp hc2).pAB = c := by rfl

/-- Identity $L_0^{(3)} = p_A + p_B - p_{AB}$ for the split representation's expected sparsity. -/
theorem splitSparsity_eq (L : TwoBooleanFeatureLaw) :
    L.splitSparsity = L.pA + L.pB - L.pAB := by
  simp only [splitSparsity_apply, pAOnly_apply, pBOnly_apply]
  ring

/-- Splitting never increases expected $L_0$ sparsity: $L_0^{(3)} \le L_0^{(2)}$. -/
theorem splitSparsity_le_noSplitSparsity (L : TwoBooleanFeatureLaw) :
    L.splitSparsity ≤ L.noSplitSparsity := by
  rw [L.splitSparsity_eq, noSplitSparsity_apply]
  linarith [L.pAB_nonneg]

/-- Whenever $0 < p_{AB}$, splitting strictly lowers expected $L_0$ sparsity:
$L_0^{(3)} < L_0^{(2)}$. -/
theorem splitSparsity_lt_noSplitSparsity (L : TwoBooleanFeatureLaw) (hAB : 0 < L.pAB) :
    L.splitSparsity < L.noSplitSparsity := by
  rw [L.splitSparsity_eq, noSplitSparsity_apply]
  linarith

/-- When $p_{AB} = 0$, the split and unsplit codes have identical description length
$DL_3 = DL_2$. -/
theorem splitDL_eq_noSplitDL_of_pAB_eq_zero (L : TwoBooleanFeatureLaw) (hAB : L.pAB = 0) :
    L.splitDL = L.noSplitDL := by
  simp [splitDL_apply, noSplitDL_apply, pAOnly_apply, pBOnly_apply, hAB, binEntropyBase2_zero]

private lemma negMulLog_one_sub_gt_of_mem_Ioo {q s : ℝ} (hq0 : 0 < q) (hqs : q < s)
    (hs1 : s ≤ 1) :
    (q / s) * negMulLog (1 - s) < negMulLog (1 - q) := by
  have hs0 : 0 < s := hq0.trans hqs
  have hw1 : 0 < q / s := div_pos hq0 hs0
  have hw2 : 0 < 1 - q / s := sub_pos.mpr ((div_lt_one hs0).mpr hqs)
  have hsum : q / s + (1 - q / s) = 1 := by ring
  have hne : 1 - s ≠ 1 := by linarith
  have hcomb : (q / s) * (1 - s) + (1 - q / s) * 1 = 1 - q := by
    calc (q / s) * (1 - s) + (1 - q / s) * 1
      _ = 1 - (q / s) * s := by ring
      _ = 1 - q := by rw [div_mul_cancel₀ _ hs0.ne']
  have hsc := strictConcaveOn_negMulLog.2 (mem_Ici.mpr (sub_nonneg.mpr hs1))
    (mem_Ici.mpr zero_le_one) hne hw1 hw2 hsum
  simp only [smul_eq_mul, negMulLog_one, mul_zero, add_zero, hcomb] at hsc
  exact hsc

private lemma binEntropy_independent_lt_split {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    binEntropy a + binEntropy b <
      binEntropy (a - a * b) + binEntropy (b - a * b) + binEntropy (a * b) := by
  set p10 := a - a * b
  set p01 := b - a * b
  set p11 := a * b
  set p00 := 1 - a - b + a * b
  set s := p10 + p01 + p11
  have hp10 : 0 < p10 := by
    have : p10 = a * (1 - b) := by ring
    rw [this]; exact mul_pos ha0 (sub_pos.mpr hb1)
  have hp01 : 0 < p01 := by
    have : p01 = (1 - a) * b := by ring
    rw [this]; exact mul_pos (sub_pos.mpr ha1) hb0
  have hp11 : 0 < p11 := mul_pos ha0 hb0
  have hp00 : 0 < p00 := by
    have : p00 = (1 - a) * (1 - b) := by ring
    rw [this]; exact mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)
  have hs_eq : s = 1 - p00 := by dsimp [s, p10, p01, p11, p00]; ring
  have hs1 : s ≤ 1 := by linarith
  have h10 : (p10 / s) * negMulLog (1 - s) < negMulLog (1 - p10) :=
    negMulLog_one_sub_gt_of_mem_Ioo hp10 (by linarith) hs1
  have h01 : (p01 / s) * negMulLog (1 - s) < negMulLog (1 - p01) :=
    negMulLog_one_sub_gt_of_mem_Ioo hp01 (by linarith) hs1
  have h11 : (p11 / s) * negMulLog (1 - s) < negMulLog (1 - p11) :=
    negMulLog_one_sub_gt_of_mem_Ioo hp11 (by linarith) hs1
  have hs_ne : s ≠ 0 := by linarith
  have hsum_neg : negMulLog p00 <
      negMulLog (1 - p10) + negMulLog (1 - p01) + negMulLog (1 - p11) := by
    have h1s : 1 - s = p00 := by linarith
    rw [h1s] at h10 h01 h11
    have hcomb :
        (p10 / s) * negMulLog p00 + (p01 / s) * negMulLog p00 + (p11 / s) * negMulLog p00 =
          negMulLog p00 := by
      calc (p10 / s) * negMulLog p00 + (p01 / s) * negMulLog p00 + (p11 / s) * negMulLog p00
        _ = ((p10 + p01 + p11) / s) * negMulLog p00 := by ring
        _ = (s / s) * negMulLog p00 := rfl
        _ = negMulLog p00 := by rw [div_self hs_ne, one_mul]
    linarith
  have hprod_id :
      binEntropy a + binEntropy b =
        negMulLog p10 + negMulLog p01 + negMulLog p11 + negMulLog p00 := by
    have hp10' : p10 = a * (1 - b) := by dsimp [p10]; ring
    have hp01' : p01 = (1 - a) * b := by dsimp [p01]; ring
    have hp00' : p00 = (1 - a) * (1 - b) := by dsimp [p00]; ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub a,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub b,
      hp10', hp01', hp00', negMulLog_mul a (1 - b), negMulLog_mul (1 - a) b,
      negMulLog_mul a b, negMulLog_mul (1 - a) (1 - b)]
    ring
  rw [hprod_id, binEntropy_eq_negMulLog_add_negMulLog_one_sub p10,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub p01,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub p11]
  linarith

private lemma concaveOn_splitBinEntropy {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) (min a b))
      (fun c ↦ binEntropy (a - c) + binEntropy (b - c) + binEntropy c) := by
  have hconv : Convex ℝ (Icc (0 : ℝ) (min a b)) := convex_Icc _ _
  refine ⟨hconv, fun c₁ hc₁ c₂ hc₂ u v hu hv huv ↦ ?_⟩
  have h1a : a - c₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc₁.2, min_le_left a b], by linarith [hc₁.1]⟩
  have h2a : a - c₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc₂.2, min_le_left a b], by linarith [hc₂.1]⟩
  have h1b : b - c₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc₁.2, min_le_right a b], by linarith [hc₁.1]⟩
  have h2b : b - c₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc₂.2, min_le_right a b], by linarith [hc₂.1]⟩
  have h1c : c₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨hc₁.1, hc₁.2.trans ((min_le_left a b).trans ha1)⟩
  have h2c : c₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨hc₂.1, hc₂.2.trans ((min_le_left a b).trans ha1)⟩
  have ha_comb : a - (u • c₁ + v • c₂) = u • (a - c₁) + v • (a - c₂) := by
    simp only [smul_eq_mul]
    calc a - (u * c₁ + v * c₂)
      _ = (u + v) * a - (u * c₁ + v * c₂) := by rw [huv, one_mul]
      _ = u * (a - c₁) + v * (a - c₂) := by ring
  have hb_comb : b - (u • c₁ + v • c₂) = u • (b - c₁) + v • (b - c₂) := by
    simp only [smul_eq_mul]
    calc b - (u * c₁ + v * c₂)
      _ = (u + v) * b - (u * c₁ + v * c₂) := by rw [huv, one_mul]
      _ = u * (b - c₁) + v * (b - c₂) := by ring
  have hca := strictConcave_binEntropy.concaveOn.2 h1a h2a hu hv huv
  have hcb := strictConcave_binEntropy.concaveOn.2 h1b h2b hu hv huv
  have hcc := strictConcave_binEntropy.concaveOn.2 h1c h2c hu hv huv
  dsimp only
  rw [ha_comb, hb_comb]
  simp only [smul_eq_mul] at hca hcb hcc ⊢
  linarith

/-- Whenever $0 < p_A, p_B < 1$, $0 < p_{AB}$, and $p_{AB} \le p_A p_B$ (independent or negatively
correlated features), the unsplit two-feature representation strictly beats feature splitting in
description length: $DL_2 < DL_3$. -/
theorem noSplitDL_lt_splitDL_of_le_prod (L : TwoBooleanFeatureLaw)
    (hA0 : 0 < L.pA) (hA1 : L.pA < 1) (hB0 : 0 < L.pB) (hB1 : L.pB < 1)
    (hAB : 0 < L.pAB) (hle : L.pAB ≤ L.pA * L.pB) :
    L.noSplitDL < L.splitDL := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [noSplitDL_apply, splitDL_apply, pAOnly_apply, pBOnly_apply, binEntropyBase2_def]
  rw [← add_div, ← add_div, ← add_div, div_lt_div_iff_of_pos_right hlog2]
  have hind := binEntropy_independent_lt_split hA0 hA1 hB0 hB1
  set p := L.pA * L.pB
  have hp0 : 0 < p := mul_pos hA0 hB0
  have hp_min : p ≤ min L.pA L.pB :=
    le_min (mul_le_of_le_one_right hA0.le hB1.le) (mul_le_of_le_one_left hB0.le hA1.le)
  have hconc := concaveOn_splitBinEntropy hA1.le hB1.le
  set t := L.pAB / p
  have ht0 : 0 < t := div_pos hAB hp0
  have ht1 : t ≤ 1 := (div_le_one hp0).mpr hle
  have hcomb : (1 - t) • (0 : ℝ) + t • p = L.pAB := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ L.pAB hp0.ne'
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (min L.pA L.pB) := ⟨le_rfl, hAB.le.trans (hle.trans hp_min)⟩
  have hp_mem : p ∈ Icc (0 : ℝ) (min L.pA L.pB) := ⟨hp0.le, hp_min⟩
  have hje := hconc.2 h0_mem hp_mem (sub_nonneg.mpr ht1) ht0.le (by ring)
  rw [hcomb] at hje
  simp only [smul_eq_mul, sub_zero, binEntropy_zero, add_zero] at hje
  have hgt : (1 - t) * (binEntropy L.pA + binEntropy L.pB) +
      t * (binEntropy (L.pA - p) + binEntropy (L.pB - p) + binEntropy p) >
      binEntropy L.pA + binEntropy L.pB := by
    nlinarith
  linarith

/-- Non-strict version of `noSplitDL_lt_splitDL_of_le_prod` allowing $p_{AB} = 0$: whenever
$0 < p_A, p_B < 1$ and $p_{AB} \le p_A p_B$, $DL_2 \le DL_3$. -/
theorem noSplitDL_le_splitDL_of_le_prod (L : TwoBooleanFeatureLaw)
    (hA0 : 0 < L.pA) (hA1 : L.pA < 1) (hB0 : 0 < L.pB) (hB1 : L.pB < 1)
    (hle : L.pAB ≤ L.pA * L.pB) :
    L.noSplitDL ≤ L.splitDL := by
  rcases L.pAB_nonneg.eq_or_lt with h0 | hpos
  · exact (L.splitDL_eq_noSplitDL_of_pAB_eq_zero h0.symm).ge
  · exact (L.noSplitDL_lt_splitDL_of_le_prod hA0 hA1 hB0 hB1 hpos hle).le

private lemma pearsonCorr_le_zero_iff (L : TwoBooleanFeatureLaw)
    (hA0 : 0 < L.pA) (hA1 : L.pA < 1) (hB0 : 0 < L.pB) (hB1 : L.pB < 1) :
    L.pearsonCorr ≤ 0 ↔ L.pAB ≤ L.pA * L.pB := by
  have hden : 0 < Real.sqrt (L.pA * (1 - L.pA) * (L.pB * (1 - L.pB))) := by
    apply Real.sqrt_pos.mpr
    have : 0 < 1 - L.pA := sub_pos.mpr hA1
    have : 0 < 1 - L.pB := sub_pos.mpr hB1
    positivity
  rw [pearsonCorr_apply, div_nonpos_iff]
  constructor
  · rintro (⟨_, hden'⟩ | ⟨hnum, _⟩)
    · linarith
    · linarith
  · intro hle
    exact Or.inr ⟨sub_nonpos.mpr hle, hden.le⟩

/-- Whenever $0 < p_A, p_B < 1$, $0 < p_{AB}$, and the Pearson correlation satisfies $\rho \le 0$,
the unsplit two-feature code has strictly lower description length than feature splitting:
$DL_2 < DL_3$. -/
theorem noSplitDL_lt_splitDL_of_nonpos_corr (L : TwoBooleanFeatureLaw)
    (hA0 : 0 < L.pA) (hA1 : L.pA < 1) (hB0 : 0 < L.pB) (hB1 : L.pB < 1)
    (hAB : 0 < L.pAB) (hρ : L.pearsonCorr ≤ 0) :
    L.noSplitDL < L.splitDL :=
  L.noSplitDL_lt_splitDL_of_le_prod hA0 hA1 hB0 hB1 hAB
    ((L.pearsonCorr_le_zero_iff hA0 hA1 hB0 hB1).mp hρ)

/-- Non-strict version of `noSplitDL_lt_splitDL_of_nonpos_corr` allowing $p_{AB} = 0$: whenever
$0 < p_A, p_B < 1$ and $\rho \le 0$, $DL_2 \le DL_3$. -/
theorem noSplitDL_le_splitDL_of_nonpos_corr (L : TwoBooleanFeatureLaw)
    (hA0 : 0 < L.pA) (hA1 : L.pA < 1) (hB0 : 0 < L.pB) (hB1 : L.pB < 1)
    (hρ : L.pearsonCorr ≤ 0) :
    L.noSplitDL ≤ L.splitDL :=
  L.noSplitDL_le_splitDL_of_le_prod hA0 hA1 hB0 hB1
    ((L.pearsonCorr_le_zero_iff hA0 hA1 hB0 hB1).mp hρ)

/-- Under perfect positive correlation ($p_A = p_B = p_{AB} \in (0, 1)$), the Pearson correlation
coefficient equals $1$. -/
theorem pearsonCorr_eq_one_of_perfect_corr (L : TwoBooleanFeatureLaw)
    (hEq : L.pA = L.pB) (hA0 : 0 < L.pA) (hA1 : L.pA < 1) (hAB : L.pAB = L.pA) :
    L.pearsonCorr = 1 := by
  have hv : 0 < L.pA * (1 - L.pA) := mul_pos hA0 (sub_pos.mpr hA1)
  rw [pearsonCorr_apply, hAB, ← hEq, Real.sqrt_mul_self hv.le]
  have hnum : L.pA - L.pA * L.pA = L.pA * (1 - L.pA) := by ring
  rw [hnum, div_self hv.ne']

/-- Under perfect positive correlation ($p_A = p_B = p_{AB} \in (0, 1)$), feature splitting strictly
reduces description length: $DL_3 = H_2(p_A) < 2 H_2(p_A) = DL_2$. -/
theorem splitDL_lt_noSplitDL_of_perfect_corr (L : TwoBooleanFeatureLaw)
    (hEq : L.pA = L.pB) (hA0 : 0 < L.pA) (hA1 : L.pA < 1) (hAB : L.pAB = L.pA) :
    L.splitDL < L.noSplitDL := by
  have hpos : 0 < binEntropyBase2 L.pA := binEntropyBase2_pos hA0 hA1
  simp only [splitDL_apply, noSplitDL_apply, pAOnly_apply, pBOnly_apply, hAB, ← hEq, sub_self,
    binEntropyBase2_zero, zero_add]
  linarith

end TwoBooleanFeatureLaw

private lemma strictConcaveOn_symmSplitDL {p : ℝ} (hp1 : p ≤ 1) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) p)
      (fun c ↦ 2 * binEntropyBase2 (p - c) + binEntropyBase2 c) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨convex_Icc 0 p, fun c₁ hc₁ c₂ hc₂ hne u v hu hv huv ↦ ?_⟩
  have h1p : p - c₁ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hc₁.2, by linarith [hc₁.1]⟩
  have h2p : p - c₂ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hc₂.2, by linarith [hc₂.1]⟩
  have h1c : c₁ ∈ Icc (0 : ℝ) 1 := ⟨hc₁.1, hc₁.2.trans hp1⟩
  have h2c : c₂ ∈ Icc (0 : ℝ) 1 := ⟨hc₂.1, hc₂.2.trans hp1⟩
  have hp_ne : p - c₁ ≠ p - c₂ := fun h ↦ hne (by linarith)
  have hp_comb : p - (u * c₁ + v * c₂) = u * (p - c₁) + v * (p - c₂) := by
    calc p - (u * c₁ + v * c₂)
      _ = (u + v) * p - (u * c₁ + v * c₂) := by rw [huv, one_mul]
      _ = u * (p - c₁) + v * (p - c₂) := by ring
  have hsp := strictConcave_binEntropy.2 h1p h2p hp_ne hu hv huv
  have hsc := strictConcave_binEntropy.2 h1c h2c hne hu hv huv
  simp only [binEntropyBase2_def, smul_eq_mul] at hsp hsc ⊢
  rw [hp_comb]
  have hnum : 2 * (u * binEntropy (p - c₁) + v * binEntropy (p - c₂)) +
      (u * binEntropy c₁ + v * binEntropy c₂) <
      2 * binEntropy (u * (p - c₁) + v * (p - c₂)) + binEntropy (u * c₁ + v * c₂) := by
    linarith
  have hdiv := div_lt_div_of_pos_right hnum hlog2
  ring_nf at hdiv ⊢
  exact hdiv

/-- For equal marginals $p_A = p_B = p \in (0, 1)$, there exists a unique critical joint
probability $c^* \in (p^2, p)$ where $DL_3 = DL_2$, such that $DL_2 \le DL_3$ on
$[\max(0, 2p - 1), c^*)$ (with strict inequality $DL_2 < DL_3$ for all $p_{AB} \in (0, c^*)$) and
$DL_3 < DL_2$ for all $p_{AB} \in (c^*, p]$. -/
theorem exists_unique_symmetric_phase_boundary {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃! cStar ∈ Ioo (p ^ 2) p,
      ∀ (L : TwoBooleanFeatureLaw), L.pA = p → L.pB = p →
        (L.pAB = cStar → L.splitDL = L.noSplitDL) ∧
        (L.pAB ∈ Ico (max 0 (2 * p - 1)) cStar → L.noSplitDL ≤ L.splitDL) ∧
        (L.pAB ∈ Ioo 0 cStar → L.noSplitDL < L.splitDL) ∧
        (L.pAB ∈ Ioc cStar p → L.splitDL < L.noSplitDL) := by
  obtain ⟨hp0, hp1⟩ := hp
  set g : ℝ → ℝ := fun c ↦ 2 * binEntropyBase2 (p - c) + binEntropyBase2 c
  set target : ℝ := 2 * binEntropyBase2 p
  have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp0
  have hp2_lt_p : p ^ 2 < p := by nlinarith
  have hp2_gt_2p1 : 2 * p - 1 < p ^ 2 := by nlinarith
  have hcont : ContinuousOn g (Icc (p ^ 2) p) := by
    have hcont_base : Continuous binEntropyBase2 := by
      have heq : binEntropyBase2 = fun x ↦ Real.binEntropy x / Real.log 2 := by
        funext x; exact binEntropyBase2_def x
      rw [heq]; exact binEntropy_continuous.div_const _
    exact ((continuous_const.mul (hcont_base.comp (continuous_const.sub continuous_id))).add
      hcont_base).continuousOn
  have hL_p2 : target < g (p ^ 2) := by
    let Lp2 := TwoBooleanFeatureLaw.symmetricLaw p (p ^ 2) hp2_pos.le hp2_lt_p.le hp2_gt_2p1.le
    have hlt := Lp2.noSplitDL_lt_splitDL_of_le_prod hp0 hp1 hp0 hp1 hp2_pos (by simp [Lp2, sq])
    dsimp only [Lp2] at hlt
    simp only [TwoBooleanFeatureLaw.noSplitDL_apply, TwoBooleanFeatureLaw.splitDL_apply,
      TwoBooleanFeatureLaw.pAOnly_apply, TwoBooleanFeatureLaw.pBOnly_apply,
      TwoBooleanFeatureLaw.symmetricLaw_pA, TwoBooleanFeatureLaw.symmetricLaw_pB,
      TwoBooleanFeatureLaw.symmetricLaw_pAB] at hlt
    dsimp [target, g]
    linarith
  have hL_p : g p < target := by
    have hpos : 0 < binEntropyBase2 p := binEntropyBase2_pos hp0 hp1
    dsimp [g, target]
    rw [sub_self, binEntropyBase2_zero]
    linarith
  obtain ⟨cStar, hcStar_mem, hcStar_eq⟩ :=
    intermediate_value_Icc' hp2_lt_p.le hcont ⟨hL_p.le, hL_p2.le⟩
  have hsc := strictConcaveOn_symmSplitDL hp1.le
  have hcStar_lt_p : cStar < p := by
    rcases hcStar_mem.2.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have hp2_lt_cStar : p ^ 2 < cStar := by
    rcases hcStar_mem.1.eq_or_lt with h | hlt
    · rw [← h] at hcStar_eq; linarith
    · exact hlt
  have h_gt_on_Ioo : ∀ c ∈ Ioo (0 : ℝ) cStar, 2 * p - 1 ≤ c → target < g c := by
    intro c hc hc2
    by_cases hle : c ≤ p ^ 2
    · let Lc := TwoBooleanFeatureLaw.symmetricLaw p c hc.1.le (hc.2.le.trans hcStar_lt_p.le) hc2
      have hlt := Lc.noSplitDL_lt_splitDL_of_le_prod hp0 hp1 hp0 hp1 hc.1 (by simp [Lc]; nlinarith)
      dsimp only [Lc] at hlt
      simp only [TwoBooleanFeatureLaw.noSplitDL_apply, TwoBooleanFeatureLaw.splitDL_apply,
        TwoBooleanFeatureLaw.pAOnly_apply, TwoBooleanFeatureLaw.pBOnly_apply,
        TwoBooleanFeatureLaw.symmetricLaw_pA, TwoBooleanFeatureLaw.symmetricLaw_pB,
        TwoBooleanFeatureLaw.symmetricLaw_pAB] at hlt
      dsimp [target, g]
      linarith
    · push Not at hle
      have hne : p ^ 2 ≠ cStar := hp2_lt_cStar.ne
      set a := (cStar - c) / (cStar - p ^ 2)
      set b := (c - p ^ 2) / (cStar - p ^ 2)
      have hden : 0 < cStar - p ^ 2 := sub_pos.mpr hp2_lt_cStar
      have ha : 0 < a := div_pos (sub_pos.mpr hc.2) hden
      have hb : 0 < b := div_pos (sub_pos.mpr hle) hden
      have hab : a + b = 1 := by
        dsimp [a, b]
        rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
      have hcomb : a • (p ^ 2) + b • cStar = c := by
        simp only [smul_eq_mul]
        dsimp [a, b]
        calc (cStar - c) / (cStar - p ^ 2) * p ^ 2 + (c - p ^ 2) / (cStar - p ^ 2) * cStar
          _ = ((cStar - c) * p ^ 2 + (c - p ^ 2) * cStar) / (cStar - p ^ 2) := by ring
          _ = (c * (cStar - p ^ 2)) / (cStar - p ^ 2) := by ring
          _ = c := mul_div_cancel_right₀ c hden.ne'
      have hje := hsc.2 ⟨hp2_pos.le, hp2_lt_p.le⟩ ⟨hp2_pos.le.trans hp2_lt_cStar.le, hcStar_lt_p.le⟩
        hne ha hb hab
      rw [hcomb] at hje
      simp only [smul_eq_mul] at hje
      dsimp [target, g] at hL_p2 hcStar_eq hje ⊢
      rw [hcStar_eq] at hje
      have hmul := mul_pos ha (sub_pos.mpr hL_p2)
      have hlin : (a + b) * (2 * binEntropyBase2 p) = 2 * binEntropyBase2 p := by rw [hab, one_mul]
      ring_nf at hje hmul hlin ⊢
      linarith
  have h_lt_on_Ioc : ∀ c ∈ Ioc cStar p, g c < target := by
    intro c hc
    have hne : p ^ 2 ≠ c := (hp2_lt_cStar.trans hc.1).ne
    have hden : 0 < c - p ^ 2 := sub_pos.mpr (hp2_lt_cStar.trans hc.1)
    set a := (c - cStar) / (c - p ^ 2)
    set b := (cStar - p ^ 2) / (c - p ^ 2)
    have ha : 0 < a := div_pos (sub_pos.mpr hc.1) hden
    have hb : 0 < b := div_pos (sub_pos.mpr hp2_lt_cStar) hden
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    have hcomb : a • (p ^ 2) + b • c = cStar := by
      simp only [smul_eq_mul]
      dsimp [a, b]
      calc (c - cStar) / (c - p ^ 2) * p ^ 2 + (cStar - p ^ 2) / (c - p ^ 2) * c
        _ = ((c - cStar) * p ^ 2 + (cStar - p ^ 2) * c) / (c - p ^ 2) := by ring
        _ = (cStar * (c - p ^ 2)) / (c - p ^ 2) := by ring
        _ = cStar := mul_div_cancel_right₀ cStar hden.ne'
    have hje := hsc.2 ⟨hp2_pos.le, hp2_lt_p.le⟩
      ⟨hp2_pos.le.trans (hp2_lt_cStar.trans hc.1).le, hc.2⟩ hne ha hb hab
    rw [hcomb] at hje
    simp only [smul_eq_mul] at hje
    dsimp [target, g] at hL_p2 hcStar_eq ⊢
    by_contra hle
    push Not at hle
    have hmul1 := mul_pos ha (sub_pos.mpr hL_p2)
    have hmul2 := mul_nonneg hb.le (sub_nonneg.mpr hle)
    have hlin : (a + b) * (2 * binEntropyBase2 p) = 2 * binEntropyBase2 p := by rw [hab, one_mul]
    ring_nf at hje hmul1 hmul2 hlin
    linarith
  have hL_eq_g : ∀ (L : TwoBooleanFeatureLaw), L.pA = p → L.pB = p →
      L.noSplitDL = target ∧ L.splitDL = g L.pAB := by
    intro L hA hB
    refine ⟨?_, ?_⟩
    · simp only [TwoBooleanFeatureLaw.noSplitDL_apply, hA, hB]
      dsimp [target]; ring
    · simp only [TwoBooleanFeatureLaw.splitDL_apply, TwoBooleanFeatureLaw.pAOnly_apply,
        TwoBooleanFeatureLaw.pBOnly_apply, hA, hB]
      dsimp [g]; ring
  refine ⟨cStar, ⟨⟨hp2_lt_cStar, hcStar_lt_p⟩, ?_⟩, ?_⟩
  · intro L hA hB
    obtain ⟨hno, hsp⟩ := hL_eq_g L hA hB
    have hL2 : 2 * p - 1 ≤ L.pAB := by linarith [L.pA_add_pB_sub_one_le_pAB]
    refine ⟨fun h ↦ by rw [hno, hsp, h, hcStar_eq], fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases L.pAB_nonneg.eq_or_lt with h0 | hpos
      · exact (L.splitDL_eq_noSplitDL_of_pAB_eq_zero h0.symm).ge
      · rw [hno, hsp]; exact (h_gt_on_Ioo L.pAB ⟨hpos, h.2⟩ hL2).le
    · rw [hno, hsp]; exact h_gt_on_Ioo L.pAB h hL2
    · rw [hno, hsp]; exact h_lt_on_Ioc L.pAB h
  · rintro c ⟨hc_mem, hprop⟩
    by_contra hne
    have hc2 : 2 * p - 1 ≤ c := by linarith [hp2_gt_2p1, hc_mem.1]
    let Lc := TwoBooleanFeatureLaw.symmetricLaw p c (hp2_pos.le.trans hc_mem.1.le) hc_mem.2.le hc2
    have heq := (hprop Lc rfl rfl).1 rfl
    obtain ⟨hno, hsp⟩ := hL_eq_g Lc rfl rfl
    rw [TwoBooleanFeatureLaw.symmetricLaw_pAB] at hsp
    have hgc : g c = target := by rw [← hsp, ← hno, heq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h_gt_on_Ioo c ⟨hp2_pos.trans hc_mem.1, hlt⟩ hc2).ne' hgc
    · exact (h_lt_on_Ioc c ⟨hgt, hc_mem.2.le⟩).ne hgc

/-- For equal marginals $p_A = p_B = p \in (0, 1)$, there exists a Pearson correlation threshold
$\rho_0 < 1$ above which feature splitting strictly beats the unsplit two-feature code in
description length ($DL_3 < DL_2$). -/
theorem exists_corr_threshold_splitDL_lt_noSplitDL {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ₀ < (1 : ℝ), ∀ (L : TwoBooleanFeatureLaw), L.pA = p → L.pB = p →
      ρ₀ < L.pearsonCorr → L.splitDL < L.noSplitDL := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨cStar, ⟨hcStar_mem, hprop⟩, _⟩ := exists_unique_symmetric_phase_boundary ⟨hp0, hp1⟩
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  refine ⟨(cStar - p ^ 2) / (p * (1 - p)), ?_, ?_⟩
  · rw [div_lt_one hv]
    have : p - p ^ 2 = p * (1 - p) := by ring
    linarith [hcStar_mem.2]
  · intro L hA hB hρ
    have hcorr : L.pearsonCorr = (L.pAB - p ^ 2) / (p * (1 - p)) := by
      rw [TwoBooleanFeatureLaw.pearsonCorr_apply, hA, hB, Real.sqrt_mul_self hv.le]
      ring
    rw [hcorr, div_lt_div_iff_of_pos_right hv] at hρ
    have hc_gt : cStar < L.pAB := by linarith
    have hc_le : L.pAB ≤ p := hA ▸ L.pAB_le_pA
    exact (hprop L hA hB).2.2.2 ⟨hc_gt, hc_le⟩

/-! ### Section 2: Hierarchical Boolean Features vs. Separate Features -/

/-- A joint probability law for two hierarchically related Boolean features $A$ (parent, e.g.,
"Animal") and $B$ (child, e.g., "Bird") where $B \implies A$, parameterized by the parent
activation probability $p_A \in [0, 1]$ and conditional probability
$p_{B \mid A} = \mathbb{P}(B = 1 \mid A = 1) \in [0, 1]$. -/
@[ext] structure HierarchicalBooleanFeatureLaw where
  /-- Parent activation probability $p_A = \mathbb{P}(A = 1)$. -/
  pA : ℝ
  /-- Conditional child activation probability $p_{B \mid A} = \mathbb{P}(B = 1 \mid A = 1)$. -/
  pBGivenA : ℝ
  /-- Nonnegativity $0 \le p_A$. -/
  pA_nonneg : 0 ≤ pA
  /-- Upper bound $p_A \le 1$. -/
  pA_le_one : pA ≤ 1
  /-- Nonnegativity $0 \le p_{B \mid A}$. -/
  pBGivenA_nonneg : 0 ≤ pBGivenA
  /-- Upper bound $p_{B \mid A} \le 1$. -/
  pBGivenA_le_one : pBGivenA ≤ 1

namespace HierarchicalBooleanFeatureLaw

/-- Unconditional child activation probability $p_B = p_A p_{B \mid A}$. -/
def pB (H : HierarchicalBooleanFeatureLaw) : ℝ := H.pA * H.pBGivenA

theorem pB_def : pB = fun H ↦ H.pA * H.pBGivenA := by rfl

@[simp] theorem pB_apply (H : HierarchicalBooleanFeatureLaw) : H.pB = H.pA * H.pBGivenA := by rfl

/-- Nonnegativity of $p_B$. -/
theorem pB_nonneg (H : HierarchicalBooleanFeatureLaw) : 0 ≤ H.pB :=
  mul_nonneg H.pA_nonneg H.pBGivenA_nonneg

/-- Upper bound $p_B \le p_A$ reflecting $B \implies A$. -/
theorem pB_le_pA (H : HierarchicalBooleanFeatureLaw) : H.pB ≤ H.pA :=
  mul_le_of_le_one_right H.pA_nonneg H.pBGivenA_le_one

/-- Upper bound $p_B \le 1$. -/
theorem pB_le_one (H : HierarchicalBooleanFeatureLaw) : H.pB ≤ 1 :=
  H.pB_le_pA.trans H.pA_le_one

/-- Exclusive parent-only activation probability $p_{A \wedge \neg B} = p_A - p_B$. -/
def pAOnly (H : HierarchicalBooleanFeatureLaw) : ℝ := H.pA - H.pB

theorem pAOnly_def : pAOnly = fun H ↦ H.pA - H.pB := by rfl

@[simp] theorem pAOnly_apply (H : HierarchicalBooleanFeatureLaw) : H.pAOnly = H.pA - H.pB := by rfl

/-- Nonnegativity of $p_{A \wedge \neg B}$. -/
theorem pAOnly_nonneg (H : HierarchicalBooleanFeatureLaw) : 0 ≤ H.pAOnly :=
  sub_nonneg.mpr H.pB_le_pA

/-- Upper bound $p_{A \wedge \neg B} \le 1$. -/
theorem pAOnly_le_one (H : HierarchicalBooleanFeatureLaw) : H.pAOnly ≤ 1 := by
  rw [pAOnly_apply]
  linarith [H.pA_le_one, H.pB_nonneg]

/-- Expected $L_0$ sparsity $L_0^{\mathrm{sep}} = p_{A \wedge \neg B} + p_B$ of two mutually
exclusive separate features ($A \wedge \neg B$ and $B$). -/
def separateSparsity (H : HierarchicalBooleanFeatureLaw) : ℝ := H.pAOnly + H.pB

theorem separateSparsity_def : separateSparsity = fun H ↦ H.pAOnly + H.pB := by rfl

@[simp] theorem separateSparsity_apply (H : HierarchicalBooleanFeatureLaw) :
    H.separateSparsity = H.pAOnly + H.pB := by rfl

/-- Expected active feature count $L_0^{\mathrm{hier}} = p_A + p_B$ of the hierarchical
two-level code $(Z_A, Z_{B \mid A})$. -/
def hierarchicalSparsity (H : HierarchicalBooleanFeatureLaw) : ℝ := H.pA + H.pB

theorem hierarchicalSparsity_def : hierarchicalSparsity = fun H ↦ H.pA + H.pB := by rfl

@[simp] theorem hierarchicalSparsity_apply (H : HierarchicalBooleanFeatureLaw) :
    H.hierarchicalSparsity = H.pA + H.pB := by rfl

/-- Base-$2$ description length $DL_{\mathrm{sep}} = H_2(p_{A \wedge \neg B}) + H_2(p_B)$ of
representing $A \wedge \neg B$ and $B$ as separate mutually exclusive features. -/
noncomputable def separateDL (H : HierarchicalBooleanFeatureLaw) : ℝ :=
  binEntropyBase2 H.pAOnly + binEntropyBase2 H.pB

theorem separateDL_def :
    separateDL = fun H ↦ binEntropyBase2 H.pAOnly + binEntropyBase2 H.pB := by rfl

@[simp] theorem separateDL_apply (H : HierarchicalBooleanFeatureLaw) :
    H.separateDL = binEntropyBase2 H.pAOnly + binEntropyBase2 H.pB := by rfl

/-- Base-$2$ description length $DL_{\mathrm{hier}} = H_2(p_A) + p_A H_2(p_{B \mid A})$ of the
variable-length hierarchical code that transmits $B \mid A$ only when $A = 1$. -/
noncomputable def hierarchicalDL (H : HierarchicalBooleanFeatureLaw) : ℝ :=
  binEntropyBase2 H.pA + H.pA * binEntropyBase2 H.pBGivenA

theorem hierarchicalDL_def :
    hierarchicalDL = fun H ↦ binEntropyBase2 H.pA + H.pA * binEntropyBase2 H.pBGivenA := by rfl

@[simp] theorem hierarchicalDL_apply (H : HierarchicalBooleanFeatureLaw) :
    H.hierarchicalDL = binEntropyBase2 H.pA + H.pA * binEntropyBase2 H.pBGivenA := by rfl

/-- Embed a hierarchical Boolean feature law ($B \implies A$, so $p_{AB} = p_B$) as a joint
`TwoBooleanFeatureLaw`. -/
def toTwoBooleanFeatureLaw (H : HierarchicalBooleanFeatureLaw) : TwoBooleanFeatureLaw where
  pA := H.pA
  pB := H.pB
  pAB := H.pB
  pAB_nonneg := H.pB_nonneg
  pAB_le_pA := H.pB_le_pA
  pAB_le_pB := le_rfl
  pA_add_pB_sub_one_le_pAB := by linarith [H.pA_le_one]

@[simp] theorem toTwoBooleanFeatureLaw_pA (H : HierarchicalBooleanFeatureLaw) :
    H.toTwoBooleanFeatureLaw.pA = H.pA := by rfl

@[simp] theorem toTwoBooleanFeatureLaw_pB (H : HierarchicalBooleanFeatureLaw) :
    H.toTwoBooleanFeatureLaw.pB = H.pB := by rfl

@[simp] theorem toTwoBooleanFeatureLaw_pAB (H : HierarchicalBooleanFeatureLaw) :
    H.toTwoBooleanFeatureLaw.pAB = H.pB := by rfl

/-- The separate-feature description length $DL_{\mathrm{sep}}$ coincides with the split-code
description length $DL_3$ of the induced `TwoBooleanFeatureLaw` (since $p_{B \wedge \neg A} = 0$).
-/
theorem toTwoBooleanFeatureLaw_splitDL (H : HierarchicalBooleanFeatureLaw) :
    H.toTwoBooleanFeatureLaw.splitDL = H.separateDL := by
  simp [TwoBooleanFeatureLaw.splitDL_apply, TwoBooleanFeatureLaw.pAOnly_apply,
    TwoBooleanFeatureLaw.pBOnly_apply, separateDL_apply, pAOnly_apply, binEntropyBase2_zero]

/-- Identity $L_0^{\mathrm{sep}} = p_A$ for the separate mutually exclusive representation. -/
theorem separateSparsity_eq (H : HierarchicalBooleanFeatureLaw) :
    H.separateSparsity = H.pA := by
  simp only [separateSparsity_apply, pAOnly_apply]
  ring

/-- Non-strict sparsity ordering $L_0^{\mathrm{sep}} \le L_0^{\mathrm{hier}}$. -/
theorem separateSparsity_le_hierarchicalSparsity (H : HierarchicalBooleanFeatureLaw) :
    H.separateSparsity ≤ H.hierarchicalSparsity := by
  linarith [H.separateSparsity_eq, H.hierarchicalSparsity_apply, H.pB_nonneg]

/-- Whenever $0 < p_A$ and $0 < p_{B \mid A}$, separate mutually exclusive features have strictly
lower sparsity than both the expected active feature count $L_0^{\mathrm{hier}} = p_A + p_B$ and
$p_A + p_{B \mid A}$. -/
theorem separateSparsity_lt_hierarchicalSparsity (H : HierarchicalBooleanFeatureLaw)
    (hA : 0 < H.pA) (hBA : 0 < H.pBGivenA) :
    H.separateSparsity < H.hierarchicalSparsity ∧ H.separateSparsity < H.pA + H.pBGivenA := by
  have hB : 0 < H.pB := mul_pos hA hBA
  rw [H.separateSparsity_eq, H.hierarchicalSparsity_apply]
  exact ⟨by linarith, by linarith⟩

private lemma separateDL_sub_hierarchicalDL_eq (H : HierarchicalBooleanFeatureLaw) :
    H.separateDL - H.hierarchicalDL =
      (negMulLog (1 - H.pAOnly) + negMulLog (1 - H.pB) - negMulLog (1 - H.pA)) / Real.log 2 := by
  simp only [separateDL_apply, hierarchicalDL_apply, binEntropyBase2_def, pAOnly_apply, pB_apply]
  have hmul1 : negMulLog (H.pA - H.pA * H.pBGivenA) =
      (1 - H.pBGivenA) * negMulLog H.pA + H.pA * negMulLog (1 - H.pBGivenA) := by
    have : H.pA - H.pA * H.pBGivenA = H.pA * (1 - H.pBGivenA) := by ring
    rw [this, negMulLog_mul]
  have hmul2 : negMulLog (H.pA * H.pBGivenA) =
      H.pBGivenA * negMulLog H.pA + H.pA * negMulLog H.pBGivenA :=
    negMulLog_mul H.pA H.pBGivenA
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub (H.pA - H.pA * H.pBGivenA),
    binEntropy_eq_negMulLog_add_negMulLog_one_sub (H.pA * H.pBGivenA),
    binEntropy_eq_negMulLog_add_negMulLog_one_sub H.pA,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub H.pBGivenA,
    hmul1, hmul2]
  ring

/-- Universal hierarchical coding dominance: for every hierarchical Boolean feature law, the
variable-length hierarchical code requires no more bits than separate mutually exclusive features,
$DL_{\mathrm{hier}} \le DL_{\mathrm{sep}}$. -/
theorem hierarchicalDL_le_separateDL (H : HierarchicalBooleanFeatureLaw) :
    H.hierarchicalDL ≤ H.separateDL := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← sub_nonneg, H.separateDL_sub_hierarchicalDL_eq, div_nonneg_iff]
  refine Or.inl ⟨?_, hlog2.le⟩
  rcases H.pA_nonneg.eq_or_lt with hA0 | hApos
  · simp [pAOnly_apply, pB_apply, ← hA0]
  · set w1 := H.pBGivenA
    set w2 := 1 - H.pBGivenA
    have hw1 : 0 ≤ w1 := H.pBGivenA_nonneg
    have hw2 : 0 ≤ w2 := sub_nonneg.mpr H.pBGivenA_le_one
    have hsum : w1 + w2 = 1 := by ring
    have hcomb1 : w1 • (1 - H.pA) + w2 • (1 : ℝ) = 1 - H.pB := by
      simp only [smul_eq_mul, pB_apply]; dsimp [w1, w2]; ring
    have hcomb2 : w2 • (1 - H.pA) + w1 • (1 : ℝ) = 1 - H.pAOnly := by
      simp only [smul_eq_mul, pAOnly_apply, pB_apply]; dsimp [w1, w2]; ring
    have hconc := strictConcaveOn_negMulLog.concaveOn
    have h1 := hconc.2 (mem_Ici.mpr (sub_nonneg.mpr H.pA_le_one))
      (mem_Ici.mpr zero_le_one) hw1 hw2 hsum
    have h2 := hconc.2 (mem_Ici.mpr (sub_nonneg.mpr H.pA_le_one))
      (mem_Ici.mpr zero_le_one) hw2 hw1 (by linarith)
    rw [hcomb1] at h1
    rw [hcomb2] at h2
    simp only [smul_eq_mul, negMulLog_one, mul_zero, add_zero] at h1 h2
    linarith

/-- Strict hierarchical coding dominance: whenever $0 < p_A$ and $0 < p_{B \mid A} < 1$,
$DL_{\mathrm{hier}} < DL_{\mathrm{sep}}$ strictly (even though
$L_0^{\mathrm{sep}} < L_0^{\mathrm{hier}}$). -/
theorem hierarchicalDL_lt_separateDL (H : HierarchicalBooleanFeatureLaw)
    (hA : 0 < H.pA) (hBA0 : 0 < H.pBGivenA) (hBA1 : H.pBGivenA < 1) :
    H.hierarchicalDL < H.separateDL := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← sub_pos, H.separateDL_sub_hierarchicalDL_eq]
  apply div_pos _ hlog2
  set w1 := H.pBGivenA
  set w2 := 1 - H.pBGivenA
  have hw1 : 0 < w1 := hBA0
  have hw2 : 0 < w2 := sub_pos.mpr hBA1
  have hsum : w1 + w2 = 1 := by ring
  have hne : 1 - H.pA ≠ 1 := by linarith
  have hcomb1 : w1 • (1 - H.pA) + w2 • (1 : ℝ) = 1 - H.pB := by
    simp only [smul_eq_mul, pB_apply]; dsimp [w1, w2]; ring
  have hcomb2 : w2 • (1 - H.pA) + w1 • (1 : ℝ) = 1 - H.pAOnly := by
    simp only [smul_eq_mul, pAOnly_apply, pB_apply]; dsimp [w1, w2]; ring
  have h1 := strictConcaveOn_negMulLog.2 (mem_Ici.mpr (sub_nonneg.mpr H.pA_le_one))
    (mem_Ici.mpr zero_le_one) hne hw1 hw2 hsum
  have h2 := strictConcaveOn_negMulLog.2 (mem_Ici.mpr (sub_nonneg.mpr H.pA_le_one))
    (mem_Ici.mpr zero_le_one) hne hw2 hw1 (by linarith)
  rw [hcomb1] at h1
  rw [hcomb2] at h2
  simp only [smul_eq_mul, negMulLog_one, mul_zero, add_zero] at h1 h2
  linarith

end HierarchicalBooleanFeatureLaw

/-! ### Section 3: Non-Vacuity Benchmarks -/

/-- Non-vacuity benchmark for independent symmetric Boolean features ($p_A = p_B = 1/2$,
$p_{AB} = 1/4$): $\rho = 0$, $L_0^{(3)} = 3/4 < 1 = L_0^{(2)}$, yet $DL_2 = 2 < DL_3$. -/
theorem independentSymmetricBenchmark_noSplitDL_lt_splitDL :
    let L := TwoBooleanFeatureLaw.symmetricLaw (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
    L.pearsonCorr = 0 ∧ L.splitSparsity < L.noSplitSparsity ∧
      L.noSplitDL = 2 ∧ L.noSplitDL < L.splitDL := by
  intro L
  have hH : binEntropyBase2 (1 / 2) = 1 := by
    rw [binEntropyBase2_def, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
      Real.binEntropy_eq_log_two.mpr rfl, div_self (Real.log_pos (by norm_num)).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [L]
    simp only [TwoBooleanFeatureLaw.pearsonCorr_apply, TwoBooleanFeatureLaw.symmetricLaw_pA,
      TwoBooleanFeatureLaw.symmetricLaw_pB, TwoBooleanFeatureLaw.symmetricLaw_pAB]
    norm_num
  · refine L.splitSparsity_lt_noSplitSparsity ?_
    dsimp only [L]; simp only [TwoBooleanFeatureLaw.symmetricLaw_pAB]; norm_num
  · dsimp only [L]
    simp only [TwoBooleanFeatureLaw.noSplitDL_apply, TwoBooleanFeatureLaw.symmetricLaw_pA,
      TwoBooleanFeatureLaw.symmetricLaw_pB, hH]
    norm_num
  · refine L.noSplitDL_lt_splitDL_of_le_prod ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · dsimp only [L]
        simp only [TwoBooleanFeatureLaw.symmetricLaw_pA, TwoBooleanFeatureLaw.symmetricLaw_pB,
          TwoBooleanFeatureLaw.symmetricLaw_pAB]
        norm_num

/-- Non-vacuity benchmark for perfectly correlated symmetric Boolean features
($p_A = p_B = p_{AB} = 1/2$): $\rho = 1$, $L_0^{(3)} = 1/2$, and $DL_3 = 1 < 2 = DL_2$. -/
theorem perfectCorrSymmetricBenchmark_splitDL_lt_noSplitDL :
    let L := TwoBooleanFeatureLaw.symmetricLaw (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    L.pearsonCorr = 1 ∧ L.splitSparsity = 1 / 2 ∧
      L.splitDL = 1 ∧ L.noSplitDL = 2 ∧ L.splitDL < L.noSplitDL := by
  intro L
  have hH : binEntropyBase2 (1 / 2) = 1 := by
    rw [binEntropyBase2_def, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
      Real.binEntropy_eq_log_two.mpr rfl, div_self (Real.log_pos (by norm_num)).ne']
  have hA : L.pA = 1 / 2 := rfl
  have hB : L.pB = 1 / 2 := rfl
  have hAB : L.pAB = 1 / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact L.pearsonCorr_eq_one_of_perfect_corr (hA.trans hB.symm)
      (by rw [hA]; norm_num) (by rw [hA]; norm_num) (hAB.trans hA.symm)
  · rw [L.splitSparsity_eq, hA, hB, hAB]; norm_num
  · rw [L.splitDL_apply, L.pAOnly_apply, L.pBOnly_apply, hA, hB, hAB, sub_self,
      binEntropyBase2_zero, hH]
    norm_num
  · rw [L.noSplitDL_apply, hA, hB, hH]; norm_num
  · exact L.splitDL_lt_noSplitDL_of_perfect_corr (hA.trans hB.symm)
      (by rw [hA]; norm_num) (by rw [hA]; norm_num) (hAB.trans hA.symm)

/-- Non-vacuity benchmark for hierarchical Boolean features ($p_A = 1/2$, $p_{B \mid A} = 1/2$):
$L_0^{\mathrm{sep}} = 1/2 < 3/4 = L_0^{\mathrm{hier}}$ while
$DL_{\mathrm{hier}} = 3/2 < DL_{\mathrm{sep}}$. -/
theorem hierarchicalBenchmark_hierarchicalDL_lt_separateDL :
    let H : HierarchicalBooleanFeatureLaw :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    H.separateSparsity = 1 / 2 ∧ H.hierarchicalSparsity = 3 / 4 ∧
      H.hierarchicalDL = 3 / 2 ∧ H.hierarchicalDL < H.separateDL := by
  intro H
  have hH : binEntropyBase2 (1 / 2) = 1 := by
    rw [binEntropyBase2_def, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
      Real.binEntropy_eq_log_two.mpr rfl, div_self (Real.log_pos (by norm_num)).ne']
  have hA : H.pA = 1 / 2 := rfl
  have hBA : H.pBGivenA = 1 / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [H.separateSparsity_eq, hA]
  · rw [H.hierarchicalSparsity_apply, H.pB_apply, hA, hBA]; norm_num
  · rw [H.hierarchicalDL_apply, hA, hBA, hH]; norm_num
  · exact H.hierarchicalDL_lt_separateDL (by rw [hA]; norm_num)
      (by rw [hBA]; norm_num) (by rw [hBA]; norm_num)

end Papers.arxiv_2410_11179
