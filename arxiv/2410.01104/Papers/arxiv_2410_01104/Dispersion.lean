module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Veličković, Christos
   Perivolaropoulos, Federico Barbero, Razvan Pascanu, "Softmax is not Enough (for Sharp Size
   Generalisation)", arXiv:2410.01104 (v1), https://arxiv.org/abs/2410.01104v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Softmax Attention Dispersion Over Finite Token Vocabularies

This module formalizes the theoretical dispersion results of Veličković, Perivolaropoulos, Barbero,
and Pascanu ("Softmax is not Enough (for Sharp Size Generalisation)", `arXiv:2410.01104v1`) in
standard Lean axioms:

1. **Temperature-scaled and masked softmax**: definitions and basic simplex, positivity, shift, and
   constant-logit identities for `softmaxTemp` and `maskedSoftmaxTemp`, final-token equivalence
   between causal masking and unmasked softmax (`causalLastSoftmaxTemp_eq_softmaxTemp`), and the
   logit spread `logitSpread`.
2. **Uniform dispersion bounds and $\Theta(1/n)$ asymptotics**: upper and lower exponential sandwich
   bounds on `softmaxTemp` in terms of uniform logit bounds (`inv_mul_exp_le_softmaxTemp`,
   `softmaxTemp_le_inv_mul_exp`) and `logitSpread` (`softmaxTemp_bounds_of_logitSpread`), yielding
   the exact $\Theta(1/n)$ decay rate `softmaxTemp_isTheta_inv` as sequence length $n \to \infty$.
3. **Transformer attention dispersion via convex-hull compactness**: reusing
   `IsCompact.convexHull` from `TauCeti.Analysis.Convex.Caratheodory`, multi-layer continuous
   feedforward and row-simplex self-attention architectures (`VocabAttentionLayer`,
   `VocabAttentionStack`), sequence-length-independent compact containment
   (`exists_compact_mem_vocabAttentionStack`), inevitable softmax dispersion over finite token
   vocabularies (`exists_forall_softmaxTemp_lt_of_finite_vocab` and
   `eventually_forall_softmaxTemp_lt_of_finite_vocab`), a direct bridge to Post-LN encoder stacks
   (`exists_forall_softmaxTemp_lt_of_encoderStack`), and an explicit two-layer `Real.tanh`
   non-vacuity witness (`exists_vocabTransformer_dispersion_witness`).

## Main declarations

- `Papers.arxiv_2410_01104.softmaxTemp`, `Papers.arxiv_2410_01104.softmaxTemp_def`,
  `Papers.arxiv_2410_01104.softmaxTemp_apply`, `Papers.arxiv_2410_01104.softmaxTemp_nonneg`,
  `Papers.arxiv_2410_01104.softmaxTemp_pos`, `Papers.arxiv_2410_01104.softmaxTemp_le_one`,
  `Papers.arxiv_2410_01104.sum_softmaxTemp`, `Papers.arxiv_2410_01104.softmaxTemp_add_const`,
  `Papers.arxiv_2410_01104.softmaxTemp_const`.
- `Papers.arxiv_2410_01104.maskedSoftmaxTemp`,
  `Papers.arxiv_2410_01104.maskedSoftmaxTemp_def`,
  `Papers.arxiv_2410_01104.maskedSoftmaxTemp_of_mem`,
  `Papers.arxiv_2410_01104.maskedSoftmaxTemp_of_notMem`,
  `Papers.arxiv_2410_01104.maskedSoftmaxTemp_nonneg`,
  `Papers.arxiv_2410_01104.maskedSoftmaxTemp_pos`,
  `Papers.arxiv_2410_01104.maskedSoftmaxTemp_le_one`,
  `Papers.arxiv_2410_01104.sum_maskedSoftmaxTemp`,
  `Papers.arxiv_2410_01104.causalLastSoftmaxTemp_eq_softmaxTemp`.
- `Papers.arxiv_2410_01104.logitSpread`, `Papers.arxiv_2410_01104.logitSpread_def`,
  `Papers.arxiv_2410_01104.logitSpread_nonneg`, `Papers.arxiv_2410_01104.sub_le_logitSpread`.
- `Papers.arxiv_2410_01104.inv_mul_exp_le_softmaxTemp`,
  `Papers.arxiv_2410_01104.softmaxTemp_le_inv_mul_exp`,
  `Papers.arxiv_2410_01104.softmaxTemp_bounds_of_logitSpread`,
  `Papers.arxiv_2410_01104.softmaxTemp_isTheta_inv`.
- `Papers.arxiv_2410_01104.VocabAttentionLayer`,
  `Papers.arxiv_2410_01104.VocabAttentionLayer.eval`,
  `Papers.arxiv_2410_01104.VocabAttentionLayer.ofANN`,
  `Papers.arxiv_2410_01104.VocabAttentionStack`,
  `Papers.arxiv_2410_01104.VocabAttentionStack.depth`,
  `Papers.arxiv_2410_01104.VocabAttentionStack.eval`,
  `Papers.arxiv_2410_01104.exists_compact_mem_vocabAttentionStack`,
  `Papers.arxiv_2410_01104.exists_forall_softmaxTemp_lt_of_finite_vocab`,
  `Papers.arxiv_2410_01104.eventually_forall_softmaxTemp_lt_of_finite_vocab`,
  `Papers.arxiv_2410_01104.exists_compact_mem_encoderStack`,
  `Papers.arxiv_2410_01104.exists_forall_softmaxTemp_lt_of_encoderStack`,
  `Papers.arxiv_2410_01104.dotProductAttentionWeights`,
  `Papers.arxiv_2410_01104.exists_vocabTransformer_dispersion_witness`.

## Source correspondence

- Motivation and self-attention preliminaries (`arXiv:2410.01104v1`, Section 1):
  temperature-scaled softmax `softmaxTemp`, masked softmax `maskedSoftmaxTemp`, and final-token
  equivalence `causalLastSoftmaxTemp_eq_softmaxTemp` between causal masking and full softmax.
- Softmax dispersion and finite-vocabulary Transformer dispersion (`arXiv:2410.01104v1`, Section 2):
  logit spread `logitSpread`, uniform exponential bounds `inv_mul_exp_le_softmaxTemp`,
  `softmaxTemp_le_inv_mul_exp`, `softmaxTemp_bounds_of_logitSpread`, and $\Theta(1/n)$ decay
  `softmaxTemp_isTheta_inv`; compact representation invariance
  `exists_compact_mem_vocabAttentionStack`, and finite-vocabulary dispersion
  `exists_forall_softmaxTemp_lt_of_finite_vocab` /
  `eventually_forall_softmaxTemp_lt_of_finite_vocab`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_01104

/-! ### Temperature-Scaled and Masked Softmax -/

section SoftmaxTemp

/-- Temperature-scaled softmax probability weight
$\exp(e_i / \theta) / \sum_{k} \exp(e_k / \theta)$ for logit vector `e : Fin n → ℝ` and
temperature `θ : ℝ`. -/
noncomputable def softmaxTemp {n : ℕ} (θ : ℝ) (e : Fin n → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.softmax (fun k ↦ e k / θ) i

/-- Function-level definitional expansion of `softmaxTemp`. -/
lemma softmaxTemp_def {n : ℕ} (θ : ℝ) (e : Fin n → ℝ) :
    softmaxTemp θ e = Finset.univ.softmax (fun k ↦ e k / θ) :=
  rfl

/-- Pointwise evaluation formula for `softmaxTemp`. -/
@[simp, grind =]
lemma softmaxTemp_apply {n : ℕ} (θ : ℝ) (e : Fin n → ℝ) (i : Fin n) :
    softmaxTemp θ e i = Finset.univ.softmax (fun k ↦ e k / θ) i :=
  rfl

/-- Temperature-scaled softmax weights are nonnegative. -/
theorem softmaxTemp_nonneg {n : ℕ} (θ : ℝ) (e : Fin n → ℝ) (i : Fin n) :
    0 ≤ softmaxTemp θ e i :=
  Finset.softmax_nonneg Finset.univ (fun k ↦ e k / θ) i

/-- For `0 < n`, every temperature-scaled softmax weight is strictly positive. -/
theorem softmaxTemp_pos {n : ℕ} (hn : 0 < n) (θ : ℝ) (e : Fin n → ℝ) (i : Fin n) :
    0 < softmaxTemp θ e i :=
  Finset.softmax_pos ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k ↦ e k / θ) i

/-- Every temperature-scaled softmax weight is at most `1`. -/
theorem softmaxTemp_le_one {n : ℕ} (θ : ℝ) (e : Fin n → ℝ) (i : Fin n) :
    softmaxTemp θ e i ≤ 1 :=
  Finset.softmax_le_one (fun k ↦ e k / θ) (Finset.mem_univ i)

/-- For `0 < n`, temperature-scaled softmax weights sum to `1` over `Fin n`. -/
theorem sum_softmaxTemp {n : ℕ} (hn : 0 < n) (θ : ℝ) (e : Fin n → ℝ) :
    ∑ i : Fin n, softmaxTemp θ e i = 1 :=
  Finset.sum_softmax ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k ↦ e k / θ)

/-- Adding a constant `c` to every logit leaves `softmaxTemp θ` unchanged. -/
theorem softmaxTemp_add_const {n : ℕ} (θ : ℝ) (e : Fin n → ℝ) (c : ℝ) :
    softmaxTemp θ (fun k ↦ e k + c) = softmaxTemp θ e := by
  have hdiv : (fun k : Fin n ↦ (e k + c) / θ) = fun k ↦ e k / θ + c / θ := by
    ext k
    exact add_div (e k) c θ
  rw [softmaxTemp_def, hdiv, Finset.softmax_add_const, softmaxTemp_def]

/-- For `0 < n`, temperature-scaled softmax of a constant logit vector is uniform `(n : ℝ)⁻¹`. -/
theorem softmaxTemp_const {n : ℕ} (hn : 0 < n) (θ c : ℝ) (i : Fin n) :
    softmaxTemp θ (fun _ ↦ c) i = (n : ℝ)⁻¹ := by
  rw [softmaxTemp_apply, Finset.softmax_const ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (c / θ) i,
    Finset.card_univ, Fintype.card_fin]

/-- Masked temperature-scaled softmax over an allowed index subset `allowed : Finset (Fin n)`,
returning `0` outside `allowed`. -/
noncomputable def maskedSoftmaxTemp {n : ℕ} (allowed : Finset (Fin n)) (θ : ℝ)
    (e : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ allowed then allowed.softmax (fun k ↦ e k / θ) i else 0

/-- Definitional expansion of `maskedSoftmaxTemp`. -/
lemma maskedSoftmaxTemp_def {n : ℕ} (allowed : Finset (Fin n)) (θ : ℝ)
    (e : Fin n → ℝ) (i : Fin n) :
    maskedSoftmaxTemp allowed θ e i =
      if i ∈ allowed then allowed.softmax (fun k ↦ e k / θ) i else 0 :=
  rfl

/-- On an allowed index `i ∈ allowed`, `maskedSoftmaxTemp` agrees with `allowed.softmax`. -/
lemma maskedSoftmaxTemp_of_mem {n : ℕ} (allowed : Finset (Fin n)) (θ : ℝ)
    (e : Fin n → ℝ) {i : Fin n} (hi : i ∈ allowed) :
    maskedSoftmaxTemp allowed θ e i = allowed.softmax (fun k ↦ e k / θ) i := by
  simp [maskedSoftmaxTemp_def, hi]

/-- Outside `allowed`, `maskedSoftmaxTemp` vanishes. -/
@[simp, grind =]
lemma maskedSoftmaxTemp_of_notMem {n : ℕ} (allowed : Finset (Fin n)) (θ : ℝ)
    (e : Fin n → ℝ) {i : Fin n} (hi : i ∉ allowed) :
    maskedSoftmaxTemp allowed θ e i = 0 := by
  simp [maskedSoftmaxTemp_def, hi]

/-- Masked temperature-scaled softmax weights are always nonnegative. -/
theorem maskedSoftmaxTemp_nonneg {n : ℕ} (allowed : Finset (Fin n)) (θ : ℝ)
    (e : Fin n → ℝ) (i : Fin n) :
    0 ≤ maskedSoftmaxTemp allowed θ e i := by
  by_cases hi : i ∈ allowed
  · rw [maskedSoftmaxTemp_of_mem allowed θ e hi]
    exact Finset.softmax_nonneg allowed (fun k ↦ e k / θ) i
  · rw [maskedSoftmaxTemp_of_notMem allowed θ e hi]

/-- On a nonempty allowed subset, every allowed masked softmax weight is strictly positive. -/
theorem maskedSoftmaxTemp_pos {n : ℕ} {allowed : Finset (Fin n)} (hallowed : allowed.Nonempty)
    (θ : ℝ) (e : Fin n → ℝ) {i : Fin n} (hi : i ∈ allowed) :
    0 < maskedSoftmaxTemp allowed θ e i := by
  rw [maskedSoftmaxTemp_of_mem allowed θ e hi]
  exact Finset.softmax_pos hallowed (fun k ↦ e k / θ) i

/-- Every masked temperature-scaled softmax weight is at most `1`. -/
theorem maskedSoftmaxTemp_le_one {n : ℕ} (allowed : Finset (Fin n)) (θ : ℝ)
    (e : Fin n → ℝ) (i : Fin n) :
    maskedSoftmaxTemp allowed θ e i ≤ 1 := by
  by_cases hi : i ∈ allowed
  · rw [maskedSoftmaxTemp_of_mem allowed θ e hi]
    exact Finset.softmax_le_one (fun k ↦ e k / θ) hi
  · rw [maskedSoftmaxTemp_of_notMem allowed θ e hi]
    norm_num

/-- On a nonempty allowed subset, masked temperature-scaled softmax weights sum to `1` over
`Fin n`. -/
theorem sum_maskedSoftmaxTemp {n : ℕ} {allowed : Finset (Fin n)} (hallowed : allowed.Nonempty)
    (θ : ℝ) (e : Fin n → ℝ) :
    ∑ i : Fin n, maskedSoftmaxTemp allowed θ e i = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ allowed)
    fun i _ hi ↦ maskedSoftmaxTemp_of_notMem allowed θ e hi]
  calc
    ∑ i ∈ allowed, maskedSoftmaxTemp allowed θ e i
      = ∑ i ∈ allowed, allowed.softmax (fun k ↦ e k / θ) i :=
        Finset.sum_congr rfl fun i hi ↦ maskedSoftmaxTemp_of_mem allowed θ e hi
    _ = 1 := Finset.sum_softmax hallowed (fun k ↦ e k / θ)

/-- For `0 < n`, causal masking at the final token `⟨n - 1, _⟩` coincides with unmasked
`softmaxTemp`. -/
theorem causalLastSoftmaxTemp_eq_softmaxTemp {n : ℕ} (hn : 0 < n) (θ : ℝ) (e : Fin n → ℝ) :
    maskedSoftmaxTemp
      (Finset.univ.filter fun j : Fin n ↦ j.val ≤ (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).val)
      θ e = softmaxTemp θ e := by
  have hfilt :
      (Finset.univ.filter fun j : Fin n ↦
        j.val ≤ (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).val) = Finset.univ := by
    refine Finset.filter_true_of_mem fun j _ ↦ ?_
    exact Nat.le_pred_of_lt j.isLt
  ext i
  rw [hfilt, maskedSoftmaxTemp_of_mem Finset.univ θ e (Finset.mem_univ i), softmaxTemp_apply]

/-- Logit spread $\delta = \max_i e_i - \min_j e_j$ of a nonempty logit vector `e : Fin n → ℝ`. -/
noncomputable def logitSpread {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e -
    Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e

/-- Definitional expansion of `logitSpread`. -/
lemma logitSpread_def {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    logitSpread hn e =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e -
        Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e :=
  rfl

/-- The logit spread `logitSpread hn e` is always nonnegative. -/
theorem logitSpread_nonneg {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    0 ≤ logitSpread hn e := by
  rw [logitSpread_def, sub_nonneg]
  exact (Finset.inf'_le e (Finset.mem_univ ⟨0, hn⟩)).trans
    (Finset.le_sup' e (Finset.mem_univ ⟨0, hn⟩))

/-- Every pairwise difference `e i - e j` is bounded above by `logitSpread hn e`. -/
theorem sub_le_logitSpread {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (i j : Fin n) :
    e i - e j ≤ logitSpread hn e := by
  rw [logitSpread_def]
  exact sub_le_sub (Finset.le_sup' e (Finset.mem_univ i))
    (Finset.inf'_le e (Finset.mem_univ j))

end SoftmaxTemp

/-! ### Uniform Dispersion Bounds and $\Theta(1/n)$ Decay -/

section DispersionBounds

/-- Lower exponential bound on temperature-scaled softmax weights when all logits satisfy
`m ≤ e j ≤ M`. -/
theorem inv_mul_exp_le_softmaxTemp {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : 0 < θ)
    {e : Fin n → ℝ} {m M : ℝ} (he : ∀ j, m ≤ e j ∧ e j ≤ M) (k : Fin n) :
    (1 / (n : ℝ)) * Real.exp (-((M - m) / θ)) ≤ softmaxTemp θ e k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : Real.exp (m / θ) ≤ Real.exp (e k / θ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (he k).1 hθ.le)
  have hden : ∑ l : Fin n, Real.exp (e l / θ) ≤ (n : ℝ) * Real.exp (M / θ) := by
    calc
      ∑ l : Fin n, Real.exp (e l / θ)
        ≤ ∑ _ : Fin n, Real.exp (M / θ) :=
          Finset.sum_le_sum fun l _ ↦
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (he l).2 hθ.le)
      _ = (n : ℝ) * Real.exp (M / θ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_pos : 0 < ∑ l : Fin n, Real.exp (e l / θ) :=
    Finset.sum_exp_pos ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun l ↦ e l / θ)
  have hdiv : Real.exp (m / θ) / ((n : ℝ) * Real.exp (M / θ)) ≤
      Real.exp (e k / θ) / ∑ l : Fin n, Real.exp (e l / θ) :=
    div_le_div₀ (Real.exp_nonneg _) hnum hsum_pos hden
  have hrew : Real.exp (m / θ) / ((n : ℝ) * Real.exp (M / θ)) =
      (1 / (n : ℝ)) * Real.exp (-((M - m) / θ)) := by
    rw [div_mul_eq_div_div_swap, one_div_mul_eq_div, ← Real.exp_sub]
    congr 2
    ring
  rw [softmaxTemp_apply, Finset.softmax_apply]
  linarith

/-- Upper exponential bound on temperature-scaled softmax weights when all logits satisfy
`m ≤ e j ≤ M`. -/
theorem softmaxTemp_le_inv_mul_exp {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : 0 < θ)
    {e : Fin n → ℝ} {m M : ℝ} (he : ∀ j, m ≤ e j ∧ e j ≤ M) (k : Fin n) :
    softmaxTemp θ e k ≤ (1 / (n : ℝ)) * Real.exp ((M - m) / θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : Real.exp (e k / θ) ≤ Real.exp (M / θ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (he k).2 hθ.le)
  have hden : (n : ℝ) * Real.exp (m / θ) ≤ ∑ l : Fin n, Real.exp (e l / θ) := by
    calc
      (n : ℝ) * Real.exp (m / θ)
        = ∑ _ : Fin n, Real.exp (m / θ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ l : Fin n, Real.exp (e l / θ) :=
          Finset.sum_le_sum fun l _ ↦
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (he l).1 hθ.le)
  have hden_pos : 0 < (n : ℝ) * Real.exp (m / θ) := mul_pos hn_pos (Real.exp_pos _)
  have hdiv : Real.exp (e k / θ) / ∑ l : Fin n, Real.exp (e l / θ) ≤
      Real.exp (M / θ) / ((n : ℝ) * Real.exp (m / θ)) :=
    div_le_div₀ (Real.exp_nonneg _) hnum hden_pos hden
  have hrew : Real.exp (M / θ) / ((n : ℝ) * Real.exp (m / θ)) =
      (1 / (n : ℝ)) * Real.exp ((M - m) / θ) := by
    rw [div_mul_eq_div_div_swap, one_div_mul_eq_div, ← Real.exp_sub]
    congr 2
    ring
  rw [softmaxTemp_apply, Finset.softmax_apply]
  linarith

/-- Two-sided exponential sandwich bound on `softmaxTemp θ e k` in terms of `logitSpread hn e`. -/
theorem softmaxTemp_bounds_of_logitSpread {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : 0 < θ)
    (e : Fin n → ℝ) (k : Fin n) :
    let δ := logitSpread hn e
    (1 / (n : ℝ)) * Real.exp (-(δ / θ)) ≤ softmaxTemp θ e k ∧
      softmaxTemp θ e k ≤ (1 / (n : ℝ)) * Real.exp (δ / θ) := by
  have he : ∀ j, Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e ≤ e j ∧
      e j ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e := fun j ↦
    ⟨Finset.inf'_le e (Finset.mem_univ j), Finset.le_sup' e (Finset.mem_univ j)⟩
  exact ⟨inv_mul_exp_le_softmaxTemp hn hθ he k, softmaxTemp_le_inv_mul_exp hn hθ he k⟩

/-- Asymptotic $\Theta(1/n)$ dispersion of `softmaxTemp` as `n → ∞` whenever logits remain
uniformly bounded between constants `m` and `M`. -/
theorem softmaxTemp_isTheta_inv {θ : ℝ} (hθ : 0 < θ) (m M : ℝ)
    (e : (n : ℕ) → Fin n → ℝ) (he : ∀ n, 0 < n → ∀ k, m ≤ e n k ∧ e n k ≤ M)
    (k : (n : ℕ) → 0 < n → Fin n) :
    Asymptotics.IsTheta Filter.atTop
      (fun n ↦ if hn : 0 < n then softmaxTemp θ (e n) (k n hn) else 0)
      (fun n ↦ (1 : ℝ) / n) := by
  set c : ℝ := Real.exp ((M - m) / θ)
  have hc_pos : 0 < c := Real.exp_pos _
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < n := hn
    have hle := softmaxTemp_le_inv_mul_exp hn_pos hθ (he n hn_pos) (k n hn_pos)
    rw [dite_eq_left hn_pos, Real.norm_of_nonneg (softmaxTemp_nonneg θ (e n) (k n hn_pos)),
      Real.norm_of_nonneg (by positivity)]
    linarith
  · refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < n := hn
    have hge := inv_mul_exp_le_softmaxTemp hn_pos hθ (he n hn_pos) (k n hn_pos)
    have hmul : (1 : ℝ) / n ≤ c * softmaxTemp θ (e n) (k n hn_pos) := by
      have h1 : (1 : ℝ) / n = c * ((1 / (n : ℝ)) * Real.exp (-((M - m) / θ))) := by
        have hexp : Real.exp ((M - m) / θ) * Real.exp (-((M - m) / θ)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc
          (1 : ℝ) / n = 1 * ((1 : ℝ) / n) := (one_mul _).symm
          _ = (c * Real.exp (-((M - m) / θ))) * ((1 : ℝ) / n) := by rw [hexp]
          _ = c * ((1 / (n : ℝ)) * Real.exp (-((M - m) / θ))) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hge hc_pos.le
    rw [dite_eq_left hn_pos, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (softmaxTemp_nonneg θ (e n) (k n hn_pos))]
    exact hmul

end DispersionBounds

/-! ### Compactness of Convex Hulls and Transformer Dispersion -/

section TransformerDispersion

/-- A single continuous feed-forward + attention-value layer mapping sequences in
`EuclideanSpace ℝ (Fin dIn)` to sequences in `EuclideanSpace ℝ (Fin dOut)`. -/
structure VocabAttentionLayer (dIn dOut : ℕ) where
  /-- Intermediate hidden dimension after the positionwise feed-forward network. -/
  dMid : ℕ
  /-- Continuous positionwise feed-forward map `f_i : ℝ^{dIn} → ℝ^{dMid}`. -/
  ffn : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dMid)
  /-- Continuity of the positionwise feed-forward map. -/
  continuous_ffn : Continuous ffn
  /-- Continuous positionwise value map `v_i : ℝ^{dMid} → ℝ^{dOut}`. -/
  val : EuclideanSpace ℝ (Fin dMid) → EuclideanSpace ℝ (Fin dOut)
  /-- Continuity of the positionwise value map. -/
  continuous_val : Continuous val

namespace VocabAttentionLayer

/-- Evaluate a `VocabAttentionLayer` on token sequence `X` and row-stochastic attention weight
matrix `w : Fin n → Fin n → ℝ`. -/
noncomputable def eval {dIn dOut : ℕ} (L : VocabAttentionLayer dIn dOut)
    {n : ℕ} (w : Fin n → Fin n → ℝ) (X : Fin n → EuclideanSpace ℝ (Fin dIn))
    (r : Fin n) : EuclideanSpace ℝ (Fin dOut) :=
  ∑ c : Fin n, w r c • L.val (L.ffn (X c))

/-- Definitional expansion of `VocabAttentionLayer.eval`. -/
lemma eval_def {dIn dOut : ℕ} (L : VocabAttentionLayer dIn dOut)
    {n : ℕ} (w : Fin n → Fin n → ℝ) (X : Fin n → EuclideanSpace ℝ (Fin dIn)) :
    L.eval w X = fun r ↦ ∑ c : Fin n, w r c • L.val (L.ffn (X c)) :=
  rfl

/-- Pointwise evaluation formula for `VocabAttentionLayer.eval`. -/
@[simp, grind =]
lemma eval_apply {dIn dOut : ℕ} (L : VocabAttentionLayer dIn dOut)
    {n : ℕ} (w : Fin n → Fin n → ℝ) (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (r : Fin n) :
    L.eval w X r = ∑ c : Fin n, w r c • L.val (L.ffn (X c)) :=
  rfl

/-- Construct a `VocabAttentionLayer d d` directly from two `NeuralNetwork.ANN` feedforward
networks with continuous activation `act`. -/
def ofANN {d : ℕ} (ffnNet valNet : NeuralNetwork.ANN)
    (act : ℝ → ℝ) (hact : Continuous act)
    (hffnIn : ffnNet.inDim = d) (hffnOut : ffnNet.outDim = d)
    (hvalIn : valNet.inDim = d) (hvalOut : valNet.outDim = d) :
    VocabAttentionLayer d d where
  dMid := d
  ffn := ffnNet.realizeEuclidVec act hffnIn hffnOut
  continuous_ffn := ffnNet.continuous_realizeEuclidVec hact hffnIn hffnOut
  val := valNet.realizeEuclidVec act hvalIn hvalOut
  continuous_val := valNet.continuous_realizeEuclidVec hact hvalIn hvalOut

end VocabAttentionLayer

/-- Multi-layer composition of `VocabAttentionLayer` blocks mapping sequences in
`EuclideanSpace ℝ (Fin dIn)` to sequences in `EuclideanSpace ℝ (Fin dOut)`. -/
inductive VocabAttentionStack : ℕ → ℕ → Type
  /-- Zero-layer identity stack. -/
  | nil {d : ℕ} : VocabAttentionStack d d
  /-- Prepending a layer `head` before a stack `tail`. -/
  | cons {dIn dMid dOut : ℕ} (head : VocabAttentionLayer dIn dMid)
      (tail : VocabAttentionStack dMid dOut) : VocabAttentionStack dIn dOut

namespace VocabAttentionStack

/-- Number of attention layers in a `VocabAttentionStack`. -/
@[reducible]
def depth : {dIn dOut : ℕ} → VocabAttentionStack dIn dOut → ℕ
  | _, _, nil => 0
  | _, _, cons _ tail => tail.depth + 1

/-- Depth of an empty `VocabAttentionStack`. -/
lemma depth_nil {d : ℕ} : (nil : VocabAttentionStack d d).depth = 0 :=
  rfl

/-- Depth of a nonempty `VocabAttentionStack`. -/
lemma depth_cons {dIn dMid dOut : ℕ} (head : VocabAttentionLayer dIn dMid)
    (tail : VocabAttentionStack dMid dOut) :
    (cons head tail).depth = tail.depth + 1 :=
  rfl

/-- Evaluate a `VocabAttentionStack` on sequence `X` with per-layer attention weights `α`. -/
noncomputable def eval : {dIn dOut : ℕ} → (stack : VocabAttentionStack dIn dOut) →
    {n : ℕ} → (Fin stack.depth → Fin n → Fin n → ℝ) →
    (Fin n → EuclideanSpace ℝ (Fin dIn)) → Fin n → EuclideanSpace ℝ (Fin dOut)
  | _, _, nil => fun _ X ↦ X
  | _, _, cons head tail => fun α X ↦
      tail.eval (fun i ↦ α i.succ) (head.eval (α 0) X)

/-- Evaluation of an empty `VocabAttentionStack` is the identity on sequences. -/
lemma eval_nil {d n : ℕ} (α : Fin (nil : VocabAttentionStack d d).depth → Fin n → Fin n → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (nil : VocabAttentionStack d d).eval α X = X :=
  rfl

/-- Evaluation of `cons head tail` applies `head` with `α 0` followed by `tail`. -/
lemma eval_cons {dIn dMid dOut n : ℕ} (head : VocabAttentionLayer dIn dMid)
    (tail : VocabAttentionStack dMid dOut)
    (α : Fin (cons head tail).depth → Fin n → Fin n → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) :
    (cons head tail).eval α X = tail.eval (fun i ↦ α i.succ) (head.eval (α 0) X) :=
  rfl

end VocabAttentionStack

/-- For any compact input set `C` and stack `stack`, there exists a compact output set `C'`
(independent of sequence length `n`) containing `stack.eval α X j` for every row-simplex
attention schedule `α` and every sequence `X` taking values in `C`. -/
theorem exists_compact_mem_vocabAttentionStack :
    ∀ {dIn dOut : ℕ} (stack : VocabAttentionStack dIn dOut)
      {C : Set (EuclideanSpace ℝ (Fin dIn))}, IsCompact C →
      ∃ C' : Set (EuclideanSpace ℝ (Fin dOut)), IsCompact C' ∧
        ∀ (n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin dIn)), (∀ j, X j ∈ C) →
          ∀ (α : Fin stack.depth → Fin n → Fin n → ℝ),
            (∀ i r c, 0 ≤ α i r c) → (∀ i r, ∑ c, α i r c = 1) →
            ∀ j : Fin n, stack.eval α X j ∈ C'
  | _, _, .nil, C, hC => ⟨C, hC, fun _ _ hX _ _ _ j ↦ hX j⟩
  | _, _, .cons head tail, C, hC => by
    let C₁ : Set (EuclideanSpace ℝ (Fin head.dMid)) := head.ffn '' C
    have hC₁ : IsCompact C₁ := hC.image head.continuous_ffn
    let C₂ := head.val '' C₁
    have hC₂ : IsCompact C₂ := hC₁.image head.continuous_val
    let C₃ := convexHull ℝ C₂
    have hC₃ : IsCompact C₃ := hC₂.convexHull
    obtain ⟨C', hC', htail⟩ := exists_compact_mem_vocabAttentionStack tail hC₃
    refine ⟨C', hC', fun n X hX α hnonneg hsum j ↦ ?_⟩
    have hhead : ∀ r : Fin n, head.eval (α 0) X r ∈ C₃ := by
      intro r
      rw [VocabAttentionLayer.eval_apply]
      refine (convex_convexHull ℝ C₂).sum_mem (fun c _ ↦ hnonneg 0 r c) (hsum 0 r) fun c _ ↦ ?_
      exact subset_convexHull ℝ C₂ ⟨head.ffn (X c), ⟨X c, hX c, rfl⟩, rfl⟩
    exact htail n (head.eval (α 0) X) hhead (fun i ↦ α i.succ)
      (fun i ↦ hnonneg i.succ) (fun i ↦ hsum i.succ) j

/-- Over any finite token vocabulary `V`, dot-product attention weights in any multi-layer
continuous feedforward + row-simplex attention stack disperse uniformly below any `ε > 0` for all
sufficiently large sequence lengths `n ≥ N`. -/
theorem exists_forall_softmaxTemp_lt_of_finite_vocab {m k : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin m)))
    (queryNet keyNet : VocabAttentionStack m k)
    {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ∀ (X : Fin n → EuclideanSpace ℝ (Fin m)), (∀ j, X j ∈ V) →
        ∀ (αQ : Fin queryNet.depth → Fin n → Fin n → ℝ),
          (∀ i r c, 0 ≤ αQ i r c) → (∀ i r, ∑ c, αQ i r c = 1) →
        ∀ (αK : Fin keyNet.depth → Fin n → Fin n → ℝ),
          (∀ i r c, 0 ≤ αK i r c) → (∀ i r, ∑ c, αK i r c = 1) →
        ∀ (qIdx : Fin n),
          let e : Fin n → ℝ := fun j ↦
            @inner ℝ _ _ (queryNet.eval αQ X qIdx) (keyNet.eval αK X j)
          ∀ j : Fin n, softmaxTemp θ e j < ε := by
  obtain ⟨CQ, hCQ, hQ⟩ :=
    exists_compact_mem_vocabAttentionStack queryNet (V.finite_toSet.isCompact)
  obtain ⟨CK, hCK, hK⟩ :=
    exists_compact_mem_vocabAttentionStack keyNet (V.finite_toSet.isCompact)
  let S : Set ℝ :=
    (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      @inner ℝ _ _ p.1 p.2) '' (CQ ×ˢ CK)
  have hS : IsCompact S := (hCQ.prod hCK).image continuous_inner
  obtain ⟨M, hM⟩ := hS.bddAbove
  obtain ⟨m₀, hm₀⟩ := hS.bddBelow
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((M - m₀) / θ) / ε)
  have hN_pos : 0 < N := by
    have hpos : 0 < Real.exp ((M - m₀) / θ) / ε := div_pos (Real.exp_pos _) hε
    exact Nat.cast_pos.mp (hpos.trans hN)
  refine ⟨N, hN_pos, fun n hn X hX αQ hαQ0 hαQ1 αK hαK0 hαK1 qIdx ↦ ?_⟩
  intro e j
  have hn_pos : 0 < n := hN_pos.trans_le hn
  have he_bounds : ∀ r : Fin n, m₀ ≤ e r ∧ e r ≤ M := by
    intro r
    have hrS : e r ∈ S :=
      ⟨(queryNet.eval αQ X qIdx, keyNet.eval αK X r),
        ⟨hQ n X hX αQ hαQ0 hαQ1 qIdx, hK n X hX αK hαK0 hαK1 r⟩, rfl⟩
    exact ⟨hm₀ hrS, hM hrS⟩
  have hle := softmaxTemp_le_inv_mul_exp hn_pos hθ he_bounds j
  have hn_real : Real.exp ((M - m₀) / θ) / ε < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hn)
  have hlt : (1 / (n : ℝ)) * Real.exp ((M - m₀) / θ) < ε := by
    rw [one_div_mul_eq_div, div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
    rw [div_lt_iff₀ hε] at hn_real
    linarith
  exact hle.trans_lt hlt

/-- Filter-asymptotic formulation (`Filter.atTop`) of finite-vocabulary attention dispersion. -/
theorem eventually_forall_softmaxTemp_lt_of_finite_vocab {m k : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin m)))
    (queryNet keyNet : VocabAttentionStack m k)
    {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ∀ (X : Fin n → EuclideanSpace ℝ (Fin m)), (∀ j, X j ∈ V) →
        ∀ (αQ : Fin queryNet.depth → Fin n → Fin n → ℝ),
          (∀ i r c, 0 ≤ αQ i r c) → (∀ i r, ∑ c, αQ i r c = 1) →
        ∀ (αK : Fin keyNet.depth → Fin n → Fin n → ℝ),
          (∀ i r c, 0 ≤ αK i r c) → (∀ i r, ∑ c, αK i r c = 1) →
        ∀ (qIdx : Fin n),
          let e : Fin n → ℝ := fun j ↦
            @inner ℝ _ _ (queryNet.eval αQ X qIdx) (keyNet.eval αK X j)
          ∀ j : Fin n, softmaxTemp θ e j < ε := by
  obtain ⟨N, _, hN⟩ := exists_forall_softmaxTemp_lt_of_finite_vocab V queryNet keyNet hθ hε
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

end TransformerDispersion

/-! ### Post-LN Transformer Encoder Bridge and Non-Vacuity Witness -/

section EncoderBridge

private lemma exists_compact_mem_encoderLayer {h d_model d_k d_v d_ff : ℕ}
    (L : NeuralNetwork.TransformerEncoderLayer h d_model d_k d_v d_ff)
    {act : ℝ → ℝ} (hact : Continuous act) {eps : ℝ} (heps : 0 < eps)
    {C : Set (Fin d_model → ℝ)} (hC : IsCompact C) :
    ∃ C' : Set (Fin d_model → ℝ), IsCompact C' ∧
      ∀ (n : ℕ) (X : Fin n → Fin d_model → ℝ), (∀ j, X j ∈ C) →
        ∀ j : Fin n, L.eval act eps X j ∈ C' := by
  let C_head : Fin h → Set (Fin d_v → ℝ) := fun r ↦
    convexHull ℝ ((L.selfAttn.heads r).wv.eval '' C)
  have hC_head : ∀ r, IsCompact (C_head r) := fun r ↦
    (hC.image (L.selfAttn.heads r).wv.continuous_eval).convexHull
  let C_heads : Set (Fin h → Fin d_v → ℝ) := Set.pi Set.univ C_head
  have hC_heads : IsCompact C_heads := isCompact_univ_pi hC_head
  let packHeads : (Fin h → Fin d_v → ℝ) → (Fin (h * d_v) → ℝ) := fun H s ↦
    H (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
  have hpack : Continuous packHeads := by fun_prop
  let C_concat : Set (Fin (h * d_v) → ℝ) := packHeads '' C_heads
  have hC_concat : IsCompact C_concat := hC_heads.image hpack
  let C_attn : Set (Fin d_model → ℝ) := L.selfAttn.wo.eval '' C_concat
  have hC_attn : IsCompact C_attn := hC_concat.image L.selfAttn.wo.continuous_eval
  let C_res1 : Set (Fin d_model → ℝ) :=
    (fun p : (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦ p.1 + p.2) '' (C ×ˢ C_attn)
  have hC_res1 : IsCompact C_res1 := (hC.prod hC_attn).image continuous_add
  have hnorm1 : Continuous (L.norm1.eval eps) :=
    (L.norm1.contDiff_eval heps (r := 0)).continuous
  let C_h1 : Set (Fin d_model → ℝ) := L.norm1.eval eps '' C_res1
  have hC_h1 : IsCompact C_h1 := hC_res1.image hnorm1
  have hffn : Continuous (L.ffn.eval act) :=
    L.ffn.fc2.continuous_eval.comp
      ((NeuralNetwork.continuous_multidimAct hact).comp L.ffn.fc1.continuous_eval)
  let C_ffn : Set (Fin d_model → ℝ) := L.ffn.eval act '' C_h1
  have hC_ffn : IsCompact C_ffn := hC_h1.image hffn
  let C_res2 : Set (Fin d_model → ℝ) :=
    (fun p : (Fin d_model → ℝ) × (Fin d_model → ℝ) ↦ p.1 + p.2) '' (C_h1 ×ˢ C_ffn)
  have hC_res2 : IsCompact C_res2 := (hC_h1.prod hC_ffn).image continuous_add
  have hnorm2 : Continuous (L.norm2.eval eps) :=
    (L.norm2.contDiff_eval heps (r := 0)).continuous
  let C' : Set (Fin d_model → ℝ) := L.norm2.eval eps '' C_res2
  refine ⟨C', hC_res2.image hnorm2, fun n X hX j ↦ ?_⟩
  have hj_full : (NeuralNetwork.fullMask n n j).Nonempty :=
    ⟨j, NeuralNetwork.mem_fullMask j j⟩
  have hheads_mem : (fun r ↦ (L.selfAttn.heads r).eval (NeuralNetwork.fullMask n n) X X j) ∈
      C_heads := by
    intro r _
    have hmem := NeuralNetwork.scaledDotProductAttention_mem_convexHull
      (fun u ↦ (L.selfAttn.heads r).wq.eval (X u))
      (fun v ↦ (L.selfAttn.heads r).wk.eval (X v))
      (fun v ↦ (L.selfAttn.heads r).wv.eval (X v))
      hj_full
    refine convexHull_mono ?_ hmem
    rintro _ ⟨v, _, rfl⟩
    exact ⟨X v, hX v, rfl⟩
  have hconcat_mem : L.selfAttn.concatHeads (NeuralNetwork.fullMask n n) X X j ∈ C_concat :=
    ⟨fun r ↦ (L.selfAttn.heads r).eval (NeuralNetwork.fullMask n n) X X j, hheads_mem, rfl⟩
  have hattn_mem : L.selfAttn.eval (NeuralNetwork.fullMask n n) X X j ∈ C_attn :=
    ⟨_, hconcat_mem, rfl⟩
  have hh1_mem : L.attnSublayer eps X j ∈ C_h1 :=
    ⟨X j + L.selfAttn.eval (NeuralNetwork.fullMask n n) X X j,
      ⟨(X j, L.selfAttn.eval (NeuralNetwork.fullMask n n) X X j), ⟨hX j, hattn_mem⟩, rfl⟩,
      rfl⟩
  have hffn_mem : L.ffn.eval act (L.attnSublayer eps X j) ∈ C_ffn :=
    ⟨L.attnSublayer eps X j, hh1_mem, rfl⟩
  exact ⟨L.attnSublayer eps X j + L.ffn.eval act (L.attnSublayer eps X j),
    ⟨(L.attnSublayer eps X j, L.ffn.eval act (L.attnSublayer eps X j)),
      ⟨hh1_mem, hffn_mem⟩, rfl⟩,
    rfl⟩

/-- Any Post-LN `TransformerEncoderLayer.evalStack` maps sequences over a compact set `C` into a
fixed compact set `C'` independent of sequence length `n`. -/
theorem exists_compact_mem_encoderStack {h d_model d_k d_v d_ff : ℕ}
    (layers : List (NeuralNetwork.TransformerEncoderLayer h d_model d_k d_v d_ff))
    {act : ℝ → ℝ} (hact : Continuous act) {eps : ℝ} (heps : 0 < eps)
    {C : Set (Fin d_model → ℝ)} (hC : IsCompact C) :
    ∃ C' : Set (Fin d_model → ℝ), IsCompact C' ∧
      ∀ (n : ℕ) (X : Fin n → Fin d_model → ℝ), (∀ j, X j ∈ C) →
        ∀ j : Fin n, NeuralNetwork.TransformerEncoderLayer.evalStack layers act eps X j ∈ C' := by
  induction layers generalizing C with
  | nil => exact ⟨C, hC, fun _ _ hX j ↦ hX j⟩
  | cons L rest ih =>
    obtain ⟨C₁, hC₁, hL⟩ := exists_compact_mem_encoderLayer L hact heps hC
    obtain ⟨C', hC', hrest⟩ := ih hC₁
    exact ⟨C', hC', fun n X hX j ↦ hrest n (L.eval act eps X) (hL n X hX) j⟩

/-- Even with Post-LN residual connections and LayerNorm (`0 < eps`), dot-product attention logits
in a `TransformerEncoderLayer.evalStack` over a finite vocabulary `V` disperse below any `ε > 0`
for all sufficiently large sequence lengths `n ≥ N`. -/
theorem exists_forall_softmaxTemp_lt_of_encoderStack
    {h d_model d_k d_v d_ff : ℕ}
    (V : Finset (Fin d_model → ℝ))
    (layers : List (NeuralNetwork.TransformerEncoderLayer h d_model d_k d_v d_ff))
    (wq wk : NeuralNetwork.AffineLayer d_model d_k)
    {act : ℝ → ℝ} (hact : Continuous act)
    {eps : ℝ} (heps : 0 < eps)
    {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ∀ (X : Fin n → Fin d_model → ℝ), (∀ j, X j ∈ V) →
        ∀ (qIdx : Fin n),
          let Z := NeuralNetwork.TransformerEncoderLayer.evalStack layers act eps X
          let e : Fin n → ℝ := fun j ↦
            @inner ℝ (EuclideanSpace ℝ (Fin d_k)) _
              (WithLp.toLp 2 (wq.eval (Z qIdx))) (WithLp.toLp 2 (wk.eval (Z j)))
          ∀ j : Fin n, softmaxTemp θ e j < ε := by
  obtain ⟨C', hC', hstack⟩ :=
    exists_compact_mem_encoderStack layers hact heps V.finite_toSet.isCompact
  have htoLp : Continuous (WithLp.toLp 2 : (Fin d_k → ℝ) → EuclideanSpace ℝ (Fin d_k)) :=
    PiLp.continuous_toLp 2 fun _ : Fin d_k ↦ ℝ
  let CQ : Set (EuclideanSpace ℝ (Fin d_k)) := (fun x ↦ WithLp.toLp 2 (wq.eval x)) '' C'
  let CK : Set (EuclideanSpace ℝ (Fin d_k)) := (fun x ↦ WithLp.toLp 2 (wk.eval x)) '' C'
  have hCQ : IsCompact CQ := hC'.image (htoLp.comp wq.continuous_eval)
  have hCK : IsCompact CK := hC'.image (htoLp.comp wk.continuous_eval)
  let S : Set ℝ :=
    (fun p : EuclideanSpace ℝ (Fin d_k) × EuclideanSpace ℝ (Fin d_k) ↦
      @inner ℝ _ _ p.1 p.2) '' (CQ ×ˢ CK)
  have hS : IsCompact S := (hCQ.prod hCK).image continuous_inner
  obtain ⟨M, hM⟩ := hS.bddAbove
  obtain ⟨m₀, hm₀⟩ := hS.bddBelow
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((M - m₀) / θ) / ε)
  have hN_pos : 0 < N := by
    have hpos : 0 < Real.exp ((M - m₀) / θ) / ε := div_pos (Real.exp_pos _) hε
    exact Nat.cast_pos.mp (hpos.trans hN)
  refine ⟨N, hN_pos, fun n hn X hX qIdx ↦ ?_⟩
  intro Z e j
  have hn_pos : 0 < n := hN_pos.trans_le hn
  have he_bounds : ∀ r : Fin n, m₀ ≤ e r ∧ e r ≤ M := by
    intro r
    have hrS : e r ∈ S :=
      ⟨(WithLp.toLp 2 (wq.eval (Z qIdx)), WithLp.toLp 2 (wk.eval (Z r))),
        ⟨⟨Z qIdx, hstack n X hX qIdx, rfl⟩, ⟨Z r, hstack n X hX r, rfl⟩⟩, rfl⟩
    exact ⟨hm₀ hrS, hM hrS⟩
  have hle := softmaxTemp_le_inv_mul_exp hn_pos hθ he_bounds j
  have hn_real : Real.exp ((M - m₀) / θ) / ε < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hn)
  have hlt : (1 / (n : ℝ)) * Real.exp ((M - m₀) / θ) < ε := by
    rw [one_div_mul_eq_div, div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
    rw [div_lt_iff₀ hε] at hn_real
    linarith
  exact hle.trans_lt hlt

end EncoderBridge

section Witness

private def witnessAffine1 : NeuralNetwork.AffineLayer 2 2 where
  weight := Matrix.of ![![1, 1], ![-1, 1]]
  bias := ![1, 0]

private def witnessAffine2 : NeuralNetwork.AffineLayer 2 2 where
  weight := Matrix.of ![![1, 0], ![0, 1]]
  bias := ![0, 1]

private def witnessFfnANN : NeuralNetwork.ANN where
  inDim := 2
  outDim := 2
  chain := NeuralNetwork.ANNChain.cons witnessAffine1
    (NeuralNetwork.ANNChain.single witnessAffine2)

private def witnessValANN : NeuralNetwork.ANN where
  inDim := 2
  outDim := 2
  chain := NeuralNetwork.ANNChain.cons witnessAffine2
    (NeuralNetwork.ANNChain.single witnessAffine1)

private noncomputable def witnessLayer₁ : VocabAttentionLayer 2 2 :=
  VocabAttentionLayer.ofANN witnessFfnANN witnessValANN Real.tanh
    (NeuralNetwork.contDiff_tanh (k := 0)).continuous rfl rfl rfl rfl

private noncomputable def witnessLayer₂ : VocabAttentionLayer 2 2 :=
  VocabAttentionLayer.ofANN witnessValANN witnessFfnANN Real.tanh
    (NeuralNetwork.contDiff_tanh (k := 0)).continuous rfl rfl rfl rfl

private noncomputable def witnessStack : VocabAttentionStack 2 2 :=
  VocabAttentionStack.cons witnessLayer₁
    (VocabAttentionStack.cons witnessLayer₂ VocabAttentionStack.nil)

/-- Single-layer dot-product attention weights $\mathtt{softmax}_\theta(\langle Q_r, K_c \rangle)$
for query and key token sequences `Q` and `K`. -/
noncomputable def dotProductAttentionWeights {n d : ℕ} (θ : ℝ)
    (Q K : Fin n → EuclideanSpace ℝ (Fin d)) (r c : Fin n) : ℝ :=
  softmaxTemp θ (fun j ↦ @inner ℝ _ _ (Q r) (K j)) c

/-- Intended-domain non-vacuity witness: an explicit nontrivial 2-layer `VocabAttentionStack 2 2`
built from `NeuralNetwork.ANN` with `Real.tanh`, a 3-token vocabulary in
`EuclideanSpace ℝ (Fin 2)`, and concrete dot-product `softmaxTemp 1` attention weights, proving
simultaneous satisfiability of all hypotheses and explicit uniform dispersion below `1 / 10`. -/
theorem exists_vocabTransformer_dispersion_witness :
    ∃ (V : Finset (EuclideanSpace ℝ (Fin 2)))
      (L₁ L₂ : VocabAttentionLayer 2 2),
      V.card = 3 ∧
      let stack := VocabAttentionStack.cons L₁
        (VocabAttentionStack.cons L₂ VocabAttentionStack.nil)
      stack.depth = 2 ∧
      ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
        ∀ (X : Fin n → EuclideanSpace ℝ (Fin 2)), (∀ j, X j ∈ V) →
          let w₀ := dotProductAttentionWeights 1 X X
          let H₁ := L₁.eval w₀ X
          let w₁ := dotProductAttentionWeights 1 H₁ H₁
          let α : Fin stack.depth → Fin n → Fin n → ℝ := fun i ↦
            if i.val = 0 then w₀ else w₁
          (∀ i r c, 0 ≤ α i r c) ∧ (∀ i r, ∑ c, α i r c = 1) ∧
          ∀ (qIdx : Fin n),
            let e : Fin n → ℝ := fun j ↦
              @inner ℝ _ _ (stack.eval α X qIdx) (stack.eval α X j)
            ∀ j : Fin n, softmaxTemp 1 e j < 1 / 10 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  have h01 : v₀ ≠ v₁ := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [v₀, v₁] at hc
  have h02 : v₀ ≠ v₂ := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [v₀, v₂] at hc
  have h12 : v₁ ≠ v₂ := by
    intro h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [v₁, v₂] at hc
  let V : Finset (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂}
  have hV_card : V.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr h12
    · simp [h01, h02]
  obtain ⟨N, hN_pos, hdisp⟩ :=
    exists_forall_softmaxTemp_lt_of_finite_vocab V witnessStack witnessStack
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨V, witnessLayer₁, witnessLayer₂, hV_card, rfl, N, hN_pos, fun n hNn X hX ↦ ?_⟩
  have hn : 0 < n := hN_pos.trans_le hNn
  let w₀ := dotProductAttentionWeights 1 X X
  let H₁ := witnessLayer₁.eval w₀ X
  let w₁ := dotProductAttentionWeights 1 H₁ H₁
  let α : Fin witnessStack.depth → Fin n → Fin n → ℝ := fun i ↦
    if i.val = 0 then w₀ else w₁
  have hα0 : ∀ i r c, 0 ≤ α i r c := by
    intro i r c
    dsimp only [α]
    split_ifs <;> exact softmaxTemp_nonneg 1 _ c
  have hα1 : ∀ i r, ∑ c, α i r c = 1 := by
    intro i r
    dsimp only [α]
    split_ifs <;> exact sum_softmaxTemp hn 1 _
  refine ⟨hα0, hα1, fun qIdx ↦ ?_⟩
  exact hdisp n hNn X hX α hα0 hα1 α hα0 hα1 qIdx

end Witness

end Papers.arxiv_2410_01104
