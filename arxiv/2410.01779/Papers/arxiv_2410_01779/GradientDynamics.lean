module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuandong Tian, "Composing Global Solutions
   to Reasoning Tasks via Algebraic Objects in Neural Nets", arXiv:2410.01779 (v1),
   https://arxiv.org/abs/2410.01779v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2410_01779.GlobalSolutions
public import Papers.arxiv_2410_01779.PotentialFlow

/-!
# Zero-Loss Paths, $L_2$ Norm Preference, and Gaussian Infinite-Width Limit

This module formalizes Section 6 (Theorems 5 and 6) of `arXiv:2410.01779v1` under standard Lean
axioms, building on `PotentialFlow` (Lemma 6 and Wirtinger/MP Jacobian infrastructure) and
`GlobalSolutions`:

1. **Global-minimizer characterization and continuous zero-loss paths (Theorem 5 Part 1)**:
   `spectralLossReal_eq_zero_iff`, `isUnitWeight_of_spectralLossReal_eq_zero`,
   `isUnitWeight_factor_of_mul_global_opt`, `unitWeightPath`, and continuous zero-loss paths
   connecting $\mathbf{e} * \mathbf{z}'$ to $\mathbf{y} * \mathbf{z}'$ both under
   `SatisfiesSufficientGlobalCond z'` (`exists_zero_loss_continuous_path`) and for arbitrary
   global minimizers (`spectralLossReal = 0`, `z'.IsZeroDC`) when `y` is frequency-uniform on
   banks `.a` and `.b` (`exists_zero_loss_continuous_path_of_freqUniform`), together with a
   compiling disproof showing `unitWeightPath` fails on non-sufficient `solF46Real` when `y` is
   frequency-varying (`unitWeightPath_solF46_counterexample`).
2. **$L_2$-norm preference for lower-order solutions (Theorem 5 Part 2)**: AM-GM and simplex
   bounds (`three_mul_rpow_two_div_three_le_add_sq`, `three_le_sum_norm_sq_of_sum_mul_eq_one`,
   `freqNormSq_mul_unit_ge`), lower-order preference under bank-norm balance
   (`normSq_augmentedIdentity_mul_le`), and a compiling counterexample showing the inequality fails
   without bank balance (`normSq_augmentedIdentity_mul_le_unbalanced_counterexample`).
3. **Gaussian infinite-width limit (Theorem 6)**: genuine i.i.d. complex Gaussian initialization
   via `MeasureTheory.Measure.infinitePi` and `ProbabilityTheory.gaussianReal`, proving almost-sure
   infinite-width diagonal convergence of $q^{-1} J J^*$ and decoupled sum-potential flow via
   `ProbabilityTheory.strong_law_ae` (`ae_tendsto_spCrossGramEntry_gaussianInit`,
   `ae_tendsto_mpPotentialFlow_gaussianInit`).

## Main declarations

* `Papers.arxiv_2410_01779.spectralLossReal_eq_zero_iff`,
  `Papers.arxiv_2410_01779.isUnitWeight_of_spectralLossReal_eq_zero`,
  `Papers.arxiv_2410_01779.isUnitWeight_factor_of_mul_global_opt`
* `Papers.arxiv_2410_01779.exists_zero_loss_continuous_path`,
  `Papers.arxiv_2410_01779.exists_zero_loss_continuous_path_of_freqUniform`,
  `Papers.arxiv_2410_01779.unitWeightPath_solF46_counterexample`
* `Papers.arxiv_2410_01779.freqNormSq_mul_unit_ge`,
  `Papers.arxiv_2410_01779.normSq_augmentedIdentity_mul_le`,
  `Papers.arxiv_2410_01779.normSq_augmentedIdentity_mul_le_unbalanced_counterexample`
* `Papers.arxiv_2410_01779.gaussianInitMeasure`, `Papers.arxiv_2410_01779.gaussianRawWeight`,
  `Papers.arxiv_2410_01779.ae_tendsto_spCrossGramEntry_gaussianInit`,
  `Papers.arxiv_2410_01779.ae_tendsto_mpPotentialFlow_gaussianInit`,
  `Papers.arxiv_2410_01779.exists_gaussian_seq_tendsto_spCrossGramEntry`

## Source correspondence

* Section 6, Theorem 5 (`thm:loworderfirst`, `neurips2025.tex:565-568`, `proofs2.tex:502-548`):
  `spectralLossReal_eq_zero_iff`, `isUnitWeight_of_spectralLossReal_eq_zero`,
  `isUnitWeight_factor_of_mul_global_opt`, `augmentedIdentity`, `tripleProductPath`,
  `unitWeightPath`, `exists_zero_loss_continuous_path_of_unit`,
  `exists_zero_loss_continuous_path`, `exists_zero_loss_continuous_path_of_freqUniform`,
  `unitWeightPath_solF46_counterexample`, `RawWeight.freqNormSq`, `RawWeight.normSq`,
  `freqNormSq_mul_augmentedIdentity`, `freqNormSq_mul_unit_ge`,
  `normSq_augmentedIdentity_mul_le`, `normSq_augmentedIdentity_mul_le_unbalanced_counterexample`.
* Section 6, Theorem 6 (`lemma:infinitem`, `neurips2025.tex:570-573`, `proofs2.tex:550-570`):
  `tendsto_spCrossGramEntry_div_ord`, `limitGramMatrix`, `decoupledLimitFlow`,
  `decoupledLimitFlow_apply`, `gaussianInitMeasure`, `gaussianRawWeight`,
  `ae_tendsto_spCrossGramEntry_gaussianInit`, `ae_tendsto_mpPotentialFlow_gaussianInit`,
  `exists_gaussian_seq_tendsto_spCrossGramEntry`.

## Formalization Notes

* Section 6, Theorem 5 (`thm:loworderfirst`, `proofs2.tex:520` in `arXiv:2410.01779v1`): the
  multiplicative path $\tilde{\mathbf{z}}(t) = \tilde{\mathbf{y}}(t) * \mathbf{z}'$
  (`unitWeightPath`) assumes $r(\mathbf{z}') = 0$ for all $r \neq r_{kkk}$, i.e.,
  `SatisfiesSufficientGlobalCond z'` (`exists_zero_loss_continuous_path`). For global minimizers
  violating this condition, such as
  `solF46Real` on $\mathbb{Z}_5$, a non-uniform unit weight $\mathbf{y}$ can make
  $\mathbf{y} * \mathbf{z}'$ globally optimal while $\tilde{\mathbf{y}}(1/4) * \mathbf{z}'$ has
  strictly positive spectral and spatial loss (`unitWeightPath_solF46_counterexample`). Under
  bank symmetry $y_{a,k_1} = y_{b,k_2}$ ($k_1, k_2 \neq 0$), `unitWeightPath` preserves zero loss
  for any zero-DC global minimizer (`exists_zero_loss_continuous_path_of_freqUniform`).
* Section 6, Theorem 5 (`thm:loworderfirst`, `neurips2025.tex:567`, `proofs2.tex:529-548` in
  `arXiv:2410.01779v1`): the norm inequality $\|\mathbf{e} * \mathbf{z}'\|_2^2 \le
  \|\mathbf{y} * \mathbf{z}'\|_2^2$ relies on the unstated hypothesis that $\mathbf{z}'$ has
  balanced bank norms $\sum_j |z'_{akj}|^2 = \sum_j |z'_{bkj}|^2 = \sum_j |z'_{ckj}|^2$
  (`normSq_augmentedIdentity_mul_le`). On $\mathbb{Z}_3$, rescaling `solF6Real` by $(2, 1/2, 1)$
  across banks gives an unbalanced Hermitian zero-DC global minimizer $\mathbf{z}'$ and an
  order-2 unit weight $\mathbf{y}$ with $\|\mathbf{y} * \mathbf{z}'\|_2^2 = \frac{3651}{100} c <
  63 c = \|\mathbf{e} * \mathbf{z}'\|_2^2$
  (`normSq_augmentedIdentity_mul_le_unbalanced_counterexample`).
-/

public section

namespace Papers.arxiv_2410_01779

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal


/-! ### Global-Minimizer Characterization, Zero-Loss Continuous Path, and $L_2$ Preference -/

private theorem spectralLossReal_eq_sum_re_add_one {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] (z : WeightSpace K) :
    spectralLossReal z = (Fintype.card K : ℝ)⁻¹ *
      ∑ k ∈ Finset.univ.erase (0 : K), ((spectralLossAt z k).re + 1) := by
  change (((Fintype.card K : ℂ)⁻¹) * (∑ k ∈ Finset.univ.erase (0 : K), spectralLossAt z k) +
      ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)).re = _
  have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
  have hdiv_re : (((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ)).re =
      ((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) := by
    rw [show ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ) =
      ((((Fintype.card K : ℝ) - 1) / (Fintype.card K : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [Complex.add_re, Complex.mul_re, show ((Fintype.card K : ℂ)⁻¹).im = 0 by simp,
    show ((Fintype.card K : ℂ)⁻¹).re = (Fintype.card K : ℝ)⁻¹ by simp, zero_mul, sub_zero,
    Complex.re_sum, hdiv_re, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub hpos]
  ring

private theorem spectralLossAt_re_add_one_eq_sum_sq {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] (z : WeightSpace K) (k : K) :
    (spectralLossAt z k).re + 1 =
      ((spCross k k k z).re - 1) ^ 2 + (spCross k k k z).im ^ 2 +
        (∑ k₂ ∈ Finset.univ.erase k, ‖spCross k k₂ k z‖ ^ 2) +
        (∑ k₁ ∈ Finset.univ.erase k, ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2) +
        (1 / 4 : ℝ) * ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖ ^ 2 +
        (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
          (‖∑ k' : K, spSelf .a k' (m - k') k z‖ ^ 2 +
            ‖∑ k' : K, spSelf .b k' (m - k') k z‖ ^ 2) := by
  rw [spectralLossAt_re,
    ← Finset.add_sum_erase Finset.univ (fun k₁ => ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2)
      (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ (fun k₂ => ‖spCross k k₂ k z‖ ^ 2) (Finset.mem_univ k),
    ← Complex.normSq_eq_norm_sq (spCross k k k z), Complex.normSq_apply]
  ring

/-- Exact global-minimizer characterization of `spectralLossReal`: $\mathrm{Re} \ell(\mathbf{z}) =
0$ iff at every nonzero frequency $k \neq 0$, $r_{kkk}(\mathbf{z}) = 1$, all off-diagonal
$r_{k_1 k_2 k}(\mathbf{z})$ vanish, and the self-potential sums vanish. -/
theorem spectralLossReal_eq_zero_iff {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z : WeightSpace K) :
    spectralLossReal z = 0 ↔
      ∀ k : K, k ≠ 0 →
        spCross k k k z = 1 ∧
        (∀ k₁ k₂ : K, (k₁ ≠ k ∨ k₂ ≠ k) → spCross k₁ k₂ k z = 0) ∧
        (∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z) = 0) ∧
        (∀ m : K, m ≠ 0 →
          ∑ k' : K, spSelf .a k' (m - k') k z = 0 ∧
          ∑ k' : K, spSelf .b k' (m - k') k z = 0) := by
  have hd_ne : (Fintype.card K : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [spectralLossReal_eq_sum_re_add_one, mul_eq_zero, or_iff_right hd_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => spectralLossAt_re_add_one_nonneg z k)]
  constructor
  · intro hall k hk
    have hk0 := hall k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    rw [spectralLossAt_re_add_one_eq_sum_sq] at hk0
    have hc1 : 0 ≤ ∑ k₂ ∈ Finset.univ.erase k, ‖spCross k k₂ k z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hc2 : 0 ≤ ∑ k₁ ∈ Finset.univ.erase k, ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs0 : 0 ≤ (1 / 4 : ℝ) * ∑ m ∈ Finset.univ.erase (0 : K),
        (‖∑ k' : K, spSelf .a k' (m - k') k z‖ ^ 2 +
          ‖∑ k' : K, spSelf .b k' (m - k') k z‖ ^ 2) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
    have hre : ((spCross k k k z).re - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((spCross k k k z).re - 1), sq_nonneg (spCross k k k z).im,
        sq_nonneg ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖]
    have him : (spCross k k k z).im ^ 2 = 0 := by
      nlinarith [sq_nonneg ((spCross k k k z).re - 1), sq_nonneg (spCross k k k z).im,
        sq_nonneg ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖]
    have hc1z : ∑ k₂ ∈ Finset.univ.erase k, ‖spCross k k₂ k z‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ((spCross k k k z).re - 1), sq_nonneg (spCross k k k z).im,
        sq_nonneg ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖]
    have hc2z : ∑ k₁ ∈ Finset.univ.erase k, ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ((spCross k k k z).re - 1), sq_nonneg (spCross k k k z).im,
        sq_nonneg ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖]
    have hnz : ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ((spCross k k k z).re - 1), sq_nonneg (spCross k k k z).im,
        sq_nonneg ‖∑ k' : K, (spSelf .a k' (-k') k z + spSelf .b k' (-k') k z)‖]
    have hsz : ∑ m ∈ Finset.univ.erase (0 : K),
        (‖∑ k' : K, spSelf .a k' (m - k') k z‖ ^ 2 +
          ‖∑ k' : K, spSelf .b k' (m - k') k z‖ ^ 2) = 0 := by linarith
    refine ⟨Complex.ext (by simp [sub_eq_zero.mp (sq_eq_zero_iff.mp hre)])
        (by simp [sq_eq_zero_iff.mp him]), fun k₁ k₂ hne => ?_,
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnz), fun m hm => ?_⟩
    · by_cases hk₁ : k₁ = k
      · subst hk₁; exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun _ _ => sq_nonneg _).mp hc1z k₂
          (Finset.mem_erase.mpr ⟨hne.resolve_left (by simp), Finset.mem_univ _⟩)))
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          sq_nonneg _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg
            fun _ _ => sq_nonneg _).mp hc2z k₁ (Finset.mem_erase.mpr ⟨hk₁, Finset.mem_univ _⟩))
          k₂ (Finset.mem_univ _)))
    · have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp hsz m
        (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
      have ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hm0
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp ha), norm_eq_zero.mp (sq_eq_zero_iff.mp hb)⟩
  · intro hcond k hk
    rcases hcond k (Finset.mem_erase.mp hk).1 with ⟨hdiag, hoff, hn, hstar⟩
    have hc1 : ∑ k₂ ∈ Finset.univ.erase k, ‖spCross k k₂ k z‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k₂ hk₂ => by simp [hoff k k₂ (Or.inr (Finset.mem_erase.mp hk₂).1)]
    have hc2 : ∑ k₁ ∈ Finset.univ.erase k, ∑ k₂ : K, ‖spCross k₁ k₂ k z‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k₁ hk₁ => Finset.sum_eq_zero fun k₂ _ => by
        simp [hoff k₁ k₂ (Or.inl (Finset.mem_erase.mp hk₁).1)]
    have hs : ∑ m ∈ Finset.univ.erase (0 : K), (‖∑ k' : K, spSelf .a k' (m - k') k z‖ ^ 2 +
        ‖∑ k' : K, spSelf .b k' (m - k') k z‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rcases hstar m (Finset.mem_erase.mp hm).1 with ⟨ha, hb⟩; simp [ha, hb]
    rw [spectralLossAt_re_add_one_eq_sum_sq, hc1, hc2, hs, hn, hdiag]; simp

/-- Every global minimizer of `spectralLossReal` is a unit weight in $\mathcal{Z}$. -/
theorem isUnitWeight_of_spectralLossReal_eq_zero {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {z : WeightSpace K} (hz : spectralLossReal z = 0) : IsUnitWeight z := by
  rw [isUnitWeight_iff]; exact fun k hk => ((spectralLossReal_eq_zero_iff z).mp hz k hk).1

/-- If both $\mathbf{y} * \mathbf{z}'$ and $\mathbf{z}'$ achieve zero real spectral loss, then
$\mathbf{y}$ is a unit weight. -/
theorem isUnitWeight_factor_of_mul_global_opt {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {y z' : WeightSpace K}
    (hyz : spectralLossReal (y * z') = 0) (hz' : spectralLossReal z' = 0) : IsUnitWeight y := by
  have huyz := isUnitWeight_of_spectralLossReal_eq_zero hyz
  have huz' := isUnitWeight_of_spectralLossReal_eq_zero hz'
  rw [isUnitWeight_iff] at huyz huz' ⊢; intro k hk
  have hmul := huyz k hk; rw [map_mul, huz' k hk, mul_one] at hmul; exact hmul

/-- The augmented identity $\mathbf{e} \in \mathcal{Z}_{q_y + 1}$ with
$e_{p, k, j} = \mathbb{I}(j = 0)$. -/
def augmentedIdentity (K : Type*) (q_y : ℕ) : RawWeight K (q_y + 1) :=
  fun _ _ j => if j = 0 then 1 else 0
@[simp] theorem augmentedIdentity_apply {K : Type*} {q_y : ℕ} (p : ParamIndex) (k : K)
    (j : Fin (q_y + 1)) : augmentedIdentity K q_y p k j = if j = 0 then 1 else 0 := by rfl

/-- Every cross sum potential evaluates to $1$ on the augmented identity. -/
theorem spCross_ofRaw_augmentedIdentity {K : Type*} (q_y : ℕ) (k₁ k₂ k : K) :
    spCross k₁ k₂ k (WeightSpace.ofRaw (augmentedIdentity K q_y)) = 1 := by
  rw [spCross_ofRaw, Finset.sum_eq_single (0 : Fin (q_y + 1))]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ 0))

/-- The augmented identity $\mathbf{e} \in \mathcal{Z}_{q_y + 1}$ is a unit weight. -/
theorem isUnitWeight_augmentedIdentity (K : Type*) [Zero K] (q_y : ℕ) :
    IsUnitWeight (WeightSpace.ofRaw (augmentedIdentity K q_y)) := by
  rw [isUnitWeight_iff]; exact fun k _ => spCross_ofRaw_augmentedIdentity q_y k k k

/-- Continuous path in $\mathbb{C}^3$ connecting $(1, 1, \alpha \beta \gamma)$ to
$(\alpha, \beta, \gamma)$ with constant coordinate product $\alpha \beta \gamma$. -/
noncomputable def tripleProductPath (α β γ : ℂ) (s : ℝ) : ℂ × ℂ × ℂ :=
  if α ≠ 0 ∧ β ≠ 0 then
    (Complex.exp ((s : ℂ) * Complex.log α), Complex.exp ((s : ℂ) * Complex.log β),
     α * β * γ * Complex.exp (-((s : ℂ) * (Complex.log α + Complex.log β))))
  else if α = 0 then
    (1 - ((min (2 * s) 1 : ℝ) : ℂ), 1 + ((min (2 * s) 1 : ℝ) : ℂ) * (β - 1),
     ((max (2 * s - 1) 0 : ℝ) : ℂ) * γ)
  else
    (1 + ((min (2 * s) 1 : ℝ) : ℂ) * (α - 1), 1 - ((min (2 * s) 1 : ℝ) : ℂ),
     ((max (2 * s - 1) 0 : ℝ) : ℂ) * γ)

@[simp] theorem tripleProductPath_zero (α β γ : ℂ) :
    tripleProductPath α β γ 0 = (1, 1, α * β * γ) := by
  unfold tripleProductPath; split_ifs with h hα
  · simp
  · simp [hα]
  · simp [show β = 0 by tauto]

@[simp] theorem tripleProductPath_one (α β γ : ℂ) :
    tripleProductPath α β γ 1 = (α, β, γ) := by
  unfold tripleProductPath; have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  split_ifs with h hα
  · rcases h with ⟨hα, hβ⟩
    simp only [Complex.ofReal_one, one_mul, Complex.exp_log hα, Complex.exp_log hβ,
      Complex.exp_neg, Complex.exp_add]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp; field_simp [hα, hβ]))
  · simp [hα, h21]
  · simp [show β = 0 by tauto, h21]

theorem tripleProductPath_mul (α β γ : ℂ) (s : ℝ) :
    (tripleProductPath α β γ s).1 * (tripleProductPath α β γ s).2.1 *
      (tripleProductPath α β γ s).2.2 = α * β * γ := by
  unfold tripleProductPath; split_ifs with h hα
  · calc
      Complex.exp ((s : ℂ) * Complex.log α) * Complex.exp ((s : ℂ) * Complex.log β) *
          (α * β * γ * Complex.exp (-((s : ℂ) * (Complex.log α + Complex.log β)))) =
        α * β * γ * (Complex.exp ((s : ℂ) * Complex.log α) *
          Complex.exp ((s : ℂ) * Complex.log β) *
          Complex.exp (-((s : ℂ) * (Complex.log α + Complex.log β)))) := by ring
      _ = α * β * γ * Complex.exp ((s : ℂ) * Complex.log α + (s : ℂ) * Complex.log β +
          -((s : ℂ) * (Complex.log α + Complex.log β))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
      _ = α * β * γ := by
        rw [show (s : ℂ) * Complex.log α + (s : ℂ) * Complex.log β +
          -((s : ℂ) * (Complex.log α + Complex.log β)) = 0 by ring, Complex.exp_zero, mul_one]
  · rw [hα, zero_mul]
    rcases le_total (2 * s) 1 with hs | hs
    · simp [max_eq_right (by linarith : 2 * s - 1 ≤ 0)]
    · simp [min_eq_right hs]
  · rw [show β = 0 by tauto, mul_zero, zero_mul]
    rcases le_total (2 * s) 1 with hs | hs
    · simp [max_eq_right (by linarith : 2 * s - 1 ≤ 0)]
    · simp [min_eq_right hs]

theorem continuous_tripleProductPath (α β γ : ℂ) : Continuous (tripleProductPath α β γ) := by
  by_cases h : α ≠ 0 ∧ β ≠ 0
  · rw [show tripleProductPath α β γ = fun s : ℝ =>
      (Complex.exp ((s : ℂ) * Complex.log α), Complex.exp ((s : ℂ) * Complex.log β),
       α * β * γ * Complex.exp (-((s : ℂ) * (Complex.log α + Complex.log β)))) from
      funext fun s => by unfold tripleProductPath; simp [h]]; fun_prop
  · by_cases hα : α = 0
    · rw [show tripleProductPath α β γ = fun s : ℝ =>
        (1 - ((min (2 * s) 1 : ℝ) : ℂ), 1 + ((min (2 * s) 1 : ℝ) : ℂ) * (β - 1),
         ((max (2 * s - 1) 0 : ℝ) : ℂ) * γ) from
        funext fun s => by unfold tripleProductPath; simp [hα]]; fun_prop
    · have hβ : β = 0 := by tauto
      rw [show tripleProductPath α β γ = fun s : ℝ =>
        (1 + ((min (2 * s) 1 : ℝ) : ℂ) * (α - 1), 1 - ((min (2 * s) 1 : ℝ) : ℂ),
         ((max (2 * s - 1) 0 : ℝ) : ℂ) * γ) from
        funext fun s => by unfold tripleProductPath; simp [hα, hβ]]; fun_prop

/-- Continuous path $\tilde{\mathbf{y}}(t) \in \mathcal{Z}_{q_y + 1}$ connecting $\mathbf{e}$ at
$t = 0$ to $\mathbf{y}$ at $t = 1$ while preserving $r_{kkk}(\tilde{\mathbf{y}}(t)) = 1$. -/
noncomputable def unitWeightPath {K : Type*} {q_y : ℕ} (y : RawWeight K (q_y + 1))
    (t : ℝ) : RawWeight K (q_y + 1) :=
  let u₁ : ℂ := (min (2 * t) 1 : ℝ)
  fun p k j =>
    if j = 0 then
      let tr := tripleProductPath (y .a k 0) (y .b k 0) (y .c k 0) (max (2 * t - 1) 0)
      match p with
      | .a => tr.1
      | .b => tr.2.1
      | .c => tr.2.2 + (1 - u₁ ^ 3) * (1 - y .a k 0 * y .b k 0 * y .c k 0)
    else u₁ * y p k j
theorem unitWeightPath_apply {K : Type*} {q_y : ℕ} (y : RawWeight K (q_y + 1))
    (t : ℝ) (p : ParamIndex) (k : K) (j : Fin (q_y + 1)) :
    unitWeightPath y t p k j =
      if j = 0 then
        let u₁ : ℂ := (min (2 * t) 1 : ℝ)
        let tr := tripleProductPath (y .a k 0) (y .b k 0) (y .c k 0) (max (2 * t - 1) 0)
        match p with
        | .a => tr.1
        | .b => tr.2.1
        | .c => tr.2.2 + (1 - u₁ ^ 3) * (1 - y .a k 0 * y .b k 0 * y .c k 0)
      else ((min (2 * t) 1 : ℝ) : ℂ) * y p k j := by rfl

@[simp] theorem unitWeightPath_zero {K : Type*} {q_y : ℕ} (y : RawWeight K (q_y + 1)) :
    unitWeightPath y 0 = augmentedIdentity K q_y := by
  ext p k j; rw [unitWeightPath_apply, augmentedIdentity_apply]
  by_cases hj : j = 0 <;> [cases p <;> simp [hj]; simp [hj]]

@[simp] theorem unitWeightPath_one {K : Type*} {q_y : ℕ} (y : RawWeight K (q_y + 1)) :
    unitWeightPath y 1 = y := by
  ext p k j; rw [unitWeightPath_apply]; have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  by_cases hj : j = 0
  · subst hj; cases p <;> simp [h21]
  · simp [hj]

theorem continuous_unitWeightPath {K : Type*} {q_y : ℕ} (y : RawWeight K (q_y + 1)) :
    Continuous (unitWeightPath y) := by
  rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro k
  rw [continuous_pi_iff]; intro j; simp_rw [unitWeightPath_apply]
  by_cases hj : j = 0
  · simp only [hj, ite_true]
    have htr : Continuous fun t : ℝ =>
        tripleProductPath (y .a k 0) (y .b k 0) (y .c k 0) (max (2 * t - 1) 0) :=
      (continuous_tripleProductPath _ _ _).comp (by fun_prop)
    cases p
    · exact htr.fst
    · exact htr.snd.fst
    · exact (htr.snd.snd).add (by fun_prop)
  · simp only [hj, ite_false]; fun_prop

/-- Along `unitWeightPath y t`, any frequency $k$ with $r_{kkk}(\mathbf{y}) = 1$ maintains
$r_{kkk}(\tilde{\mathbf{y}}(t)) = 1$ for all $t \in \mathbb{R}$. -/
theorem spCross_unitWeightPath_eq_one {K : Type*} {q_y : ℕ} (y : RawWeight K (q_y + 1))
    {k : K} (hk : spCross k k k (WeightSpace.ofRaw y) = 1) (t : ℝ) :
    spCross k k k (WeightSpace.ofRaw (unitWeightPath y t)) = 1 := by
  rw [spCross_ofRaw] at hk ⊢
  let P₀ : ℂ := y .a k 0 * y .b k 0 * y .c k 0
  let S : ℂ := ∑ j ∈ Finset.univ.erase (0 : Fin (q_y + 1)), y .a k j * y .b k j * y .c k j
  have hPS : P₀ + S = 1 := (Finset.add_sum_erase Finset.univ
    (fun j => y .a k j * y .b k j * y .c k j) (Finset.mem_univ 0)).trans hk
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q_y + 1)))]
  let u₁ : ℂ := (min (2 * t) 1 : ℝ); let u₂ : ℝ := max (2 * t - 1) 0
  have htail : ∑ j ∈ Finset.univ.erase (0 : Fin (q_y + 1)),
      unitWeightPath y t .a k j * unitWeightPath y t .b k j * unitWeightPath y t .c k j =
      u₁ ^ 3 * S := by
    dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    simp only [unitWeightPath_apply, (Finset.mem_erase.mp hj).1, ite_false, u₁]; ring
  rw [htail]; simp only [unitWeightPath_apply, ite_true]
  change (tripleProductPath (y .a k 0) (y .b k 0) (y .c k 0) u₂).1 *
      (tripleProductPath (y .a k 0) (y .b k 0) (y .c k 0) u₂).2.1 *
      ((tripleProductPath (y .a k 0) (y .b k 0) (y .c k 0) u₂).2.2 +
        (1 - u₁ ^ 3) * (1 - P₀)) + u₁ ^ 3 * S = 1
  rw [show 1 - P₀ = S by linear_combination hPS.symm]
  rcases le_total (2 * t) 1 with ht | ht
  · rw [show u₂ = 0 from max_eq_right (by linarith), tripleProductPath_zero]
    dsimp [P₀]; linear_combination hPS
  · rw [show u₁ = 1 by dsimp [u₁]; rw [min_eq_right ht, Complex.ofReal_one]]
    linear_combination tripleProductPath_mul (y .a k 0) (y .b k 0) (y .c k 0) u₂ + hPS

/-- If $\mathbf{y} \in \mathcal{Z}_{q_y + 1}$ is a unit weight, then $\tilde{\mathbf{y}}(t)$ is a
unit weight for every $t \in \mathbb{R}$. -/
theorem isUnitWeight_unitWeightPath {K : Type*} [Zero K] {q_y : ℕ}
    {y : RawWeight K (q_y + 1)} (hy : IsUnitWeight (WeightSpace.ofRaw y)) (t : ℝ) :
    IsUnitWeight (WeightSpace.ofRaw (unitWeightPath y t)) := by
  rw [isUnitWeight_iff] at hy ⊢; exact fun k hk => spCross_unitWeightPath_eq_one y (hy k hk) t

private theorem continuous_mul_unitWeightPath {K : Type*} {q_y q' : ℕ}
    (y : RawWeight K (q_y + 1)) (z' : RawWeight K q') :
    Continuous (fun t : ℝ => RawWeight.mul (unitWeightPath y t) z') :=
  continuous_pi fun p => continuous_pi fun k => continuous_pi fun j =>
    ((continuous_apply (finProdFinEquiv.symm j).1).comp
      ((continuous_apply k).comp ((continuous_apply p).comp
        (continuous_unitWeightPath y)))).mul continuous_const

/-- Continuous zero-loss path in $\mathcal{Z}_{(q_y + 1) q'}$ connecting
$\mathbf{e} * \mathbf{z}'$ to $\mathbf{y} * \mathbf{z}'$ given a unit weight $\mathbf{y}$. -/
theorem exists_zero_loss_continuous_path_of_unit {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {q_y q' : ℕ} (y : RawWeight K (q_y + 1)) (z' : RawWeight K q')
    (hy : IsUnitWeight (WeightSpace.ofRaw y))
    (hz' : SatisfiesSufficientGlobalCond (WeightSpace.ofRaw z')) :
    ∃ γ : ℝ → RawWeight K ((q_y + 1) * q'),
      Continuous γ ∧ γ 0 = RawWeight.mul (augmentedIdentity K q_y) z' ∧
      γ 1 = RawWeight.mul y z' ∧
      ∀ t : ℝ, SatisfiesSufficientGlobalCond (WeightSpace.ofRaw (γ t)) ∧
        spectralLoss (WeightSpace.ofRaw (γ t)) = 0 ∧
        spectralLossReal (WeightSpace.ofRaw (γ t)) = 0 :=
  ⟨fun t => RawWeight.mul (unitWeightPath y t) z', continuous_mul_unitWeightPath y z', by simp,
    by simp, fun t => by
    rw [WeightSpace.ofRaw_mul, mul_comm]
    rcases satisfiesSufficientGlobalCond_mul_unit hz' (isUnitWeight_unitWeightPath hy t) with
      ⟨hs, hl⟩
    exact ⟨hs, hl, spectralLossReal_eq_zero_of_sufficient hs⟩⟩

/-- Zero-loss continuous path between a composite global minimizer $\mathbf{z} = \mathbf{y} *
\mathbf{z}'$ and the augmented lower-order solution $\mathbf{e} * \mathbf{z}'$, deducing
`IsUnitWeight (WeightSpace.ofRaw y)` directly from global optimality. -/
theorem exists_zero_loss_continuous_path {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {q_y q' : ℕ} (y : RawWeight K (q_y + 1)) (z' : RawWeight K q')
    (hz : spectralLossReal (WeightSpace.ofRaw (RawWeight.mul y z')) = 0)
    (hz' : SatisfiesSufficientGlobalCond (WeightSpace.ofRaw z')) :
    ∃ γ : ℝ → RawWeight K ((q_y + 1) * q'),
      Continuous γ ∧ γ 0 = RawWeight.mul (augmentedIdentity K q_y) z' ∧
      γ 1 = RawWeight.mul y z' ∧
      ∀ t : ℝ, SatisfiesSufficientGlobalCond (WeightSpace.ofRaw (γ t)) ∧
        spectralLoss (WeightSpace.ofRaw (γ t)) = 0 ∧
        spectralLossReal (WeightSpace.ofRaw (γ t)) = 0 :=
  exists_zero_loss_continuous_path_of_unit y z' (isUnitWeight_factor_of_mul_global_opt
    (WeightSpace.ofRaw_mul y z' ▸ hz) (spectralLossReal_eq_zero_of_sufficient hz')) hz'

/-- Zero-loss continuous path along `unitWeightPath y t * z'` for any zero-DC global minimizer
$\mathbf{z}'$ (`spectralLossReal (WeightSpace.ofRaw z') = 0`, not necessarily satisfying
`SatisfiesSufficientGlobalCond`) whenever $\mathbf{y}$ is nonzero-frequency uniform across banks
$a$ and $b$ (`y .a k₁ = y .b k₂` for all nonzero $k_1, k_2$), causing `spSelf p k' (m - k') k` to
factor uniformly out of $\tilde{\mathbf{y}}(t) * \mathbf{z}'$. -/
theorem exists_zero_loss_continuous_path_of_freqUniform {K : Type*} [AddCommGroup K] [Fintype K]
    [DecidableEq K] {q_y q' : ℕ} (y : RawWeight K (q_y + 1)) (z' : RawWeight K q')
    (hz'_dc : z'.IsZeroDC) (hy_unif : ∀ k₁ k₂ : K, k₁ ≠ 0 → k₂ ≠ 0 → y .a k₁ = y .b k₂)
    (hz : spectralLossReal (WeightSpace.ofRaw (RawWeight.mul y z')) = 0)
    (hz' : spectralLossReal (WeightSpace.ofRaw z') = 0) :
    ∃ γ : ℝ → RawWeight K ((q_y + 1) * q'),
      Continuous γ ∧ γ 0 = RawWeight.mul (augmentedIdentity K q_y) z' ∧
      γ 1 = RawWeight.mul y z' ∧
      ∀ t : ℝ, spectralLoss (WeightSpace.ofRaw (γ t)) = 0 ∧
        spectralLossReal (WeightSpace.ofRaw (γ t)) = 0 := by
  have hy := isUnitWeight_factor_of_mul_global_opt (WeightSpace.ofRaw_mul y z' ▸ hz) hz'
  refine ⟨fun t => RawWeight.mul (unitWeightPath y t) z', continuous_mul_unitWeightPath y z',
    by simp, by simp, fun t => ?_⟩
  have hz'cond := (spectralLossReal_eq_zero_iff (WeightSpace.ofRaw z')).mp hz'
  have hyt_unif (p₁ p₂ : ParamIndex) (hp₁ : p₁ ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex))
      (hp₂ : p₂ ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex))
      (k₁ k₂ : K) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (j : Fin (q_y + 1)) :
      unitWeightPath y t p₁ k₁ j = unitWeightPath y t p₂ k₂ j := by
    have ha1 := hy_unif k₁ k₁ hk₁ hk₁; have ha2 := hy_unif k₂ k₂ hk₂ hk₂
    have h12 : y .a k₁ = y .a k₂ := (hy_unif k₁ k₂ hk₁ hk₂).trans ha2.symm
    have htr_eq (α γ₁ γ₂ : ℂ) (s : ℝ) :
        (tripleProductPath α α γ₁ s).1 = (tripleProductPath α α γ₂ s).1 ∧
        (tripleProductPath α α γ₁ s).1 = (tripleProductPath α α γ₁ s).2.1 ∧
        (tripleProductPath α α γ₁ s).1 = (tripleProductPath α α γ₂ s).2.1 := by
      unfold tripleProductPath; split_ifs with h hα
      · exact ⟨rfl, rfl, rfl⟩
      · simp [hα, sub_eq_add_neg]
      · exact False.elim (h ⟨hα, hα⟩)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hp₂
    by_cases hj : j = 0
    · subst hj; simp only [unitWeightPath_apply, ↓reduceIte, h12, ← ha1, ← ha2]
      have htr := htr_eq (y .a k₂ 0) (y .c k₁ 0) (y .c k₂ 0) (max (2 * t - 1) 0)
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
        [exact htr.1; exact htr.2.2; exact htr.2.1.symm.trans htr.1;
         exact htr.2.1.symm.trans htr.2.2]
    · simp only [unitWeightPath_apply, hj, ↓reduceIte]; congr 1
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
        [exact congrFun h12 j; exact congrFun (hy_unif k₁ k₂ hk₁ hk₂) j;
         exact congrFun (hy_unif k₂ k₁ hk₂ hk₁).symm j;
         exact congrFun (ha1.symm.trans (h12.trans ha2)) j]
  have hspSelf_yt (k : K) (hk : k ≠ 0) {p : ParamIndex}
      (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) {k₁ k₂ : K}
      (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
      spSelf p k₁ k₂ k (WeightSpace.ofRaw (unitWeightPath y t)) =
        spSelf .a k k k (WeightSpace.ofRaw (unitWeightPath y t)) := by
    rw [spSelf_ofRaw, spSelf_ofRaw]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hyt_unif p .a hp (by simp) k₁ k hk₁ hk j, hyt_unif p .a hp (by simp) k₂ k hk₂ hk j]
  have hz'_zero (p : ParamIndex) (k₁ k₂ k : K) (h0 : k₁ = 0 ∨ k₂ = 0) :
      spSelf p k₁ k₂ k (WeightSpace.ofRaw z') = 0 := by
    rw [spSelf_ofRaw]; refine Finset.sum_eq_zero fun j _ => ?_
    rcases h0 with rfl | rfl <;> simp [hz'_dc p j]
  have hAt : ∀ k ∈ Finset.univ.erase (0 : K),
      spectralLossAt (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y t) z')) k = -1 := by
    intro k hk_er; have hk := (Finset.mem_erase.mp hk_er).1
    rcases hz'cond k hk with ⟨hdiag', hoff', hrn', hstar'⟩
    have hyu := (isUnitWeight_iff _).mp (isUnitWeight_unitWeightPath hy t) k hk
    let c : ℂ := spSelf .a k k k (WeightSpace.ofRaw (unitWeightPath y t))
    have hdiag :
        spCross k k k (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y t) z')) = 1 := by
      rw [WeightSpace.ofRaw_mul, map_mul, hyu, hdiag', mul_one]
    have hcross : (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k
        (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y t) z'))‖ : ℂ) ^ 2) = 1 := by
      rw [Finset.sum_eq_single k (fun k₁ _ hk₁ => Finset.sum_eq_zero fun k₂ _ => by
          rw [WeightSpace.ofRaw_mul, map_mul, hoff' k₁ k₂ (Or.inl hk₁), mul_zero, norm_zero,
            Complex.ofReal_zero, zero_pow (by decide)])
          (fun h => False.elim (h (Finset.mem_univ k))),
        Finset.sum_eq_single k (fun k₂ _ hk₂ => by
          rw [WeightSpace.ofRaw_mul, map_mul, hoff' k k₂ (Or.inr hk₂), mul_zero, norm_zero,
            Complex.ofReal_zero, zero_pow (by decide)])
          (fun h => False.elim (h (Finset.mem_univ k))),
        hdiag, norm_one, Complex.ofReal_one, one_pow]
    have hrn : ∑ k' : K, (spSelf .a k' (-k') k (WeightSpace.ofRaw (RawWeight.mul
        (unitWeightPath y t) z')) + spSelf .b k' (-k') k (WeightSpace.ofRaw (RawWeight.mul
        (unitWeightPath y t) z'))) = 0 := by
      have hterm k' : spSelf .a k' (-k') k
            (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y t) z')) +
          spSelf .b k' (-k') k
            (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y t) z')) =
          c * (spSelf .a k' (-k') k (WeightSpace.ofRaw z') +
            spSelf .b k' (-k') k (WeightSpace.ofRaw z')) := by
        by_cases hk' : k' = 0
        · subst hk'; rw [WeightSpace.ofRaw_mul, map_mul, map_mul,
            hz'_zero .a 0 (-0) k (Or.inl rfl), hz'_zero .b 0 (-0) k (Or.inl rfl)]; ring
        · have hnk' := neg_ne_zero.mpr hk'
          rw [WeightSpace.ofRaw_mul, map_mul, map_mul, hspSelf_yt k hk (by simp) hk' hnk',
            hspSelf_yt k hk (by simp) hk' hnk']; ring
      simp_rw [hterm, ← Finset.mul_sum, hrn', mul_zero]
    have hstar : ∑ m ∈ Finset.univ.erase (0 : K),
        ((‖∑ k' : K, spSelf .a k' (m - k') k (WeightSpace.ofRaw (RawWeight.mul
            (unitWeightPath y t) z'))‖ : ℂ) ^ 2 +
          (‖∑ k' : K, spSelf .b k' (m - k') k (WeightSpace.ofRaw (RawWeight.mul
            (unitWeightPath y t) z'))‖ : ℂ) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rcases hstar' m (Finset.mem_erase.mp hm).1 with ⟨ha', hb'⟩
      have hsum_p p (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) :
          ∑ k' : K, spSelf p k' (m - k') k (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y t)
            z')) = c * ∑ k' : K, spSelf p k' (m - k') k (WeightSpace.ofRaw z') := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => ?_
        by_cases hk' : k' = 0 ∨ m - k' = 0
        · rw [WeightSpace.ofRaw_mul, map_mul, hz'_zero p k' (m - k') k hk', mul_zero, mul_zero]
        · push Not at hk'; rw [WeightSpace.ofRaw_mul, map_mul, hspSelf_yt k hk hp hk'.1 hk'.2]
      rw [hsum_p .a (by simp), hsum_p .b (by simp), ha', hb', mul_zero, norm_zero,
        Complex.ofReal_zero, zero_pow (by decide), add_zero]
    rw [WeightSpace.ofRaw_mul] at hdiag hcross hrn hstar
    rw [spectralLossAt_def, WeightSpace.ofRaw_mul, hdiag, hcross, hrn, hstar]
    simp only [norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero]; ring
  have hloss : spectralLoss (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y t) z')) = 0 := by
    have hd : (Fintype.card K : ℂ) ≠ 0 :=
      (Nat.cast_ne_zero (R := ℂ)).mpr (@Fintype.card_ne_zero K _ _)
    rw [spectralLoss_def, Finset.sum_congr rfl hAt, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]; field_simp [hd]; ring
  exact ⟨hloss, by rw [spectralLossReal_def, hloss, Complex.zero_re]⟩

/-- Counterexample showing `unitWeightPath` (`proofs2.tex:510-526`) fails for non-sufficient global
minimizers (`solF46Real` on $\mathbb{Z}_5$) when $\mathbf{y}$ varies across frequencies: both
$\mathbf{z}'$ and $\mathbf{y} * \mathbf{z}'$ are Hermitian zero-DC global minimizers
(`spatialLoss = 0`), while `unitWeightPath y (1/4) * z'` gives
$\sum_{k'} \sum_{p \in \{a, b\}} r_{p, k', -k', 2} = -\frac{6}{35}(1 + i) \neq 0$ and strictly
positive spectral and spatial loss. -/
theorem unitWeightPath_solF46_counterexample :
    let z' : RawWeight (ZMod 5) 10 := RawWeight.add
      (RawWeight.smul (realInvCubeRoot 6)
        (RawWeight.mul
          (RawWeight.add (RawWeight.add
              (pertSingleFreqRaw (1 : ZMod 5) (star omega3) (star omega3) (star omega3) 1)
              (pertSingleFreqRaw 1 omega3 omega3 omega3 1))
            (pertSingleFreqRaw 1 1 1 1 1))
          (RawWeight.add (pertSingleFreqRaw 1 1 (-1) (-1) (-(1 + Complex.I) / 2))
            (pertSingleFreqRaw 1 1 1 1 (-(1 + Complex.I) / 2)))))
      (RawWeight.smul (realInvCubeRoot 4)
        (RawWeight.mul
          (RawWeight.add (singleFreqRaw 2 Complex.I (-Complex.I) 1) (singleFreqRaw 2 1 1 1))
          (RawWeight.add (singleFreqRaw 2 1 1 1) (singleFreqRaw 2 1 (-Complex.I) Complex.I))))
    let y : RawWeight (ZMod 5) (1 + 1) := fun p k j =>
      if k = 1 ∨ k = -1 then
        if j = 0 then 1 else match p with | .a => 3 | .b => 3 | .c => 0
      else if k = 2 ∨ k = -2 then
        if j = 0 then match p with | .a => 2 | .b => 2 | .c => 8 / 35
        else match p with | .a => 1 | .b => 1 | .c => 3 / 35
      else 0
    z'.IsHermitian ∧ z'.IsZeroDC ∧ spectralLossReal (WeightSpace.ofRaw z') = 0 ∧
      spatialLoss (ZMod.stdAddCharEquiv 5) (WeightSpace.ofRaw z') = 0 ∧
      ¬SatisfiesSufficientGlobalCond (WeightSpace.ofRaw z') ∧
      y.IsHermitian ∧ y.IsZeroDC ∧ IsUnitWeight (WeightSpace.ofRaw y) ∧
      (RawWeight.mul y z').IsHermitian ∧ (RawWeight.mul y z').IsZeroDC ∧
      spectralLossReal (WeightSpace.ofRaw (RawWeight.mul y z')) = 0 ∧
      spatialLoss (ZMod.stdAddCharEquiv 5) (WeightSpace.ofRaw (RawWeight.mul y z')) = 0 ∧
      (RawWeight.mul (unitWeightPath y (1 / 4)) z').IsHermitian ∧
      (RawWeight.mul (unitWeightPath y (1 / 4)) z').IsZeroDC ∧
      0 < spectralLossReal (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y (1 / 4)) z')) ∧
      spatialLoss (ZMod.stdAddCharEquiv 5)
        (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y (1 / 4)) z')) ≠ 0 := by
  intro z' y
  have hk0 : (1 : ZMod 5) ∈ halfFreqs 5 := by rw [mem_halfFreqs_iff]; decide
  have herase : (halfFreqs 5).erase (1 : ZMod 5) = {2} := by
    ext x; rw [Finset.mem_erase, mem_halfFreqs_iff]; revert x; decide
  have hraw_eq : WeightSpace.ofRaw z' = solF46Real (1 : ZMod 5) 1 := by
    simp only [z', WeightSpace.ofRaw_add, ← WeightSpace.ofRaw_smul, WeightSpace.ofRaw_mul,
      solF46Real_def, solF46_def, solF6Perturbed_def, solF6PerturbedWith_def,
      solZSynPerturbed_def, solZNuOnePerturbed_def, herase, Finset.sum_singleton, solF4_def,
      solZNu_I_eq, genU4c_def, genOne_def, solZXi_def, genUXi_def, pertSingleFreqGen_def,
      singleFreqGen_def, star_one, mul_one]
  have hz'_h : z'.IsHermitian := (WeightSpace.isHermitian_ofRaw _).mp
    (hraw_eq ▸ solF46Real_isHermitian hk0 1)
  have hz'_dc : z'.IsZeroDC :=
    (WeightSpace.isZeroDC_ofRaw _).mp (hraw_eq ▸ solF46Real_isZeroDC hk0 1)
  have hz'_sp : spatialLoss (ZMod.stdAddCharEquiv 5) (WeightSpace.ofRaw z') = 0 :=
    hraw_eq ▸ solF46Real_spatialLoss_eq_zero (by decide) hk0 (ξ := 1) (by simp)
  have hz'_sr : spectralLossReal (WeightSpace.ofRaw z') = 0 := by
    rwa [spatialLoss_eq_spectralLossReal _ ((WeightSpace.isHermitian_ofRaw _).mpr hz'_h)
      ((WeightSpace.isZeroDC_ofRaw _).mpr hz'_dc)] at hz'_sp
  have hz'_ns : ¬SatisfiesSufficientGlobalCond (WeightSpace.ofRaw z') :=
    hraw_eq ▸ (solF46Real_not_satisfiesSufficientGlobalCond (by decide) hk0 (ξ := 1) (by simp)).2
  have h5 : ∀ k : ZMod 5, k = 0 ∨ k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 := by decide
  have hne5 : (0 : ZMod 5) ≠ 1 ∧ (1 : ZMod 5) ≠ 0 ∧ (0 : ZMod 5) ≠ 2 ∧ (2 : ZMod 5) ≠ 0 ∧
      (1 : ZMod 5) ≠ -1 ∧ (-1 : ZMod 5) ≠ 1 ∧ (1 : ZMod 5) ≠ 2 ∧ (2 : ZMod 5) ≠ 1 ∧
      (1 : ZMod 5) ≠ -2 ∧ (-2 : ZMod 5) ≠ 1 ∧ (-1 : ZMod 5) ≠ 2 ∧ (2 : ZMod 5) ≠ -1 ∧
      (2 : ZMod 5) ≠ -2 ∧ (-2 : ZMod 5) ≠ 2 ∧ (-1 : ZMod 5) ≠ 0 ∧ (-2 : ZMod 5) ≠ 0 := by decide
  have hy_h : y.IsHermitian := fun p k j => by
    rcases h5 k with rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> cases p <;>
      simp [y, hne5]
  have hy_dc : y.IsZeroDC := fun p j => by simp [y, hne5]
  have hy_u : IsUnitWeight (WeightSpace.ofRaw y) := (isUnitWeight_iff _).mpr fun k hk => by
    rw [spCross_ofRaw, Fin.sum_univ_two]; rcases h5 k with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hk rfl)
    all_goals simp [y, hne5]
    all_goals norm_num
  have hc6 : (realInvCubeRoot 6) ^ 3 = (6 : ℂ)⁻¹ := by
    simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 6)
  have hc4 : (realInvCubeRoot 4) ^ 3 = (4 : ℂ)⁻¹ := by
    simpa using realInvCubeRoot_cubed (by norm_num : (0 : ℝ) < 4)
  have hf6_rc_rstar : HasZeroSet (solF6Perturbed (1 : ZMod 5))
      (setRc (ZMod 5) ∪ setRstar (ZMod 5)) := by
    rw [solF6Perturbed_def]; rintro r (⟨k₁, k₂, m, hne, rfl⟩ | ⟨p, hp, m, k', k₃, hm, rfl⟩)
    · rw [spCross_solF6PerturbedWith hk0, ite_eq_right_iff]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> exact False.elim (hne ⟨rfl, rfl⟩)
    · exact spSelf_solF6PerturbedWith_rstar hk0 _ hp hm
  have hz'_rc_rstar : HasZeroSet (WeightSpace.ofRaw z') (setRc (ZMod 5) ∪ setRstar (ZMod 5)) := by
    rw [hraw_eq, solF46Real_def, solF46_def, herase, Finset.sum_singleton]
    rintro r (⟨k₁, k₂, k, hne, rfl⟩ | ⟨p, hp, m, k', k, hm, rfl⟩)
    · simp only [map_add, spCross_smul]
      rw [hf6_rc_rstar _ (Or.inl ⟨_, _, _, hne, rfl⟩),
        solF4_hasZeroSet_rc_rstar (by decide) (ξ := 1) (by simp) _ (Or.inl ⟨_, _, _, hne, rfl⟩),
        mul_zero, mul_zero, add_zero]
    · simp only [map_add, spSelf_smul]
      rw [hf6_rc_rstar _ (Or.inr ⟨_, hp, _, _, _, hm, rfl⟩), solF4_hasZeroSet_rc_rstar (by decide)
        (ξ := 1) (by simp) _ (Or.inr ⟨_, hp, _, _, _, hm, rfl⟩), mul_zero, mul_zero, add_zero]
  have hz'_sp_rn : ∀ {p : ParamIndex}, p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex) →
      ∀ (k' m : ZMod 5), spSelf p k' (-k') m (WeightSpace.ofRaw z') =
        if m = 2 then
          if k' = 1 ∨ k' = -1 then -(1 + Complex.I) / 2
          else if k' = 2 ∨ k' = -2 then (1 + Complex.I) / 2 else 0
        else if m = -2 then
          if k' = 1 ∨ k' = -1 then -(1 - Complex.I) / 2
          else if k' = 2 ∨ k' = -2 then (1 - Complex.I) / 2 else 0
        else 0 := fun hp k' m => by
    rw [hraw_eq, solF46Real_def, solF46_def, herase, Finset.sum_singleton, map_add, spSelf_smul,
      spSelf_smul, hc6, hc4, solF6Perturbed_def, spSelf_solF6PerturbedWith_rn hk0 _ hp,
      pertTail_def, herase, solF4_spSelf_rn (by decide) (ξ := 1) (by simp) hp]
    rcases h5 k' with rfl | rfl | rfl | rfl | rfl <;>
      rcases h5 m with rfl | rfl | rfl | rfl | rfl <;> simp [hne5] <;> ring
  have hy_rn : ∀ {p : ParamIndex}, p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex) →
      ∀ k' ∈ ({(1 : ZMod 5), -1, 2, -2} : Finset (ZMod 5)),
      ∀ m ∈ ({(2 : ZMod 5), -2} : Finset (ZMod 5)),
      spSelf p k' (-k') m (WeightSpace.ofRaw y) = 1 := fun hp k' hk' m hm => by
    rw [spSelf_ofRaw, Fin.sum_univ_two]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk' hm
    rcases hp with rfl | rfl <;> rcases hk' with rfl | rfl | rfl | rfl <;>
      rcases hm with rfl | rfl <;> (simp [y, hne5]; norm_num)
  have hyz_sr : spectralLossReal (WeightSpace.ofRaw (RawWeight.mul y z')) = 0 := by
    rw [WeightSpace.ofRaw_mul]
    refine (spectralLoss_eq_zero_of_sum_rn_zero ?_ ?_ fun p hp m _ => ?_).2
    · rintro r ⟨k, hk, rfl⟩
      rw [map_mul, (isUnitWeight_iff _).mp hy_u k hk,
        (isUnitWeight_iff _).mp (isUnitWeight_of_spectralLossReal_eq_zero hz'_sr) k hk, mul_one]
    · rintro r hr; rw [map_mul, hz'_rc_rstar r hr, mul_zero]
    · simp_rw [map_mul]
      by_cases hm : m = 2 ∨ m = -2
      · have hm_mem : m ∈ ({(2 : ZMod 5), -2} : Finset (ZMod 5)) := by simpa using hm
        have heq : ∀ k' : ZMod 5, spSelf p k' (-k') m (WeightSpace.ofRaw y) *
            spSelf p k' (-k') m (WeightSpace.ofRaw z') =
            spSelf p k' (-k') m (WeightSpace.ofRaw z') := fun k' => by
          rcases h5 k' with rfl | rfl | rfl | rfl | rfl
          · have h0 : spSelf p 0 (-0) m (WeightSpace.ofRaw z') = 0 := by
              rw [hz'_sp_rn hp]; simp [hne5]
            rw [h0, mul_zero]
          all_goals (rw [hy_rn hp _ (by simp) m hm_mem, one_mul])
        simp_rw [heq]; rw [hraw_eq, solF46Real_def]
        exact solF46_sum_rn_eq_zero hk0 (by simp) hc6 hc4 hp m
      · push Not at hm; exact Finset.sum_eq_zero fun k' _ => by simp [hz'_sp_rn hp, hm.1, hm.2]
  have hyz_sp :
      spatialLoss (ZMod.stdAddCharEquiv 5) (WeightSpace.ofRaw (RawWeight.mul y z')) = 0 := by
    rw [spatialLoss_eq_spectralLossReal _ ((WeightSpace.isHermitian_ofRaw _).mpr (hy_h.mul hz'_h))
      ((WeightSpace.isZeroDC_ofRaw _).mpr (hz'_dc.mul_right _))]; exact hyz_sr
  have hmin : min (2 * (1 / 4 : ℝ)) 1 = 1 / 2 := by norm_num
  have hmax : max (2 * (1 / 4 : ℝ) - 1) 0 = 0 := by norm_num
  have hy14_h : (unitWeightPath y (1 / 4)).IsHermitian := fun p k j => by
    simp only [unitWeightPath_apply, hmin, hmax, tripleProductPath_zero]
    rcases h5 k with rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> cases p <;>
      simp [y, hne5]
  have h14_sum : ∀ p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex),
      (∑ k' : ZMod 5, spSelf p k' (-k') (2 : ZMod 5)
        (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y (1 / 4)) z'))) =
      -(3 / 35 : ℂ) * (1 + Complex.I) := fun p hp => by
    have hy14_k : ∀ k' : ZMod 5,
        spSelf p k' (-k') (2 : ZMod 5) (WeightSpace.ofRaw (unitWeightPath y (1 / 4))) =
        if k' = 1 ∨ k' = -1 then (38 / 35 : ℂ)
        else if k' = 2 ∨ k' = -2 then 1 else 277 / 280 := fun k' => by
      rw [spSelf_ofRaw, Fin.sum_univ_two]
      simp only [unitWeightPath_apply, hmin, hmax, tripleProductPath_zero, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)]
      rcases hp with rfl | rfl <;> rcases h5 k' with rfl | rfl | rfl | rfl | rfl <;>
        (simp [y, hne5]; norm_num)
    simp_rw [WeightSpace.ofRaw_mul, map_mul, hy14_k, hz'_sp_rn hp]
    rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, -1, 2, -2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [hne5]; ring
  have hrn14 : ∑ k' : ZMod 5,
      (spSelf .a k' (-k') (2 : ZMod 5)
          (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y (1 / 4)) z')) +
        spSelf .b k' (-k') (2 : ZMod 5)
          (WeightSpace.ofRaw (RawWeight.mul (unitWeightPath y (1 / 4)) z'))) ≠ 0 := by
    rw [Finset.sum_add_distrib, h14_sum .a (by simp), h14_sum .b (by simp)]
    intro h0; have hre := congr_arg Complex.re h0; norm_num at hre
  have hpos14 := spectralLossReal_pos_of_rn_sum_ne_zero (k := (2 : ZMod 5)) (by decide) hrn14
  refine ⟨hz'_h, hz'_dc, hz'_sr, hz'_sp, hz'_ns, hy_h, hy_dc, hy_u, hy_h.mul hz'_h,
    hz'_dc.mul_right _, hyz_sr, hyz_sp, hy14_h.mul hz'_h, hz'_dc.mul_right _, hpos14, ?_⟩
  rw [spatialLoss_eq_spectralLossReal _ ((WeightSpace.isHermitian_ofRaw _).mpr
    (hy14_h.mul hz'_h)) ((WeightSpace.isZeroDC_ofRaw _).mpr (hz'_dc.mul_right _))]
  exact hpos14.ne'

/-- Three-variable AM-GM inequality $3 (u v w)^{2/3} \le u^2 + v^2 + w^2$ for $u, v, w \ge 0$. -/
theorem three_mul_rpow_two_div_three_le_add_sq {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    3 * (u * v * w) ^ ((2 : ℝ) / 3) ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
  let a : ℝ := u ^ ((2 : ℝ) / 3); let b : ℝ := v ^ ((2 : ℝ) / 3); let c : ℝ := w ^ ((2 : ℝ) / 3)
  have hcube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]; norm_num
  have habc : (u * v * w) ^ ((2 : ℝ) / 3) = a * b * c := by
    dsimp [a, b, c]; rw [Real.mul_rpow (mul_nonneg hu hv) hw, Real.mul_rpow hu hv]
  have ha := hcube hu; have hb := hcube hv; have hc := hcube hw
  have hnonneg : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 :=
    div_nonneg (mul_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg hu _)
      (Real.rpow_nonneg hv _)) (Real.rpow_nonneg hw _)) (by positivity)) (by norm_num)
  have hdiff : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  change a ^ 3 = u ^ 2 at ha; change b ^ 3 = v ^ 2 at hb; change c ^ 3 = w ^ 2 at hc
  rw [habc, ← ha, ← hb, ← hc]; linarith

/-- If $x \in \mathbb{R}^q$ satisfies $1 \le \sum_j x_j^3$, then $1 \le \sum_j x_j^2$. -/
theorem one_le_sum_sq_of_one_le_sum_cube {q : ℕ} {x : Fin q → ℝ}
    (hsum : 1 ≤ ∑ j : Fin q, (x j) ^ 3) :
    1 ≤ ∑ j : Fin q, (x j) ^ 2 := by
  by_cases hex : ∃ j₀ : Fin q, 1 ≤ x j₀
  · rcases hex with ⟨j₀, hj₀⟩
    exact (by nlinarith : 1 ≤ (x j₀) ^ 2).trans
      (Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j₀))
  · push Not at hex
    exact hsum.trans (Finset.sum_le_sum fun j _ => by
      nlinarith [mul_nonneg (sq_nonneg (x j)) (sub_nonneg.mpr (hex j).le)])

/-- If $x \in \mathbb{R}^q$ satisfies $\sum_j x_j^3 = 1$, then $1 \le \sum_j x_j^2$. -/
theorem sum_sq_ge_one_of_sum_cube_eq_one {q : ℕ} {x : Fin q → ℝ}
    (hsum : ∑ j : Fin q, (x j) ^ 3 = 1) :
    1 ≤ ∑ j : Fin q, (x j) ^ 2 :=
  one_le_sum_sq_of_one_le_sum_cube hsum.symm.le

/-- Corner-minimization characterization on the positive cubic simplex $\sum_j x_j^3 = 1$. -/
theorem sum_sq_eq_one_iff_of_sum_cube_eq_one {q : ℕ} {x : Fin q → ℝ}
    (hx : ∀ j : Fin q, 0 ≤ x j) (hsum : ∑ j : Fin q, (x j) ^ 3 = 1) :
    ∑ j : Fin q, (x j) ^ 2 = 1 ↔ ∀ j : Fin q, x j = 0 ∨ x j = 1 := by
  have hx1 : ∀ j : Fin q, x j ≤ 1 := fun j => by
    have hc : (x j) ^ 3 ≤ 1 := hsum ▸ Finset.single_le_sum (f := fun i => (x i) ^ 3)
      (fun i _ => pow_nonneg (hx i) 3) (Finset.mem_univ j)
    by_contra hgt; push Not at hgt; have hsq : 1 < (x j) ^ 2 := by nlinarith
    nlinarith
  have hdiff : ∑ j : Fin q, (x j) ^ 2 - 1 = ∑ j : Fin q, (x j) ^ 2 * (1 - x j) := by
    calc
      ∑ j : Fin q, (x j) ^ 2 - 1 = ∑ j : Fin q, (x j) ^ 2 - ∑ j : Fin q, (x j) ^ 3 := by
        rw [hsum]
      _ = ∑ j : Fin q, (x j) ^ 2 * (1 - x j) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · intro heq j
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hx1 i))).mp (by linarith) j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hall).imp sq_eq_zero_iff.mp fun h => (sub_eq_zero.mp h).symm
  · intro h01
    have hz : ∑ j : Fin q, (x j) ^ 2 * (1 - x j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rcases h01 j with hj | hj <;> simp [hj]
    linarith

/-- Per-frequency $L_2$-norm lower bound for unit weights satisfying $\sum_j a_j b_j c_j = 1$. -/
theorem three_le_sum_norm_sq_of_sum_mul_eq_one {q : ℕ} {a b c : Fin q → ℂ}
    (hsum : ∑ j : Fin q, a j * b j * c j = 1) :
    3 ≤ 3 * ∑ j : Fin q, (‖a j‖ * ‖b j‖ * ‖c j‖) ^ ((2 : ℝ) / 3) ∧
      3 * ∑ j : Fin q, (‖a j‖ * ‖b j‖ * ‖c j‖) ^ ((2 : ℝ) / 3) ≤
        ∑ j : Fin q, (‖a j‖ ^ 2 + ‖b j‖ ^ 2 + ‖c j‖ ^ 2) := by
  let t : Fin q → ℝ := fun j => ‖a j‖ * ‖b j‖ * ‖c j‖
  have ht : ∀ j : Fin q, 0 ≤ t j := fun _ => by positivity
  let x : Fin q → ℝ := fun j => (t j) ^ ((1 : ℝ) / 3)
  have hxc : ∀ j : Fin q, (x j) ^ 3 = t j := fun j => by
    dsimp [x]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (ht j)]; norm_num
  have hxs : ∀ j : Fin q, (x j) ^ 2 = (t j) ^ ((2 : ℝ) / 3) := fun j => by
    dsimp [x]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ht j)]; norm_num
  have hsum_t : 1 ≤ ∑ j : Fin q, (x j) ^ 3 := by
    simp_rw [hxc]
    calc
      (1 : ℝ) = ‖∑ j : Fin q, a j * b j * c j‖ := by rw [hsum]; simp
      _ ≤ ∑ j : Fin q, ‖a j * b j * c j‖ := norm_sum_le _ _
      _ = ∑ j : Fin q, t j := Finset.sum_congr rfl fun _ _ => by simp [t]
  have h1 : 1 ≤ ∑ j : Fin q, (t j) ^ ((2 : ℝ) / 3) := by
    simp_rw [← hxs]; exact one_le_sum_sq_of_one_le_sum_cube hsum_t
  refine ⟨by linarith, ?_⟩; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ =>
    three_mul_rpow_two_div_three_le_add_sq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

/-- The augmented identity achieves minimum per-frequency squared $L_2$ norm $3$. -/
theorem sum_norm_sq_augmentedIdentity {K : Type*} (q_y : ℕ) (k : K) :
    ∑ j : Fin (q_y + 1),
      (‖augmentedIdentity K q_y .a k j‖ ^ 2 + ‖augmentedIdentity K q_y .b k j‖ ^ 2 +
        ‖augmentedIdentity K q_y .c k j‖ ^ 2) = 3 := by
  rw [Finset.sum_eq_single (0 : Fin (q_y + 1))]
  · simp; norm_num
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ 0))

/-- Per-frequency squared $L_2$ norm $\sum_{p, j} \|z_{p k j}\|^2$ of $\mathbf{z} \in
\mathcal{Z}_q$. -/
noncomputable def RawWeight.freqNormSq {K : Type*} {q : ℕ} (z : RawWeight K q) (k : K) : ℝ :=
  ∑ p : ParamIndex, ∑ j : Fin q, ‖z p k j‖ ^ 2
theorem RawWeight.freqNormSq_def {K : Type*} {q : ℕ} (z : RawWeight K q) (k : K) :
    z.freqNormSq k = ∑ p : ParamIndex, ∑ j : Fin q, ‖z p k j‖ ^ 2 := by rfl

/-- Total squared $L_2$ norm $\sum_{k \in K} \sum_{p, j} \|z_{p k j}\|^2$ of $\mathbf{z} \in
\mathcal{Z}_q$. -/
noncomputable def RawWeight.normSq {K : Type*} [Fintype K] {q : ℕ} (z : RawWeight K q) : ℝ :=
  ∑ k : K, z.freqNormSq k
theorem RawWeight.normSq_def {K : Type*} [Fintype K] {q : ℕ} (z : RawWeight K q) :
    z.normSq = ∑ k : K, z.freqNormSq k := by rfl

private theorem sum_norm_sq_mul_bank {K : Type*} {q₁ q₂ : ℕ}
    (y : RawWeight K q₁) (z' : RawWeight K q₂) (p : ParamIndex) (k : K) :
    (∑ j : Fin (q₁ * q₂), ‖RawWeight.mul y z' p k j‖ ^ 2) =
      (∑ j₁ : Fin q₁, ‖y p k j₁‖ ^ 2) * (∑ j₂ : Fin q₂, ‖z' p k j₂‖ ^ 2) := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [RawWeight.mul_finProdFinEquiv, norm_mul, mul_pow, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Multiplying by $\mathbf{e} \in \mathcal{Z}_{q_y + 1}$ preserves the per-frequency squared
$L_2$ norm. -/
@[simp] theorem freqNormSq_mul_augmentedIdentity {K : Type*} {q_y q' : ℕ}
    (z' : RawWeight K q') (k : K) :
    (RawWeight.mul (augmentedIdentity K q_y) z').freqNormSq k = z'.freqNormSq k := by
  rw [RawWeight.freqNormSq_def, RawWeight.freqNormSq_def]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_norm_sq_mul_bank, Finset.sum_eq_single (0 : Fin (q_y + 1))]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ 0))

/-- Multiplying by $\mathbf{e} \in \mathcal{Z}_{q_y + 1}$ preserves the total squared $L_2$
norm. -/
@[simp] theorem normSq_mul_augmentedIdentity {K : Type*} [Fintype K] {q_y q' : ℕ}
    (z' : RawWeight K q') :
    (RawWeight.mul (augmentedIdentity K q_y) z').normSq = z'.normSq := by
  simp [RawWeight.normSq_def]

private theorem one_le_prod_bank_norm_sq {q : ℕ} {a b c : Fin q → ℂ}
    (hsum : ∑ j : Fin q, a j * b j * c j = 1) :
    1 ≤ (∑ j : Fin q, ‖a j‖ ^ 2) * (∑ j : Fin q, ‖b j‖ ^ 2) * (∑ j : Fin q, ‖c j‖ ^ 2) := by
  let Ya := ∑ j : Fin q, ‖a j‖ ^ 2; let Yb := ∑ j : Fin q, ‖b j‖ ^ 2
  let Yc := ∑ j : Fin q, ‖c j‖ ^ 2
  have hYa : 0 ≤ Ya := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hYb : 0 ≤ Yb := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hYc : 0 ≤ Yc := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc_le : ∀ j : Fin q, ‖c j‖ ≤ Real.sqrt Yc := fun j => by
    rw [← Real.sqrt_sq (norm_nonneg (c j))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖c i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have hcs : (∑ j : Fin q, ‖a j‖ * ‖b j‖) ^ 2 ≤ Ya * Yb := by
    by_cases h0 : Ya = 0
    · have ha0 : ∀ j : Fin q, ‖a j‖ = 0 := fun j => sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 j (Finset.mem_univ j))
      simp [h0, ha0]
    · have hYa_pos : 0 < Ya := lt_of_le_of_ne hYa (Ne.symm h0)
      have hquad : 0 ≤ ∑ j : Fin q, (‖b j‖ * Ya - ‖a j‖ * (∑ i : Fin q, ‖a i‖ * ‖b i‖)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ j : Fin q, (‖b j‖ * Ya - ‖a j‖ * (∑ i : Fin q, ‖a i‖ * ‖b i‖)) ^ 2 =
          Ya * (Ya * Yb - (∑ i : Fin q, ‖a i‖ * ‖b i‖) ^ 2) := by
        simp_rw [show ∀ j : Fin q, (‖b j‖ * Ya - ‖a j‖ * (∑ i : Fin q, ‖a i‖ * ‖b i‖)) ^ 2 =
          Ya ^ 2 * ‖b j‖ ^ 2 - 2 * Ya * (∑ i : Fin q, ‖a i‖ * ‖b i‖) * (‖a j‖ * ‖b j‖) +
            (∑ i : Fin q, ‖a i‖ * ‖b i‖) ^ 2 * ‖a j‖ ^ 2 from fun _ => by ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp [Ya, Yb]; ring
      rw [hexp] at hquad; nlinarith
  have h1 : 1 ≤ (∑ j : Fin q, ‖a j‖ * ‖b j‖) * Real.sqrt Yc := by
    calc
      (1 : ℝ) = ‖∑ j : Fin q, a j * b j * c j‖ := by rw [hsum]; simp
      _ ≤ ∑ j : Fin q, ‖a j * b j * c j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin q, ‖a j‖ * ‖b j‖ * Real.sqrt Yc := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hc_le j) (by positivity)
      _ = (∑ j : Fin q, ‖a j‖ * ‖b j‖) * Real.sqrt Yc := (Finset.sum_mul _ _ _).symm
  have hmul_sq : ((∑ j : Fin q, ‖a j‖ * ‖b j‖) * Real.sqrt Yc) ^ 2 =
      (∑ j : Fin q, ‖a j‖ * ‖b j‖) ^ 2 * Yc := by rw [mul_pow, Real.sq_sqrt hYc]
  have hsq : 1 ≤ (∑ j : Fin q, ‖a j‖ * ‖b j‖) ^ 2 * Yc := by nlinarith
  nlinarith

/-- Per-frequency $L_2$-norm lower bound for Khatri-Rao multiplication by a unit factor. -/
theorem freqNormSq_mul_unit_ge {K : Type*} {q_y q' : ℕ}
    (y : RawWeight K q_y) (z' : RawWeight K q') {k : K}
    (hy : spCross k k k (WeightSpace.ofRaw y) = 1) :
    3 * ((∑ j : Fin q', ‖z' .a k j‖ ^ 2) * (∑ j : Fin q', ‖z' .b k j‖ ^ 2) *
          (∑ j : Fin q', ‖z' .c k j‖ ^ 2)) ^ ((1 : ℝ) / 3) ≤
      (RawWeight.mul y z').freqNormSq k := by
  rw [spCross_ofRaw] at hy; have hY := one_le_prod_bank_norm_sq hy
  let A := (∑ j : Fin q_y, ‖y .a k j‖ ^ 2) * (∑ j : Fin q', ‖z' .a k j‖ ^ 2)
  let B := (∑ j : Fin q_y, ‖y .b k j‖ ^ 2) * (∑ j : Fin q', ‖z' .b k j‖ ^ 2)
  let C := (∑ j : Fin q_y, ‖y .c k j‖ ^ 2) * (∑ j : Fin q', ‖z' .c k j‖ ^ 2)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  let Z := (∑ j : Fin q', ‖z' .a k j‖ ^ 2) * (∑ j : Fin q', ‖z' .b k j‖ ^ 2) *
    (∑ j : Fin q', ‖z' .c k j‖ ^ 2)
  have hZ : 0 ≤ Z := by positivity
  have hZ_le : Z ≤ A * B * C := by
    rw [show A * B * C = ((∑ j : Fin q_y, ‖y .a k j‖ ^ 2) * (∑ j : Fin q_y, ‖y .b k j‖ ^ 2) *
      (∑ j : Fin q_y, ‖y .c k j‖ ^ 2)) * Z by dsimp [A, B, C, Z]; ring]
    exact le_mul_of_one_le_left hZ hY
  have hamgm := three_mul_rpow_two_div_three_le_add_sq
    (Real.sqrt_nonneg A) (Real.sqrt_nonneg B) (Real.sqrt_nonneg C)
  rw [Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sq_sqrt hC,
    ← Real.sqrt_mul hA, ← Real.sqrt_mul (mul_nonneg hA hB),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)] at hamgm
  norm_num at hamgm
  have hrpow : Z ^ ((1 : ℝ) / 3) ≤ (A * B * C) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hZ hZ_le (by norm_num)
  rw [RawWeight.freqNormSq_def, ParamIndex.sum_univ,
    sum_norm_sq_mul_bank, sum_norm_sq_mul_bank, sum_norm_sq_mul_bank]
  change 3 * Z ^ ((1 : ℝ) / 3) ≤ A + B + C; linarith

/-- Total $L_2$-norm preference for lower-order global solutions: when $\mathbf{z}'$ has zero DC
component and balanced parameter-bank norms at nonzero frequencies, and both
$\mathbf{y} * \mathbf{z}'$ and $\mathbf{z}'$ achieve zero real spectral loss,
$\|\mathbf{e} * \mathbf{z}'\|_2^2 \le \|\mathbf{y} * \mathbf{z}'\|_2^2$. -/
theorem normSq_augmentedIdentity_mul_le {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    {q_y q' : ℕ} (y : RawWeight K (q_y + 1)) (z' : RawWeight K q')
    (hz₀ : z'.IsZeroDC)
    (hbal : ∀ k : K, k ≠ 0 →
      (∑ j : Fin q', ‖z' .a k j‖ ^ 2) = (∑ j : Fin q', ‖z' .b k j‖ ^ 2) ∧
      (∑ j : Fin q', ‖z' .b k j‖ ^ 2) = (∑ j : Fin q', ‖z' .c k j‖ ^ 2))
    (hz : spectralLossReal (WeightSpace.ofRaw (RawWeight.mul y z')) = 0)
    (hz' : spectralLossReal (WeightSpace.ofRaw z') = 0) :
    (RawWeight.mul (augmentedIdentity K q_y) z').normSq ≤ (RawWeight.mul y z').normSq := by
  rw [WeightSpace.ofRaw_mul] at hz
  have hy_unit := isUnitWeight_factor_of_mul_global_opt hz hz'
  rw [RawWeight.normSq_def, RawWeight.normSq_def]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [freqNormSq_mul_augmentedIdentity]
  by_cases hk : k = 0
  · subst hk
    rw [RawWeight.freqNormSq_def,
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => by simp [hz₀ p j]]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rcases hbal k hk with ⟨hab, hbc⟩
    let S : ℝ := ∑ j : Fin q', ‖z' .a k j‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz'_eq : z'.freqNormSq k = 3 * S := by
      rw [RawWeight.freqNormSq_def, ParamIndex.sum_univ]
      change S + _ + _ = 3 * S; rw [← hbc, ← hab]; ring
    have hcube : (S * S * S) ^ ((1 : ℝ) / 3) = S := by
      rw [show S * S * S = S ^ 3 by ring, ← Real.rpow_natCast S 3, ← Real.rpow_mul hS]; norm_num
    have hge := freqNormSq_mul_unit_ge y z' ((isUnitWeight_iff _).mp hy_unit k hk)
    change 3 * (S * _ * _) ^ ((1 : ℝ) / 3) ≤ _ at hge
    rw [← hbc, ← hab, hcube, ← hz'_eq] at hge; exact hge

/-- Counterexample showing `normSq_augmentedIdentity_mul_le` (`proofs2.tex:529-548`) fails when
bank-norm balance (`hbal`) is omitted: on $\mathbb{Z}_3$, rescaling `solF6Real` by $(2, 1/2, 1)$
gives a Hermitian zero-DC global minimizer $\mathbf{z}'$ (`SatisfiesSufficientGlobalCond`,
`spatialLoss = 0`) with $\|\mathbf{e} * \mathbf{z}'\|_2^2 = 63 c$, whereas the order-2 Hermitian
zero-DC unit weight $\mathbf{y}$ with node 0 $= (1/2, 2, 1)$ and node 1 $= (1/10, 1/10, 0)$ keeps
$\mathbf{y} * \mathbf{z}'$ globally optimal while reducing its norm to
$\frac{3651}{100} c < 63 c$. -/
theorem normSq_augmentedIdentity_mul_le_unbalanced_counterexample :
    let rawSyn : RawWeight (ZMod 3) 3 := RawWeight.add
      (RawWeight.add (singleFreqRaw 1 (star omega3) (star omega3) (star omega3))
        (singleFreqRaw 1 omega3 omega3 omega3))
      (singleFreqRaw 1 1 1 1)
    let rawNu : RawWeight (ZMod 3) 2 :=
      RawWeight.add (singleFreqRaw 1 1 (-1) (-1)) (singleFreqRaw 1 1 1 1)
    let z0Raw : RawWeight (ZMod 3) 6 :=
      RawWeight.smul (realInvCubeRoot 6) (RawWeight.mul rawSyn rawNu)
    let z' : RawWeight (ZMod 3) 6 := fun p k j =>
      (match p with | .a => 2 | .b => 2⁻¹ | .c => 1) * z0Raw p k j
    let y : RawWeight (ZMod 3) (1 + 1) := fun p k j =>
      if k = 0 then 0 else
      if j = 0 then match p with | .a => 2⁻¹ | .b => 2 | .c => 1
      else match p with | .a => 1 / 10 | .b => 1 / 10 | .c => 0
    z'.IsHermitian ∧ z'.IsZeroDC ∧
      SatisfiesSufficientGlobalCond (WeightSpace.ofRaw z') ∧
      spectralLossReal (WeightSpace.ofRaw z') = 0 ∧
      spatialLoss (ZMod.stdAddCharEquiv 3) (WeightSpace.ofRaw z') = 0 ∧
      y.IsHermitian ∧ y.IsZeroDC ∧ IsUnitWeight (WeightSpace.ofRaw y) ∧
      (RawWeight.mul y z').IsHermitian ∧ (RawWeight.mul y z').IsZeroDC ∧
      SatisfiesSufficientGlobalCond (WeightSpace.ofRaw (RawWeight.mul y z')) ∧
      spectralLossReal (WeightSpace.ofRaw (RawWeight.mul y z')) = 0 ∧
      spatialLoss (ZMod.stdAddCharEquiv 3) (WeightSpace.ofRaw (RawWeight.mul y z')) = 0 ∧
      (RawWeight.mul y z').normSq < (RawWeight.mul (augmentedIdentity (ZMod 3) 1) z').normSq := by
  intro rawSyn rawNu z0Raw z' y
  have hz0_eq : WeightSpace.ofRaw z0Raw = solF6Real (1 : ℂ) (fun _ : ZMod 3 => 1) := by
    have hhalf : halfFreqs 3 = {1} := by
      ext x; rw [mem_halfFreqs_iff, Finset.mem_singleton]; revert x; decide
    have hsyn : WeightSpace.ofRaw rawSyn = solZSyn (1 : ZMod 3) := by
      rw [solZSyn_def, sq, genUSyn_def, genOne_def,
        singleFreqGen_mul (by decide : (1 : ZMod 3) ≠ -1), ← pow_two, ← star_omega3,
        singleFreqGen_def, singleFreqGen_def, singleFreqGen_def, ← WeightSpace.ofRaw_add,
        ← WeightSpace.ofRaw_add]
    have hnu : WeightSpace.ofRaw rawNu = solZNu (1 : ZMod 3) 1 := by
      rw [solZNu_def, genUNu_def, genOne_def, singleFreqGen_def, singleFreqGen_def,
        ← WeightSpace.ofRaw_add]; simp [rawNu]
    dsimp [z0Raw]; rw [← WeightSpace.ofRaw_smul, WeightSpace.ofRaw_mul, hsyn, hnu, solF6Real_def,
      solF6_def, hhalf, Finset.sum_singleton, mul_one]
  have hz0_h : z0Raw.IsHermitian := (WeightSpace.isHermitian_ofRaw _).mp
    (hz0_eq ▸ solF6Real_isHermitian 1 (fun _ _ => WeightSpace.isHermitian_one _))
  have hz0_dc : z0Raw.IsZeroDC :=
    (WeightSpace.isZeroDC_ofRaw _).mp (hz0_eq ▸ solF6Real_isZeroDC 1 _)
  have hz0_suff := (satisfiesSufficientGlobalCond_iff (WeightSpace.ofRaw z0Raw)).mp
    (hz0_eq ▸ solF6Real_satisfiesSufficientGlobalCond (by decide : Odd 3) norm_one
      (fun _ _ => isUnitWeight_one _))
  have hz'_h : z'.IsHermitian := fun p k j => by
    cases p <;> simp [z', hz0_h _ k j, mul_comm]
  have hz'_dc : z'.IsZeroDC := fun p j => by simp [z', hz0_dc p j]
  have hz'_cross k₁ k₂ k₃ : spCross k₁ k₂ k₃ (WeightSpace.ofRaw z') =
      spCross k₁ k₂ k₃ (WeightSpace.ofRaw z0Raw) := by
    rw [spCross_ofRaw, spCross_ofRaw]; refine Finset.sum_congr rfl fun j _ => ?_; dsimp [z']; ring
  have hz'_self {p : ParamIndex} (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex))
      (k₁ k₂ k₃ : ZMod 3) : spSelf p k₁ k₂ k₃ (WeightSpace.ofRaw z') =
        (if p = .a then 4 else 4⁻¹) * spSelf p k₁ k₂ k₃ (WeightSpace.ofRaw z0Raw) := by
    rw [spSelf_ofRaw, spSelf_ofRaw, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rcases hp with rfl | rfl <;> dsimp [z'] <;> simp <;> ring
  have hz'_suff : SatisfiesSufficientGlobalCond (WeightSpace.ofRaw z') :=
    (satisfiesSufficientGlobalCond_iff _).mpr
      ⟨fun k hk => (hz'_cross k k k).trans (hz0_suff.1 k hk),
       fun k₁ k₂ k₃ h => (hz'_cross k₁ k₂ k₃).trans (hz0_suff.2.1 k₁ k₂ k₃ h),
       fun p hp k₁ k₂ => by rw [hz'_self hp, hz0_suff.2.2.1 p hp k₁ k₂, mul_zero],
       fun p hp m k₁ k₂ hm => by rw [hz'_self hp, hz0_suff.2.2.2 p hp m k₁ k₂ hm, mul_zero]⟩
  have h3 : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = -1 := by decide
  have hy_h : y.IsHermitian := fun p k j => by
    rcases h3 k with rfl | rfl | rfl <;> fin_cases j <;> cases p <;> simp [y]
  have hy_dc : y.IsZeroDC := fun p j => by simp [y]
  have hy_u : IsUnitWeight (WeightSpace.ofRaw y) := (isUnitWeight_iff _).mpr fun k hk => by
    rw [spCross_ofRaw, Fin.sum_univ_two]; simp [y, hk]
  have hyz_suff : SatisfiesSufficientGlobalCond (WeightSpace.ofRaw (RawWeight.mul y z')) := by
    rw [WeightSpace.ofRaw_mul, mul_comm]
    exact (satisfiesSufficientGlobalCond_mul_unit hz'_suff hy_u).1
  let c : ℝ := ‖realInvCubeRoot 6‖ ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr (realInvCubeRoot_ne_zero (by norm_num)))
  have hz'_bank (p : ParamIndex) (k : ZMod 3) (hk : k ≠ 0) :
      (∑ j : Fin 6, ‖z' p k j‖ ^ 2) = (match p with | .a => 24 | .b => 3 / 2 | .c => 6) * c := by
    have hadd {q₁ q₂ : ℕ} (u : RawWeight (ZMod 3) q₁) (v : RawWeight (ZMod 3) q₂) :
        (∑ j : Fin (q₁ + q₂), ‖RawWeight.add u v p k j‖ ^ 2) =
          (∑ j : Fin q₁, ‖u p k j‖ ^ 2) + (∑ j : Fin q₂, ‖v p k j‖ ^ 2) := by
      rw [← Equiv.sum_comp finSumFinEquiv]; simp [Fintype.sum_sum_type]
    have hsf a b c₀ (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc₀ : ‖c₀‖ = 1) :
        (∑ j : Fin 1, ‖singleFreqRaw 1 a b c₀ p k j‖ ^ 2) = 1 := by
      rw [Fin.sum_univ_one, singleFreqRaw_def, sfFactor_def]
      rcases h3 k with rfl | rfl | rfl
      · exact False.elim (hk rfl)
      all_goals (cases p <;> simp [ha, hb, hc₀, (by decide : (-1 : ZMod 3) ≠ 1)])
    have h0 : ∑ j : Fin (3 * 2), ‖z0Raw p k j‖ ^ 2 = 6 * c := by
      simp_rw [z0Raw, RawWeight.smul_apply, norm_mul, mul_pow, ← Finset.mul_sum,
        sum_norm_sq_mul_bank]
      have hsyn : ∑ j₁ : Fin 3, ‖rawSyn p k j₁‖ ^ 2 = 3 := by
        change ∑ j₁ : Fin ((1 + 1) + 1), ‖RawWeight.add (RawWeight.add _ _) _ p k j₁‖ ^ 2 = 3
        rw [hadd, hadd, hsf _ _ _ norm_star_omega3 norm_star_omega3 norm_star_omega3,
          hsf _ _ _ norm_omega3 norm_omega3 norm_omega3, hsf _ _ _ norm_one norm_one norm_one]
        norm_num
      have hnu : ∑ j₂ : Fin 2, ‖rawNu p k j₂‖ ^ 2 = 2 := by
        change ∑ j₂ : Fin (1 + 1), ‖RawWeight.add _ _ p k j₂‖ ^ 2 = 2
        rw [hadd, hsf _ _ _ norm_one (by simp) (by simp), hsf _ _ _ norm_one norm_one norm_one]
        norm_num
      rw [hsyn, hnu]; change c * (3 * 2) = 6 * c; ring
    simp_rw [z', norm_mul, mul_pow, ← Finset.mul_sum]; rw [h0]; cases p <;> norm_num <;> ring
  have hsum3 (f : ZMod 3 → ℝ) (hf0 : f 0 = 0) (hf1 : f 1 = f (-1)) :
      (∑ k : ZMod 3, f k) = 2 * f 1 := by
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, -1} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hf0, hf1]; ring
  have hfreq_e : (RawWeight.mul (augmentedIdentity (ZMod 3) 1) z').normSq = 63 * c := by
    have hne k (hk : k ≠ 0) : z'.freqNormSq k = (63 / 2 : ℝ) * c := by
      rw [RawWeight.freqNormSq_def, ParamIndex.sum_univ, hz'_bank .a k hk, hz'_bank .b k hk,
        hz'_bank .c k hk]; ring
    rw [normSq_mul_augmentedIdentity, RawWeight.normSq_def, hsum3 _ (by
        rw [RawWeight.freqNormSq_def]
        exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => by simp [hz'_dc p j])
      (by rw [hne 1 (by decide), hne (-1) (by decide)]), hne 1 (by decide)]; ring
  have hfreq_y : (RawWeight.mul y z').normSq = (3651 / 100 : ℝ) * c := by
    have hne k (hk : k ≠ 0) : (RawWeight.mul y z').freqNormSq k = (3651 / 200 : ℝ) * c := by
      rw [RawWeight.freqNormSq_def, ParamIndex.sum_univ, sum_norm_sq_mul_bank,
        sum_norm_sq_mul_bank, sum_norm_sq_mul_bank, hz'_bank .a k hk, hz'_bank .b k hk,
        hz'_bank .c k hk]
      have hyb (p : ParamIndex) : (∑ j₁ : Fin 2, ‖y p k j₁‖ ^ 2) =
          match p with | .a => 26 / 100 | .b => 401 / 100 | .c => 1 := by
        rw [Fin.sum_univ_two]; cases p <;> simp [y, hk] <;> norm_num
      rw [hyb .a, hyb .b, hyb .c]; ring
    rw [RawWeight.normSq_def, hsum3 _ (by
        rw [RawWeight.freqNormSq_def]
        exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => by simp [hy_dc p _])
      (by rw [hne 1 (by decide), hne (-1) (by decide)]), hne 1 (by decide)]; ring
  refine ⟨hz'_h, hz'_dc, hz'_suff, spectralLossReal_eq_zero_of_sufficient hz'_suff,
    spatialLoss_eq_zero_of_sufficient (ZMod.stdAddCharEquiv 3) hz'_h hz'_dc hz'_suff, hy_h, hy_dc,
    hy_u, hy_h.mul hz'_h, hy_dc.mul_left z', hyz_suff, spectralLossReal_eq_zero_of_sufficient
    hyz_suff, spatialLoss_eq_zero_of_sufficient (ZMod.stdAddCharEquiv 3) (hy_h.mul hz'_h)
      (hy_dc.mul_left z') hyz_suff, ?_⟩
  rw [hfreq_e, hfreq_y]; nlinarith

/-! ### Infinite-Width Limit under i.i.d. Complex Gaussian Initialization -/

/-- Infinite-width asymptotic diagonal convergence of $q^{-1} H = q^{-1} J J^*$ under the
cross-bank law-of-large-numbers moment condition. -/
theorem tendsto_spCrossGramEntry_div_ord {K : Type*} [Fintype K] [DecidableEq K]
    (q : ℕ → ℕ) (z : ∀ n : ℕ, RawWeight K (q n)) (σ : ℝ)
    (hLLN : ∀ (p₁ p₂ : ParamIndex), p₁ ≠ p₂ → ∀ (k₁ k₁' k₂ k₂' : K),
      Filter.Tendsto
        (fun n => ((q n : ℂ)⁻¹) * ∑ j : Fin (q n),
          z n p₁ k₁ j * star (z n p₁ k₁' j) * (z n p₂ k₂ j * star (z n p₂ k₂' j)))
        Filter.atTop (nhds (if k₁ = k₁' ∧ k₂ = k₂' then (σ : ℂ) ^ 4 else 0)))
    (idx idx' : K × K × K) :
    Filter.Tendsto (fun n => ((q n : ℂ)⁻¹) * spCrossGramEntry (z n) idx idx')
      Filter.atTop (nhds (if idx = idx' then 3 * (σ : ℂ) ^ 4 else 0)) := by
  rcases idx with ⟨k₁, k₂, k₃⟩; rcases idx' with ⟨k₁', k₂', k₃'⟩
  have hterm (P : Prop) [Decidable P] (p₁ p₂ : ParamIndex) (hp : p₁ ≠ p₂) (a a' b b' : K) :
      Filter.Tendsto
        (fun n => ((q n : ℂ)⁻¹) * if P then ∑ j : Fin (q n),
          z n p₁ a j * star (z n p₁ a' j) * (z n p₂ b j * star (z n p₂ b' j)) else 0)
        Filter.atTop (nhds (if P then (if a = a' ∧ b = b' then (σ : ℂ) ^ 4 else 0) else 0)) := by
    by_cases hP : P
    · simp only [hP, ite_true]; exact hLLN p₁ p₂ hp a a' b b'
    · simp only [hP, ite_false, mul_zero]; exact tendsto_const_nhds
  have hsum := ((hterm (k₁ = k₁') .b .c (by decide) k₂ k₂' k₃ k₃').add
    (hterm (k₂ = k₂') .a .c (by decide) k₁ k₁' k₃ k₃')).add
    (hterm (k₃ = k₃') .a .b (by decide) k₁ k₁' k₂ k₂')
  rw [← show (if k₁ = k₁' then (if k₂ = k₂' ∧ k₃ = k₃' then (σ : ℂ) ^ 4 else 0) else 0) +
      (if k₂ = k₂' then (if k₁ = k₁' ∧ k₃ = k₃' then (σ : ℂ) ^ 4 else 0) else 0) +
      (if k₃ = k₃' then (if k₁ = k₁' ∧ k₂ = k₂' then (σ : ℂ) ^ 4 else 0) else 0) =
      if (k₁, k₂, k₃) = (k₁', k₂', k₃') then 3 * (σ : ℂ) ^ 4 else 0 by
    by_cases h1 : k₁ = k₁' <;> by_cases h2 : k₂ = k₂' <;> by_cases h3 : k₃ = k₃' <;>
      simp [h1, h2, h3]; ring]
  exact hsum.congr fun _ => by simp only [spCrossGramEntry_eq, mul_add]

/-- Limiting infinite-width diagonal Gram matrix $H_\infty = 3 \sigma^4 I$. -/
def limitGramMatrix (K : Type*) [DecidableEq K] (σ : ℝ) : Matrix (K × K × K) (K × K × K) ℂ :=
  (3 * (σ : ℂ) ^ 4) • (1 : Matrix (K × K × K) (K × K × K) ℂ)
theorem limitGramMatrix_def (K : Type*) [DecidableEq K] (σ : ℝ) :
    limitGramMatrix K σ = (3 * (σ : ℂ) ^ 4) • (1 : Matrix (K × K × K) (K × K × K) ℂ) := by rfl

/-- Limiting infinite-width sum-potential velocity
$\dot{\mathbf{r}} = -H_\infty \overline{\nabla_{\mathbf{r}} \tilde{\ell}}$. -/
def decoupledLimitFlow {K : Type*} [Fintype K] [DecidableEq K] (σ : ℝ)
    (r : K × K × K → ℂ) : K × K × K → ℂ :=
  -((limitGramMatrix K σ).mulVec (modifiedLossConjGrad r))
theorem decoupledLimitFlow_def {K : Type*} [Fintype K] [DecidableEq K] (σ : ℝ)
    (r : K × K × K → ℂ) :
    decoupledLimitFlow σ r = -((limitGramMatrix K σ).mulVec (modifiedLossConjGrad r)) := by rfl

/-- Coordinatewise decoupled formula
$\dot{r}_{k_1 k_2 k} = -6 \sigma^4 (r_{k_1 k_2 k} - \mathbb{I}(k_1 = k_2 = k))$. -/
@[simp] theorem decoupledLimitFlow_apply {K : Type*} [Fintype K] [DecidableEq K] (σ : ℝ)
    (r : K × K × K → ℂ) (k₁ k₂ k : K) :
    decoupledLimitFlow σ r (k₁, k₂, k) =
      -6 * (σ : ℂ) ^ 4 * (r (k₁, k₂, k) - if k₁ = k₂ ∧ k₂ = k then 1 else 0) := by
  rw [decoupledLimitFlow_def, limitGramMatrix_def]
  simp only [Pi.neg_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul, modifiedLossConjGrad_apply]; ring

/-- Infinite-width Gaussian sample space indexed by hidden node $j \in \mathbb{N}$, bank $p$,
frequency $k$, and real/imaginary coordinate. -/
abbrev GaussianSample (K : Type*) : Type _ := ℕ → ParamIndex → K → Bool → ℝ

/-- Complex scalar assembled from a pair of real coordinates indexed by `Bool`. -/
def entryComplex (ab : Bool → ℝ) : ℂ := ⟨ab false, ab true⟩
@[simp] theorem entryComplex_re (ab : Bool → ℝ) : (entryComplex ab).re = ab false := by rfl
@[simp] theorem entryComplex_im (ab : Bool → ℝ) : (entryComplex ab).im = ab true := by rfl
theorem entryComplex_eq (ab : Bool → ℝ) :
    entryComplex ab = (ab false : ℂ) + (ab true : ℂ) * Complex.I := by apply Complex.ext <;> simp

/-- Half-variance parameter $\sigma^2 / 2 \in \mathbb{R}_{\ge 0}$ for
$\mathcal{CN}(0, \sigma^2)$. -/
noncomputable def halfVar (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2 / 2, by positivity⟩
@[simp] theorem halfVar_coe (σ : ℝ) : ((halfVar σ : ℝ≥0) : ℝ) = σ ^ 2 / 2 := by rfl

/-- Product Gaussian probability measure $\mathcal{N}(0, v)^{\otimes 2}$ on `Bool → ℝ`. -/
noncomputable def entryGaussianMeasure (v : ℝ≥0) : Measure (Bool → ℝ) :=
  Measure.infinitePi (fun _ : Bool => gaussianReal 0 v)
instance instIsProbabilityMeasureEntryGaussianMeasure (v : ℝ≥0) :
    IsProbabilityMeasure (entryGaussianMeasure v) := by dsimp [entryGaussianMeasure]; infer_instance

/-- Product Gaussian probability measure across all frequencies $k \in K$ for one bank. -/
noncomputable def bankGaussianMeasure (K : Type*) (v : ℝ≥0) : Measure (K → Bool → ℝ) :=
  Measure.infinitePi (fun _ : K => entryGaussianMeasure v)
instance instIsProbabilityMeasureBankGaussianMeasure (K : Type*) (v : ℝ≥0) :
    IsProbabilityMeasure (bankGaussianMeasure K v) := by dsimp [bankGaussianMeasure]; infer_instance

/-- Product Gaussian probability measure across banks $\{a, b, c\}$ for one hidden node. -/
noncomputable def nodeGaussianMeasure (K : Type*) (v : ℝ≥0) :
    Measure (ParamIndex → K → Bool → ℝ) :=
  Measure.infinitePi (fun _ : ParamIndex => bankGaussianMeasure K v)
instance instIsProbabilityMeasureNodeGaussianMeasure (K : Type*) (v : ℝ≥0) :
    IsProbabilityMeasure (nodeGaussianMeasure K v) := by dsimp [nodeGaussianMeasure]; infer_instance

/-- Countable-product i.i.d. complex Gaussian initialization measure across hidden nodes
$j \in \mathbb{N}$ with per-entry variance $\sigma^2$. -/
noncomputable def gaussianInitMeasure (K : Type*) (σ : ℝ) : Measure (GaussianSample K) :=
  Measure.infinitePi (fun _ : ℕ => nodeGaussianMeasure K (halfVar σ))
instance instIsProbabilityMeasureGaussianInitMeasure (K : Type*) (σ : ℝ) :
    IsProbabilityMeasure (gaussianInitMeasure K σ) := by dsimp [gaussianInitMeasure]; infer_instance

/-- Width-$q$ random Fourier weight tensor sliced from the first $q$ hidden nodes of $\omega$. -/
def gaussianRawWeight {K : Type*} (ω : GaussianSample K) (q : ℕ) : RawWeight K q :=
  fun p k j => entryComplex (ω j.val p k)
@[simp] theorem gaussianRawWeight_apply {K : Type*} (ω : GaussianSample K) (q : ℕ)
    (p : ParamIndex) (k : K) (j : Fin q) :
    gaussianRawWeight ω q p k j = entryComplex (ω j.val p k) := by rfl

private theorem integral_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {f : α → β}
    {g : β → E} (hmp : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq] at hg ⊢
  exact (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm
private theorem integrable_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : Integrable (fun x => (f x : ℂ)) μ :=
  Complex.ofRealCLM.integrable_comp hf
private theorem integral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf
private theorem measurable_entryComplex : Measurable entryComplex := by
  rw [show entryComplex = _ from funext entryComplex_eq]
  exact ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply false)).add
    ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply true)).mul measurable_const))
private theorem gaussianReal_zero_sq (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) ∧
      ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hmem := memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)
  have hvar := ProbabilityTheory.variance_eq_sub hmem; rw [variance_id_gaussianReal] at hvar
  have hid : ∫ x : ℝ, id x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  change (v : ℝ) = (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) - (∫ x : ℝ, id x ∂gaussianReal 0 v) ^ 2
    at hvar
  exact ⟨hmem.integrable_sq, by rw [hid] at hvar; linarith⟩
private theorem entryComplex_moments (v : ℝ≥0) :
    Integrable entryComplex (entryGaussianMeasure v) ∧
      ∫ ab, entryComplex ab ∂entryGaussianMeasure v = 0 := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by norm_num)).integrable le_rfl
  have hcoord b : Integrable (fun ab : Bool → ℝ => ab b) (entryGaussianMeasure v) :=
    (measurePreserving_eval_infinitePi (μ := fun _ : Bool => gaussianReal 0 v)
      b).integrable_comp_of_integrable hid
  have hint : Integrable entryComplex (entryGaussianMeasure v) := by
    rw [show entryComplex = _ from funext entryComplex_eq]
    exact (integrable_ofReal (hcoord false)).add
      ((integrable_ofReal (hcoord true)).mul_const Complex.I)
  have hval b : ∫ ab : Bool → ℝ, (ab b : ℂ) ∂entryGaussianMeasure v = 0 := by
    rw [integral_ofReal (hcoord b)]
    have h0 := (integral_comp_mp (measurePreserving_eval_infinitePi
      (μ := fun _ : Bool => gaussianReal 0 v) b) hid).trans integral_id_gaussianReal
    dsimp only [Function.eval, id_eq] at h0; dsimp only [entryGaussianMeasure]; simp [h0]
  refine ⟨hint, ?_⟩; simp_rw [entryComplex_eq]
  rw [integral_add (integrable_ofReal (hcoord false))
    ((integrable_ofReal (hcoord true)).mul_const Complex.I),
    integral_mul_const, hval false, hval true]; simp
private theorem entryComplex_mul_star (ab : Bool → ℝ) :
    entryComplex ab * star (entryComplex ab) = (((ab false) ^ 2 + (ab true) ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]; simp [entryComplex_re, entryComplex_im, pow_two]
private theorem entryComplex_mul_star_moments (v : ℝ≥0) :
    Integrable (fun ab => entryComplex ab * star (entryComplex ab)) (entryGaussianMeasure v) ∧
      ∫ ab, entryComplex ab * star (entryComplex ab) ∂entryGaussianMeasure v =
        (2 * (v : ℝ) : ℂ) := by
  rcases gaussianReal_zero_sq v with ⟨hsq0, hsq_int⟩
  have hsq b : Integrable (fun ab : Bool → ℝ => (ab b) ^ 2) (entryGaussianMeasure v) :=
    (measurePreserving_eval_infinitePi (μ := fun _ : Bool => gaussianReal 0 v)
      b).integrable_comp_of_integrable hsq0
  have hint : Integrable (fun ab => entryComplex ab * star (entryComplex ab))
      (entryGaussianMeasure v) := by
    rw [show (fun ab => entryComplex ab * star (entryComplex ab)) =
        fun ab : Bool → ℝ => (((ab false) ^ 2 : ℝ) : ℂ) + (((ab true) ^ 2 : ℝ) : ℂ) by
      funext ab; rw [entryComplex_mul_star, Complex.ofReal_add]]
    exact (integrable_ofReal (hsq false)).add (integrable_ofReal (hsq true))
  have hval b : ∫ ab : Bool → ℝ, (((ab b) ^ 2 : ℝ) : ℂ) ∂entryGaussianMeasure v =
      ((v : ℝ) : ℂ) := by
    rw [integral_ofReal (hsq b)]
    have hv := (integral_comp_mp (measurePreserving_eval_infinitePi
      (μ := fun _ : Bool => gaussianReal 0 v) b) hsq0).trans hsq_int
    dsimp only [Function.eval] at hv; dsimp only [entryGaussianMeasure]; rw [hv]
  refine ⟨hint, ?_⟩; simp_rw [entryComplex_mul_star, Complex.ofReal_add]
  rw [integral_add (integrable_ofReal (hsq false)) (integrable_ofReal (hsq true)),
    hval false, hval true]; ring
private theorem bank_mul_star_moments {K : Type*} [DecidableEq K] (v : ℝ≥0) (k k' : K) :
    Integrable (fun b : K → Bool → ℝ => entryComplex (b k) * star (entryComplex (b k')))
        (bankGaussianMeasure K v) ∧
      ∫ b : K → Bool → ℝ, entryComplex (b k) * star (entryComplex (b k'))
        ∂bankGaussianMeasure K v = if k = k' then (2 * (v : ℝ) : ℂ) else 0 := by
  by_cases hkk : k = k'
  · subst hkk; simp only [ite_true]; rcases entryComplex_mul_star_moments v with ⟨hint, hval⟩
    have hmp := measurePreserving_eval_infinitePi (μ := fun _ : K => entryGaussianMeasure v) k
    exact ⟨hmp.integrable_comp_of_integrable hint, (integral_comp_mp hmp hint).trans hval⟩
  · simp only [hkk, ite_false]; rcases entryComplex_moments v with ⟨hec_int, hec_val⟩
    have hindep := ((iIndepFun_infinitePi (P := fun _ : K => entryGaussianMeasure v)
      (X := fun _ => id) (fun _ => measurable_id)).indepFun hkk).comp
      measurable_entryComplex (continuous_star.measurable.comp measurable_entryComplex)
    have hmp x := measurePreserving_eval_infinitePi (μ := fun _ : K => entryGaussianMeasure v) x
    have hint1 : Integrable (fun b : K → Bool → ℝ => entryComplex (b k))
        (Measure.infinitePi fun _ : K => entryGaussianMeasure v) :=
      (hmp k).integrable_comp_of_integrable hec_int
    have hint2 : Integrable (fun b : K → Bool → ℝ => star (entryComplex (b k')))
        (Measure.infinitePi fun _ : K => entryGaussianMeasure v) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp
        ((hmp k').integrable_comp_of_integrable hec_int)
    refine ⟨hindep.integrable_mul hint1 hint2, ?_⟩
    have hmul := hindep.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable
      hint2.aestronglyMeasurable
    dsimp only [Function.comp_def, id_eq] at hmul; dsimp only [bankGaussianMeasure]
    rw [hmul, (integral_comp_mp (hmp k) hec_int).trans hec_val, zero_mul]

/-- Single-node cross-bank fourth-order product
$z_{p_1 k_1} \overline{z_{p_1 k_1'}} z_{p_2 k_2} \overline{z_{p_2 k_2'}}$. -/
def nodeCrossProd {K : Type*} (p₁ p₂ : ParamIndex) (k₁ k₁' k₂ k₂' : K)
    (x : ParamIndex → K → Bool → ℝ) : ℂ :=
  entryComplex (x p₁ k₁) * star (entryComplex (x p₁ k₁')) *
    (entryComplex (x p₂ k₂) * star (entryComplex (x p₂ k₂')))
@[simp] theorem nodeCrossProd_apply {K : Type*} (p₁ p₂ : ParamIndex) (k₁ k₁' k₂ k₂' : K)
    (x : ParamIndex → K → Bool → ℝ) :
    nodeCrossProd p₁ p₂ k₁ k₁' k₂ k₂' x =
      entryComplex (x p₁ k₁) * star (entryComplex (x p₁ k₁')) *
        (entryComplex (x p₂ k₂) * star (entryComplex (x p₂ k₂'))) := by rfl
private theorem measurable_bank_mul_star {K : Type*} (k k' : K) :
    Measurable (fun b : K → Bool → ℝ => entryComplex (b k) * star (entryComplex (b k'))) :=
  (measurable_entryComplex.comp (measurable_pi_apply k)).mul
    (continuous_star.measurable.comp (measurable_entryComplex.comp (measurable_pi_apply k')))
private theorem nodeCrossProd_moments {K : Type*} [DecidableEq K] {p₁ p₂ : ParamIndex}
    (hp : p₁ ≠ p₂) (σ : ℝ) (k₁ k₁' k₂ k₂' : K) :
    Integrable (nodeCrossProd p₁ p₂ k₁ k₁' k₂ k₂') (nodeGaussianMeasure K (halfVar σ)) ∧
      ∫ x, nodeCrossProd p₁ p₂ k₁ k₁' k₂ k₂' x ∂nodeGaussianMeasure K (halfVar σ) =
        if k₁ = k₁' ∧ k₂ = k₂' then (σ : ℂ) ^ 4 else 0 := by
  let v := halfVar σ
  rcases bank_mul_star_moments (K := K) v k₁ k₁' with ⟨hb1_int, hb1_val⟩
  rcases bank_mul_star_moments (K := K) v k₂ k₂' with ⟨hb2_int, hb2_val⟩
  have hindep := ((iIndepFun_infinitePi (P := fun _ : ParamIndex => bankGaussianMeasure K v)
    (X := fun _ => id) (fun _ => measurable_id)).indepFun hp).comp
    (measurable_bank_mul_star k₁ k₁') (measurable_bank_mul_star k₂ k₂')
  have hmp p := measurePreserving_eval_infinitePi
    (μ := fun _ : ParamIndex => bankGaussianMeasure K v) p
  have hint1 := (hmp p₁).integrable_comp_of_integrable hb1_int
  have hint2 := (hmp p₂).integrable_comp_of_integrable hb2_int
  refine ⟨hindep.integrable_mul hint1 hint2, ?_⟩
  have hmul := hindep.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable
    hint2.aestronglyMeasurable
  dsimp only [Function.comp_def, id_eq] at hmul; simp_rw [nodeCrossProd_apply]
  dsimp only [nodeGaussianMeasure]
  rw [hmul, (integral_comp_mp (hmp p₁) hb1_int).trans hb1_val,
    (integral_comp_mp (hmp p₂) hb2_int).trans hb2_val,
    show (2 * (v : ℝ) : ℂ) = (σ : ℂ) ^ 2 by dsimp [v]; rw [halfVar_coe]; push_cast; ring]
  by_cases h1 : k₁ = k₁' <;> by_cases h2 : k₂ = k₂' <;> simp [h1, h2]; ring

private theorem ae_tendsto_single_cross_moment {K : Type*} [DecidableEq K] (σ : ℝ)
    {p₁ p₂ : ParamIndex} (hp : p₁ ≠ p₂) (k₁ k₁' k₂ k₂' : K) :
    ∀ᵐ ω ∂gaussianInitMeasure K σ, Filter.Tendsto
        (fun q : ℕ => (q : ℂ)⁻¹ * ∑ j : Fin q,
          gaussianRawWeight ω q p₁ k₁ j * star (gaussianRawWeight ω q p₁ k₁' j) *
            (gaussianRawWeight ω q p₂ k₂ j * star (gaussianRawWeight ω q p₂ k₂' j)))
        Filter.atTop (nhds (if k₁ = k₁' ∧ k₂ = k₂' then (σ : ℂ) ^ 4 else 0)) := by
  let P := gaussianInitMeasure K σ; let f := nodeCrossProd p₁ p₂ k₁ k₁' k₂ k₂'
  let X : ℕ → GaussianSample K → ℂ := fun j ω => f (ω j)
  have hf_meas : Measurable f := ((measurable_bank_mul_star k₁ k₁').comp
    (measurable_pi_apply p₁)).mul ((measurable_bank_mul_star k₂ k₂').comp (measurable_pi_apply p₂))
  rcases nodeCrossProd_moments hp σ k₁ k₁' k₂ k₂' with ⟨hf_int, hf_val⟩
  have hmp (j : ℕ) : MeasurePreserving (Function.eval j) P (nodeGaussianMeasure K (halfVar σ)) :=
    measurePreserving_eval_infinitePi (μ := fun _ : ℕ => nodeGaussianMeasure K (halfVar σ)) j
  have hint0 : Integrable (X 0) P := (hmp 0).integrable_comp_of_integrable hf_int
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) := fun _ _ hij =>
    (iIndepFun_infinitePi (P := fun _ : ℕ => nodeGaussianMeasure K (halfVar σ))
      (X := fun _ => f) (fun _ => hf_meas)).indepFun hij
  have hident j : IdentDistrib (X j) (X 0) P P :=
    ⟨(hf_meas.comp (hmp j).measurable).aemeasurable, (hf_meas.comp (hmp 0).measurable).aemeasurable,
      by change Measure.map (f ∘ Function.eval j) P = Measure.map (f ∘ Function.eval 0) P
         rw [← Measure.map_map hf_meas (hmp j).measurable, (hmp j).map_eq,
           ← Measure.map_map hf_meas (hmp 0).measurable, (hmp 0).map_eq]⟩
  filter_upwards [ProbabilityTheory.strong_law_ae X hint0 hindep hident] with ω hω
  rw [(integral_comp_mp (hmp 0) hf_int).trans hf_val] at hω; refine hω.congr fun q => ?_
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Almost-sure infinite-width diagonal convergence of $q^{-1} H(\mathbf{z}_q) = q^{-1} J J^*$
under i.i.d. complex Gaussian weight initialization. -/
theorem ae_tendsto_spCrossGramEntry_gaussianInit {K : Type*} [Fintype K] [DecidableEq K]
    (σ : ℝ) :
    ∀ᵐ ω ∂gaussianInitMeasure K σ, ∀ idx idx' : K × K × K, Filter.Tendsto
        (fun q : ℕ => (q : ℂ)⁻¹ * spCrossGramEntry (gaussianRawWeight ω q) idx idx')
        Filter.atTop (nhds (if idx = idx' then 3 * (σ : ℂ) ^ 4 else 0)) := by
  have hall : ∀ᵐ ω ∂gaussianInitMeasure K σ,
      ∀ (p₁ p₂ : ParamIndex) (k₁ k₁' k₂ k₂' : K), p₁ ≠ p₂ → Filter.Tendsto
          (fun q : ℕ => (q : ℂ)⁻¹ * ∑ j : Fin q,
            gaussianRawWeight ω q p₁ k₁ j * star (gaussianRawWeight ω q p₁ k₁' j) *
              (gaussianRawWeight ω q p₂ k₂ j * star (gaussianRawWeight ω q p₂ k₂' j)))
          Filter.atTop (nhds (if k₁ = k₁' ∧ k₂ = k₂' then (σ : ℂ) ^ 4 else 0)) := by
    rw [Filter.eventually_all]; intro p₁; rw [Filter.eventually_all]; intro p₂
    rw [Filter.eventually_all]; intro k₁; rw [Filter.eventually_all]; intro k₁'
    rw [Filter.eventually_all]; intro k₂; rw [Filter.eventually_all]; intro k₂'
    by_cases hp : p₁ = p₂
    · exact Filter.Eventually.of_forall fun _ hp_ne => False.elim (hp_ne hp)
    · exact (ae_tendsto_single_cross_moment σ hp k₁ k₁' k₂ k₂').mono fun _ h _ => h
  filter_upwards [hall] with ω hω idx idx'
  exact tendsto_spCrossGramEntry_div_ord id (gaussianRawWeight ω) σ
    (fun p₁ p₂ hp k₁ k₁' k₂ k₂' => hω p₁ p₂ k₁ k₁' k₂ k₂' hp) idx idx'

/-- Almost surely under i.i.d. complex Gaussian initialization, the width-normalized sum-potential
velocity $-q^{-1} (J J^*) \overline{\nabla_{\mathbf{r}} \tilde{\ell}}$ converges coordinatewise as
$q \to \infty$ to `decoupledLimitFlow σ r`. -/
theorem ae_tendsto_mpPotentialFlow_gaussianInit {K : Type*} [Fintype K] [DecidableEq K]
    (σ : ℝ) :
    ∀ᵐ ω ∂gaussianInitMeasure K σ, ∀ (r : K × K × K → ℂ) (idx : K × K × K), Filter.Tendsto
        (fun q : ℕ =>
          (-(q : ℂ)⁻¹ •
            ((spCrossJacobian (gaussianRawWeight ω q) *
              (spCrossJacobian (gaussianRawWeight ω q)).conjTranspose).mulVec
              (modifiedLossConjGrad r))) idx)
        Filter.atTop (nhds (decoupledLimitFlow σ r idx)) := by
  filter_upwards [ae_tendsto_spCrossGramEntry_gaussianInit (K := K) σ] with ω hω r idx
  have hneg := (tendsto_finsetSum Finset.univ fun idx' _ =>
    (hω idx idx').mul_const (modifiedLossConjGrad r idx')).neg
  have hlim : -(∑ idx' : K × K × K,
      (if idx = idx' then 3 * (σ : ℂ) ^ 4 else 0) * modifiedLossConjGrad r idx') =
      decoupledLimitFlow σ r idx := by
    rw [Finset.sum_eq_single idx _ (fun h => False.elim (h (Finset.mem_univ idx)))]
    · rcases idx with ⟨k₁, k₂, k⟩
      simp only [ite_true, decoupledLimitFlow_apply, modifiedLossConjGrad_apply]; ring
    · intro idx' _ hne; simp [Ne.symm hne]
  rw [hlim] at hneg; refine hneg.congr fun q => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun idx' _ => by rw [spCrossJacobian_mul_conjTranspose]; ring

/-- Existence of a concrete sequence of width-$q$ raw weight tensors realizing the asymptotic
diagonal Gram limit $q^{-1} H(\mathbf{z}_q) \to 3 \sigma^4 I$. -/
theorem exists_gaussian_seq_tendsto_spCrossGramEntry {K : Type*} [Fintype K] [DecidableEq K]
    (σ : ℝ) :
    ∃ z : ∀ q : ℕ, RawWeight K q, ∀ idx idx' : K × K × K,
      Filter.Tendsto (fun q : ℕ => (q : ℂ)⁻¹ * spCrossGramEntry (z q) idx idx')
        Filter.atTop (nhds (if idx = idx' then 3 * (σ : ℂ) ^ 4 else 0)) := by
  rcases (ae_tendsto_spCrossGramEntry_gaussianInit (K := K) σ).exists with ⟨ω, hω⟩
  exact ⟨gaussianRawWeight ω, hω⟩

end Papers.arxiv_2410_01779
