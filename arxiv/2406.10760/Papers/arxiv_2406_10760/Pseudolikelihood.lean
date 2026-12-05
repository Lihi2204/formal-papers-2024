module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10760.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Pseudolikelihood Calculus, Strict Concavity, and Continuous-Sphere Degeneracy

Exact conditional-product, derivative, Hessian-determinant, variational, strict-concavity, and
continuous-sphere identities for the spin-glass pseudolikelihood (`arXiv:2406.10760`, Section 1.2
and Remark 1.6):

- Exact single-site conditional Gibbs law `spinGlassCondSingletonProb_eq` and
  product-of-conditionals identity `pseudolikelihood_eq_sum_log_condProb` (`eq:likeli`).
- Determinant identity `det_negHessian_eq` (`eq:det-hess`), empirical mean-deviation and variational
  representations `unweightedTN_eq_two_div_sum_sq_sub_mean` and `unweightedTN_eq_two_div_inf_sq`
  (`eq:inf_representation`).
- Directional and partial derivatives of the pseudolikelihood and score functions
  (`hasDerivAt_pseudolikelihood_line`, `hasDerivAt_pseudolikelihood_beta`,
  `hasDerivAt_pseudolikelihood_field`, `hasDerivAt_score_line`).
- Quadratic-form lower bound `negHessian_quad_ge_det_div_trace` (`eq:mineig_bd1`), strict concavity
  `strictConcaveOn_pseudolikelihood_of_tildeTN_pos`, and equivalence between `IsMPLE` and global
  maximization `isMPLE_iff_isMaxOn_of_tildeTN_pos`.
- Continuous-sphere degeneracy `continuousSphere_exists_detTildeTN_eq_zero` (Remark 1.6,
  lines 386–396): whenever $J$ is nonsingular on a nonempty finite vertex set $V$, there exists
  $\sigma^* \in \mathbb{R}^V$ with $\sum_i (\sigma^*_i)^2 = |V|$ such that $J \sigma^*$ is constant
  and $\widetilde{T}_V(\beta, h; J\sigma^*) = 0$.

## Main declarations

- `Papers.arxiv_2406_10760.spinGlassCondSingletonProb_eq`,
  `Papers.arxiv_2406_10760.pseudolikelihood_eq_sum_log_condProb`
- `Papers.arxiv_2406_10760.det_negHessian_eq`,
  `Papers.arxiv_2406_10760.unweightedTN_eq_two_div_sum_sq_sub_mean`,
  `Papers.arxiv_2406_10760.unweightedTN_eq_two_div_inf_sq`
- `Papers.arxiv_2406_10760.hasDerivAt_pseudolikelihood_line`,
  `Papers.arxiv_2406_10760.hasDerivAt_pseudolikelihood_beta`,
  `Papers.arxiv_2406_10760.hasDerivAt_pseudolikelihood_field`,
  `Papers.arxiv_2406_10760.hasDerivAt_score_line`
- `Papers.arxiv_2406_10760.negHessian_quad_eq_sum_sq`,
  `Papers.arxiv_2406_10760.negHessian_quad_ge_det_div_trace`,
  `Papers.arxiv_2406_10760.tildeTN_pos_iff_exists_localField_ne`,
  `Papers.arxiv_2406_10760.strictConcaveOn_pseudolikelihood_of_tildeTN_pos`,
  `Papers.arxiv_2406_10760.isMPLE_iff_isMaxOn_of_tildeTN_pos`
- `Papers.arxiv_2406_10760.continuousSphere_exists_detTildeTN_eq_zero`

## Source correspondence

In `main.tex` (`arXiv:2406.10760`):
- Section 1.2 (`\label{eq:likeli}`, lines 121–156), Section 1.4 (`\label{eq:inf_representation}`,
  line 467), and Section 2.3 (`\label{eq:mineig_bd1}`, line 1153): all pseudolikelihood calculus
  and concavity identities.
- Section 1.3 Remark (lines 386–396): `continuousSphere_exists_detTildeTN_eq_zero`.

## Formalization Notes

See `Papers/arxiv_2406_10760/Defs.lean` and `README.md#formalization-notes` for the $-N \log 2$
normalization in `eq:likeli`. In Remark (line 389), the normalization constant on the sphere
$S_N = \{\sigma \in \mathbb{R}^N : \|\sigma\|_2^2 = N\}$ is written $\gamma := N^{-1/2} \|J^{-1}
\mathbf{1}\|_2$, whereas attaining $\|\gamma J^{-1} \mathbf{1}\|_2^2 = N$ requires
$\gamma := \sqrt{N} / \|J^{-1} \mathbf{1}\|_2$; we use the exact sphere scaling
$\gamma = \sqrt{|V|} / \|J^{-1} \mathbf{1}\|_2$ in `continuousSphere_exists_detTildeTN_eq_zero`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_10760

section PseudolikelihoodCalculus

variable {V : Type*} [Fintype V]

/-- Exact logistic/cosh formula for the single-site conditional Gibbs probability when $J$ is
symmetric with vanishing diagonal:
$P_{\beta, h}(\tau_i = \sigma_i \mid \tau_{j \ne i} = \sigma_{j \ne i}) =
\frac{\exp(s(\sigma_i)(\beta m_i(\sigma) + h))}{2 \cosh(\beta m_i(\sigma) + h)}$. -/
theorem spinGlassCondSingletonProb_eq [DecidableEq V] {J : Matrix V V ℝ} (hJsymm : J.IsSymm)
    (hJdiag : ∀ k, J k k = 0) (β h : ℝ) (σ : V → Bool) (i : V) :
    spinGlassCondSingletonProb J β h σ i =
      Real.exp (isingSpin (σ i) * (β * localField J σ i + h)) /
        (2 * Real.cosh (β * localField J σ i + h)) := by
  let E_rest : ℝ :=
    (β / 2) * (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
      J a b * isingSpin (σ a) * isingSpin (σ b)) +
      h * ∑ a ∈ Finset.univ.erase i, isingSpin (σ a)
  have hexp_decomp : ∀ b : Bool,
      (β / 2) * (∑ a : V, ∑ c : V, J a c * isingSpin (Function.update σ i b a) *
          isingSpin (Function.update σ i b c)) +
        h * ∑ a : V, isingSpin (Function.update σ i b a) =
      E_rest + isingSpin b * (β * localField J σ i + h) := by
    intro b
    set σ' := Function.update σ i b
    have hlin : (∑ a : V, isingSpin (σ' a)) =
        isingSpin b + ∑ a ∈ Finset.univ.erase i, isingSpin (σ a) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [σ']
      · exact Finset.sum_congr rfl fun a ha ↦ by
          simp [σ', Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    have hquad : (∑ a : V, ∑ c : V, J a c * isingSpin (σ' a) * isingSpin (σ' c)) =
        2 * isingSpin b * localField J σ i +
          ∑ a ∈ Finset.univ.erase i, ∑ c ∈ Finset.univ.erase i,
            J a c * isingSpin (σ a) * isingSpin (σ c) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrow_i : (∑ c : V, J i c * isingSpin (σ' i) * isingSpin (σ' c)) =
          isingSpin b * localField J σ i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : J i i * isingSpin (σ' i) * isingSpin (σ' i) = 0 := by simp [hJdiag i]
        have hmi : localField J σ i = ∑ c ∈ Finset.univ.erase i, J i c * isingSpin (σ c) := by
          rw [localField_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp [hJdiag i]
        rw [hdiag, zero_add, hmi, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c hc ↦ by
          simp only [σ', Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hc)]
          ring
      have hrest_rows : (∑ a ∈ Finset.univ.erase i, ∑ c : V,
            J a c * isingSpin (σ' a) * isingSpin (σ' c)) =
          isingSpin b * localField J σ i +
            ∑ a ∈ Finset.univ.erase i, ∑ c ∈ Finset.univ.erase i,
              J a c * isingSpin (σ a) * isingSpin (σ c) := by
        have hsplit : ∀ a ∈ Finset.univ.erase i,
            (∑ c : V, J a c * isingSpin (σ' a) * isingSpin (σ' c)) =
              J i a * isingSpin (σ a) * isingSpin b +
                ∑ c ∈ Finset.univ.erase i, J a c * isingSpin (σ a) * isingSpin (σ c) := by
          intro a ha
          have hne : a ≠ i := Finset.ne_of_mem_erase ha
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          congr 1
          · simp [σ', Function.update_self, Function.update_of_ne hne, hJsymm.apply a i]
          · exact Finset.sum_congr rfl fun c hc ↦ by
              simp [σ', Function.update_of_ne hne,
                Function.update_of_ne (Finset.ne_of_mem_erase hc)]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1
        have hmi : localField J σ i = ∑ a ∈ Finset.univ.erase i, J i a * isingSpin (σ a) := by
          rw [localField_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp [hJdiag i]
        rw [hmi, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hrow_i, hrest_rows]
      ring
    rw [hquad, hlin]
    dsimp only [E_rest]
    ring
  rw [spinGlassCondSingletonProb_def]
  have hσ_eq : {σ} = ({Function.update σ i (σ i)} : Set (V → Bool)) := by
    rw [Function.update_eq_self]
  rw [hσ_eq, spinGlassGibbsMeasure_real_singleton, spinGlassGibbsMeasure_real_singleton,
    spinGlassGibbsMeasure_real_singleton, hexp_decomp (σ i), hexp_decomp true, hexp_decomp false]
  have hZne : spinGlassPartition J β h ≠ 0 := (spinGlassPartition_pos J β h).ne'
  have hEpos : 0 < Real.exp E_rest := Real.exp_pos E_rest
  set u := β * localField J σ i + h
  have hcosh : Real.exp u + Real.exp (-u) = 2 * Real.cosh u := by
    rw [Real.cosh_eq]; ring
  simp only [isingSpin_true, isingSpin_false, Real.exp_add, one_mul, neg_mul]
  have hden : Real.exp E_rest * Real.exp u / spinGlassPartition J β h +
      Real.exp E_rest * Real.exp (-u) / spinGlassPartition J β h =
      Real.exp E_rest * (2 * Real.cosh u) / spinGlassPartition J β h := by
    rw [← add_div, ← mul_add, hcosh]
  rw [hden, div_div_div_cancel_right₀ hZne, mul_div_mul_left _ _ hEpos.ne']

/-- Strictly positive single-site conditional Gibbs probability under symmetric zero-diagonal $J$.
-/
theorem spinGlassCondSingletonProb_pos [DecidableEq V] {J : Matrix V V ℝ} (hJsymm : J.IsSymm)
    (hJdiag : ∀ k, J k k = 0) (β h : ℝ) (σ : V → Bool) (i : V) :
    0 < spinGlassCondSingletonProb J β h σ i := by
  rw [spinGlassCondSingletonProb_eq hJsymm hJdiag]
  exact div_pos (Real.exp_pos _) (mul_pos two_pos (Real.cosh_pos _))

/-- Exact product-of-conditionals identity (`eq:likeli`, line 121): when $J$ is symmetric with zero
diagonal, $L(\beta, h \mid \sigma) = \log \prod_{i \in V} P_{\beta, h}(\sigma_i \mid
\sigma_{j \ne i})$. -/
theorem pseudolikelihood_eq_sum_log_condProb [DecidableEq V] {J : Matrix V V ℝ}
    (hJsymm : J.IsSymm) (hJdiag : ∀ k, J k k = 0) (σ : V → Bool) (β h : ℝ) :
    pseudolikelihood J σ β h =
      Real.log (∏ i : V, spinGlassCondSingletonProb J β h σ i) := by
  rw [Real.log_prod fun i _ ↦ (spinGlassCondSingletonProb_pos hJsymm hJdiag β h σ i).ne',
    pseudolikelihood_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spinGlassCondSingletonProb_eq hJsymm hJdiag,
    Real.log_div (Real.exp_pos _).ne' (mul_pos two_pos (Real.cosh_pos _)).ne',
    Real.log_exp, Real.log_mul two_pos.ne' (Real.cosh_pos _).ne']
  ring

/-- Determinant identity $\det H(\beta, h \mid \sigma) = \frac{|V|^2}{2} \widetilde{T}_V(\beta, h
\mid \sigma)$ (`eq:det-hess`, lines 144–148). -/
theorem det_negHessian_eq (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    (negHessian J σ β h).det = ((Fintype.card V : ℝ) ^ 2 / 2) * tildeTN J σ β h := by
  have hlagrange :
      (∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i) * (∑ j : V, sechSq J σ β h j) -
        (∑ i : V, localField J σ i * sechSq J σ β h i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 := by
    have h1 : (∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i) * (∑ j : V, sechSq J σ β h j) =
        ∑ i : V, ∑ j : V, sechSq J σ β h i * sechSq J σ β h j * localField J σ i ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i) * (∑ j : V, sechSq J σ β h j) =
        ∑ i : V, ∑ j : V, sechSq J σ β h i * sechSq J σ β h j * localField J σ j ^ 2 := by
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (∑ i : V, localField J σ i * sechSq J σ β h i) ^ 2 =
        ∑ i : V, ∑ j : V,
          sechSq J σ β h i * sechSq J σ β h j * (localField J σ i * localField J σ j) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum : (∑ i : V, ∑ j : V,
          sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2) =
        (∑ i : V, ∑ j : V, sechSq J σ β h i * sechSq J σ β h j * localField J σ i ^ 2) +
          (∑ i : V, ∑ j : V, sechSq J σ β h i * sechSq J σ β h j * localField J σ j ^ 2) -
          2 * ∑ i : V, ∑ j : V,
            sechSq J σ β h i * sechSq J σ β h j * (localField J σ i * localField J σ j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, ← h1, ← h2, ← h3]
    ring
  rw [Matrix.det_fin_two, negHessian_zero_zero, negHessian_zero_one, negHessian_one_zero,
    negHessian_one_one, ← sq, hlagrange, tildeTN_def]
  cases isEmpty_or_nonempty V
  · simp
  · have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hN]

/-- Empirical mean-deviation identity $T_V(\sigma) = \frac{2}{|V|} \sum_{i \in V}
(m_i(\sigma) - \bar{m}(\sigma))^2$ (Section 1.2, line 152) on nonempty $V$. -/
theorem unweightedTN_eq_two_div_sum_sq_sub_mean [Nonempty V] (J : Matrix V V ℝ) (σ : V → Bool) :
    unweightedTN J σ =
      (2 / (Fintype.card V : ℝ)) * ∑ i : V, (localField J σ i - localFieldMean J σ) ^ 2 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set N : ℝ := (Fintype.card V : ℝ)
  set m := localField J σ
  set mbar := localFieldMean J σ
  have hsum_m : (∑ i : V, m i) = N * mbar := by
    simp only [mbar, localFieldMean_def, m, N]; field_simp [hN]
  have hrhs : (∑ i : V, (m i - mbar) ^ 2) = (∑ i : V, m i ^ 2) - N * mbar ^ 2 := by
    have hterm : ∀ i : V, (m i - mbar) ^ 2 = m i ^ 2 - 2 * mbar * m i + mbar ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_m]
    dsimp only [N]; ring
  have hlhs : (∑ i : V, ∑ j : V, (m i - m j) ^ 2) =
      2 * N * (∑ i : V, m i ^ 2) - 2 * (N * mbar) ^ 2 := by
    have h1 : (∑ i : V, ∑ j : V, m i ^ 2) = N * ∑ i : V, m i ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, N]
    have h2 : (∑ i : V, ∑ j : V, m j ^ 2) = N * ∑ i : V, m i ^ 2 := by
      rw [Finset.sum_comm]; exact h1
    have h3 : (∑ i : V, ∑ j : V, 2 * m i * m j) = 2 * (N * mbar) ^ 2 := by
      have hexp : (∑ i : V, ∑ j : V, 2 * m i * m j) = 2 * (∑ i : V, m i) * (∑ j : V, m j) := by
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp, hsum_m]; ring
    have hsplit : (∑ i : V, ∑ j : V, (m i - m j) ^ 2) =
        (∑ i : V, ∑ j : V, m i ^ 2) + (∑ i : V, ∑ j : V, m j ^ 2) -
          ∑ i : V, ∑ j : V, 2 * m i * m j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, h1, h2, h3]; ring
  rw [unweightedTN_def]
  change (1 / N ^ 2) * (∑ i : V, ∑ j : V, (m i - m j) ^ 2) =
    (2 / N) * ∑ i : V, (m i - mbar) ^ 2
  rw [hlhs, hrhs]
  field_simp [hN]

/-- Variational identity $T_V(\sigma) = \frac{2}{|V|} \inf_{\gamma \in \mathbb{R}}
\sum_{i \in V} (m_i(\sigma) - \gamma)^2$ (`eq:inf_representation`, line 467) on nonempty $V$. -/
theorem unweightedTN_eq_two_div_inf_sq [Nonempty V] (J : Matrix V V ℝ) (σ : V → Bool) :
    unweightedTN J σ =
      (2 / (Fintype.card V : ℝ)) *
        sInf ((fun γ : ℝ ↦ ∑ i : V, (localField J σ i - γ) ^ 2) '' Set.univ) := by
  rw [unweightedTN_eq_two_div_sum_sq_sub_mean]
  congr 1
  set m := localField J σ
  set mbar := localFieldMean J σ
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_zero : (∑ i : V, (m i - mbar)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [mbar, localFieldMean_def, m]
    field_simp [hN]
    ring
  have hquad : ∀ γ : ℝ, (∑ i : V, (m i - γ) ^ 2) =
      (∑ i : V, (m i - mbar) ^ 2) + (Fintype.card V : ℝ) * (mbar - γ) ^ 2 := by
    intro γ
    have hpt : ∀ i : V, (m i - γ) ^ 2 =
        (m i - mbar) ^ 2 + 2 * (mbar - γ) * (m i - mbar) + (mbar - γ) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨mbar, Set.mem_univ mbar, rfl⟩⟩ ?_
    rintro _ ⟨γ, -, rfl⟩
    dsimp only
    rw [hquad γ]
    nlinarith [sq_nonneg (mbar - γ), (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)]
  · exact csInf_le ⟨0, by rintro _ ⟨γ, -, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
      ⟨mbar, Set.mem_univ mbar, rfl⟩

/-- First directional derivative of $L(\beta, h \mid \sigma)$ along $(\beta + t u, h + t v)$:
$\frac{d}{dt} L(\beta + t u, h + t v \mid \sigma)\big|_{t} =
u \cdot S(\beta + t u, h + t v \mid \sigma) + v \cdot Q(\beta + t u, h + t v \mid \sigma)$. -/
theorem hasDerivAt_pseudolikelihood_line (J : Matrix V V ℝ) (σ : V → Bool)
    (β h u v t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ pseudolikelihood J σ (β + s * u) (h + s * v))
      (u * scoreBeta J σ (β + t * u) (h + t * v) +
        v * scoreField J σ (β + t * u) (h + t * v)) t := by
  have hlogcosh : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ Real.log (Real.cosh z)) (Real.tanh x) x := by
    intro x
    refine ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
  have hterm : ∀ i : V,
      HasDerivAt
        (fun s : ℝ ↦
          isingSpin (σ i) * ((β + s * u) * localField J σ i + (h + s * v)) -
            Real.log (Real.cosh ((β + s * u) * localField J σ i + (h + s * v))) - Real.log 2)
        ((u * localField J σ i + v) *
          (isingSpin (σ i) - Real.tanh ((β + t * u) * localField J σ i + (h + t * v)))) t := by
    intro i
    have hlin : HasDerivAt
        (fun s : ℝ ↦ (β + s * u) * localField J σ i + (h + s * v))
        (u * localField J σ i + v) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ β + s * u) u t := by
        simpa using ((hasDerivAt_id t).mul_const u).const_add β
      have h2 : HasDerivAt (fun s : ℝ ↦ h + s * v) v t := by
        simpa using ((hasDerivAt_id t).mul_const v).const_add h
      exact (h1.mul_const (localField J σ i)).add h2
    have h1 := hlin.const_mul (isingSpin (σ i))
    have h2 := (hlogcosh ((β + t * u) * localField J σ i + (h + t * v))).comp t hlin
    refine ((h1.sub h2).sub_const (Real.log 2)).congr_deriv ?_
    ring
  have hfun : (fun s : ℝ ↦ pseudolikelihood J σ (β + s * u) (h + s * v)) =
      fun s ↦ ∑ i : V, (isingSpin (σ i) * ((β + s * u) * localField J σ i + (h + s * v)) -
        Real.log (Real.cosh ((β + s * u) * localField J σ i + (h + s * v))) - Real.log 2) := by
    ext s; exact pseudolikelihood_def J σ (β + s * u) (h + s * v)
  rw [hfun]
  refine (HasDerivAt.fun_sum fun i _ ↦ hterm i).congr_deriv ?_
  simp only [scoreBeta_def, scoreField_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Partial derivative with respect to $\beta$ (`eq:score`):
$\frac{\partial}{\partial \beta} L(\beta, h \mid \sigma) = S(\beta, h \mid \sigma)$. -/
theorem hasDerivAt_pseudolikelihood_beta (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    HasDerivAt (fun b : ℝ ↦ pseudolikelihood J σ b h) (scoreBeta J σ β h) β := by
  have hd := hasDerivAt_pseudolikelihood_line J σ 0 h 1 0 β
  simpa using hd

/-- Partial derivative with respect to $h$ (`eq:score2`):
$\frac{\partial}{\partial h} L(\beta, h \mid \sigma) = Q(\beta, h \mid \sigma)$. -/
theorem hasDerivAt_pseudolikelihood_field (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    HasDerivAt (fun x : ℝ ↦ pseudolikelihood J σ β x) (scoreField J σ β h) h := by
  have hd := hasDerivAt_pseudolikelihood_line J σ β 0 0 1 h
  simpa using hd

/-- Directional derivative of the score linear combination $(u \cdot S + v \cdot Q)$ along
$(\beta + s u, h + s v)$ equals the negative quadratic form
$-(u, v) H(\beta + t u, h + t v \mid \sigma) (u, v)^T$. -/
theorem hasDerivAt_score_line (J : Matrix V V ℝ) (σ : V → Bool)
    (β h u v t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ u * scoreBeta J σ (β + s * u) (h + s * v) +
        v * scoreField J σ (β + s * u) (h + s * v))
      (-(u ^ 2 * negHessian J σ (β + t * u) (h + t * v) 0 0 +
          2 * u * v * negHessian J σ (β + t * u) (h + t * v) 0 1 +
          v ^ 2 * negHessian J σ (β + t * u) (h + t * v) 1 1)) t := by
  have htanh : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
    intro x
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hfun : Real.tanh = fun z ↦ Real.sinh z / Real.cosh z :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc).congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq x
    rw [inv_pow]
    field_simp [hc]
    linarith
  have hcomb : (fun s : ℝ ↦ u * scoreBeta J σ (β + s * u) (h + s * v) +
        v * scoreField J σ (β + s * u) (h + s * v)) =
      fun s ↦ ∑ i : V, (u * localField J σ i + v) *
        (isingSpin (σ i) - Real.tanh ((β + s * u) * localField J σ i + (h + s * v))) := by
    ext s
    simp only [scoreBeta_def, scoreField_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomb]
  have hterm : ∀ i : V,
      HasDerivAt
        (fun s : ℝ ↦ (u * localField J σ i + v) *
          (isingSpin (σ i) - Real.tanh ((β + s * u) * localField J σ i + (h + s * v))))
        (-((u * localField J σ i + v) ^ 2 *
          sechSq J σ (β + t * u) (h + t * v) i)) t := by
    intro i
    have hlin : HasDerivAt
        (fun s : ℝ ↦ (β + s * u) * localField J σ i + (h + s * v))
        (u * localField J σ i + v) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ β + s * u) u t := by
        simpa using ((hasDerivAt_id t).mul_const u).const_add β
      have h2 : HasDerivAt (fun s : ℝ ↦ h + s * v) v t := by
        simpa using ((hasDerivAt_id t).mul_const v).const_add h
      exact (h1.mul_const (localField J σ i)).add h2
    have hth := (htanh ((β + t * u) * localField J σ i + (h + t * v))).comp t hlin
    refine (((hasDerivAt_const t (isingSpin (σ i))).sub hth).const_mul
      (u * localField J σ i + v)).congr_deriv ?_
    rw [sechSq_apply]
    ring
  refine (HasDerivAt.fun_sum fun i _ ↦ hterm i).congr_deriv ?_
  rw [negHessian_zero_zero, negHessian_zero_one, negHessian_one_one, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact quadratic-form identity for `negHessian`:
$u^2 H_{00} + 2 u v H_{01} + v^2 H_{11} = \sum_{i \in V} \theta_i (u m_i(\sigma) + v)^2 \ge 0$. -/
theorem negHessian_quad_eq_sum_sq (J : Matrix V V ℝ) (σ : V → Bool) (β h u v : ℝ) :
    u ^ 2 * negHessian J σ β h 0 0 +
      2 * u * v * negHessian J σ β h 0 1 +
      v ^ 2 * negHessian J σ β h 1 1 =
      ∑ i : V, sechSq J σ β h i * (u * localField J σ i + v) ^ 2 := by
  simp only [negHessian_zero_zero, negHessian_zero_one, negHessian_one_one, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Lower bound on the quadratic form of the $2 \times 2$ positive-semidefinite matrix
$H(\beta, h \mid \sigma)$ (`eq:mineig_bd1`, line 1153):
for every $(u, v) \in \mathbb{R}^2$,
$u^2 H_{00} + 2 u v H_{01} + v^2 H_{11} \ge \frac{\det H}{\mathrm{Tr}\,H} (u^2 + v^2)$
on every nonempty $V$. -/
theorem negHessian_quad_ge_det_div_trace [Nonempty V] (J : Matrix V V ℝ) (σ : V → Bool)
    (β h u v : ℝ) :
    ((negHessian J σ β h).det / Matrix.trace (negHessian J σ β h)) * (u ^ 2 + v ^ 2) ≤
      u ^ 2 * negHessian J σ β h 0 0 +
        2 * u * v * negHessian J σ β h 0 1 +
        v ^ 2 * negHessian J σ β h 1 1 := by
  set a := negHessian J σ β h 0 0
  set b := negHessian J σ β h 0 1
  set d := negHessian J σ β h 1 1
  have ha : 0 ≤ a := by
    rw [show a = ∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i from negHessian_zero_zero ..]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sechSq_pos J σ β h i).le
  have hd : 0 < d := by
    rw [show d = ∑ i : V, sechSq J σ β h i from negHessian_one_one ..]
    exact Finset.sum_pos (fun i _ ↦ sechSq_pos J σ β h i) Finset.univ_nonempty
  have htr_eq : Matrix.trace (negHessian J σ β h) = a + d := by
    simp [Matrix.trace_fin_two, a, d]
  have htr_pos : 0 < a + d := by linarith
  have hdet_eq : (negHessian J σ β h).det = a * d - b ^ 2 := by
    simp [Matrix.det_fin_two, a, b, d, sq]
  rw [htr_eq, hdet_eq, div_mul_eq_mul_div, div_le_iff₀ htr_pos]
  have hid : (a + d) * (u ^ 2 * a + 2 * u * v * b + v ^ 2 * d) -
      (a * d - b ^ 2) * (u ^ 2 + v ^ 2) =
      (a * u + b * v) ^ 2 + (b * u + d * v) ^ 2 := by ring
  nlinarith [sq_nonneg (a * u + b * v), sq_nonneg (b * u + d * v)]

/-- Nondegenerate local-field dispersion characterization: $\widetilde{T}_V(\beta_0, h_0 \mid
\sigma) > 0$ holds if and only if there exist $i, j \in V$ with $m_i(\sigma) \ne m_j(\sigma)$
(independent of $(\beta_0, h_0)$ because $\theta_i > 0$ everywhere). -/
theorem tildeTN_pos_iff_exists_localField_ne (J : Matrix V V ℝ) (σ : V → Bool) (β h : ℝ) :
    0 < tildeTN J σ β h ↔ ∃ i j : V, localField J σ i ≠ localField J σ j := by
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hzero : tildeTN J σ β h = 0 := by
      rw [tildeTN_def]
      have hsum0 : (∑ i : V, ∑ j : V,
          sechSq J σ β h i * sechSq J σ β h j *
            (localField J σ i - localField J σ j) ^ 2) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hall i j]; ring
      rw [hsum0, mul_zero]
    linarith
  · rintro ⟨i₀, j₀, hne⟩
    have : Nonempty V := ⟨i₀⟩
    have hcard_pos : 0 < (Fintype.card V : ℝ) ^ 2 :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
    rw [tildeTN_def]
    refine mul_pos (one_div_pos.mpr hcard_pos) ?_
    have hterm_pos : 0 < sechSq J σ β h i₀ * sechSq J σ β h j₀ *
        (localField J σ i₀ - localField J σ j₀) ^ 2 :=
      mul_pos (mul_pos (sechSq_pos J σ β h i₀) (sechSq_pos J σ β h j₀))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hrow_le : sechSq J σ β h i₀ * sechSq J σ β h j₀ *
          (localField J σ i₀ - localField J σ j₀) ^ 2 ≤
        ∑ j : V, sechSq J σ β h i₀ * sechSq J σ β h j *
          (localField J σ i₀ - localField J σ j) ^ 2 :=
      Finset.single_le_sum
        (f := fun j : V ↦ sechSq J σ β h i₀ * sechSq J σ β h j *
          (localField J σ i₀ - localField J σ j) ^ 2)
        (fun j _ ↦ mul_nonneg (mul_nonneg (sechSq_pos J σ β h i₀).le (sechSq_pos J σ β h j).le)
          (sq_nonneg _))
        (Finset.mem_univ j₀)
    have hcol_le : (∑ j : V, sechSq J σ β h i₀ * sechSq J σ β h j *
          (localField J σ i₀ - localField J σ j) ^ 2) ≤
        ∑ i : V, ∑ j : V, sechSq J σ β h i * sechSq J σ β h j *
          (localField J σ i - localField J σ j) ^ 2 :=
      Finset.single_le_sum
        (f := fun i : V ↦ ∑ j : V, sechSq J σ β h i * sechSq J σ β h j *
          (localField J σ i - localField J σ j) ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (sechSq_pos J σ β h i).le (sechSq_pos J σ β h j).le) (sq_nonneg _))
        (Finset.mem_univ i₀)
    linarith

/-- Strict concavity of $(\beta, h) \mapsto L(\beta, h \mid \sigma)$ on $\mathbb{R}^2$ whenever
$\widetilde{T}_V(\beta_0, h_0 \mid \sigma) > 0$ for some $(\beta_0, h_0) \in \mathbb{R}^2$. -/
theorem strictConcaveOn_pseudolikelihood_of_tildeTN_pos {J : Matrix V V ℝ} {σ : V → Bool}
    {β₀ h₀ : ℝ} (hT : 0 < tildeTN J σ β₀ h₀) :
    StrictConcaveOn ℝ Set.univ (fun p : ℝ × ℝ ↦ pseudolikelihood J σ p.1 p.2) := by
  obtain ⟨i₀, j₀, hne⟩ := (tildeTN_pos_iff_exists_localField_ne J σ β₀ h₀).mp hT
  have : Nonempty V := ⟨i₀⟩
  rw [← neg_strictConvexOn_iff]
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  set u := q.1 - p.1
  set v := q.2 - p.2
  have huv : u ^ 2 + v ^ 2 > 0 := by
    by_contra hle
    have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    apply hpq
    ext
    · dsimp [u] at hu0; linarith
    · dsimp [v] at hv0; linarith
  let φ : ℝ → ℝ := fun t ↦ -pseudolikelihood J σ (p.1 + t * u) (p.2 + t * v)
  have hd1 : ∀ t : ℝ, HasDerivAt φ
      (-(u * scoreBeta J σ (p.1 + t * u) (p.2 + t * v) +
          v * scoreField J σ (p.1 + t * u) (p.2 + t * v))) t :=
    fun t ↦ (hasDerivAt_pseudolikelihood_line J σ p.1 p.2 u v t).neg
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv φ)
      (u ^ 2 * negHessian J σ (p.1 + t * u) (p.2 + t * v) 0 0 +
        2 * u * v * negHessian J σ (p.1 + t * u) (p.2 + t * v) 0 1 +
        v ^ 2 * negHessian J σ (p.1 + t * u) (p.2 + t * v) 1 1) t := by
    intro t
    have hfun_eq : deriv φ =
        fun s : ℝ ↦ -(u * scoreBeta J σ (p.1 + s * u) (p.2 + s * v) +
          v * scoreField J σ (p.1 + s * u) (p.2 + s * v)) :=
      funext fun s ↦ (hd1 s).deriv
    rw [hfun_eq]
    exact ((hasDerivAt_score_line J σ p.1 p.2 u v t).neg).congr_deriv (neg_neg _)
  have hstrict : StrictConvexOn ℝ Set.univ φ := by
    refine strictConvexOn_univ_of_deriv2_pos
      (Differentiable.continuous fun t ↦ (hd1 t).differentiableAt) fun t ↦ ?_
    change 0 < deriv (deriv φ) t
    rw [(hd2 t).deriv]
    have hT_t : 0 < tildeTN J σ (p.1 + t * u) (p.2 + t * v) :=
      (tildeTN_pos_iff_exists_localField_ne J σ _ _).mpr ⟨i₀, j₀, hne⟩
    have hdet_pos : 0 < (negHessian J σ (p.1 + t * u) (p.2 + t * v)).det := by
      rw [det_negHessian_eq]
      exact mul_pos (div_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2) two_pos) hT_t
    have htr_pos : 0 < Matrix.trace (negHessian J σ (p.1 + t * u) (p.2 + t * v)) := by
      rw [Matrix.trace_fin_two, negHessian_zero_zero, negHessian_one_one]
      have h00 : 0 ≤ ∑ i : V, localField J σ i ^ 2 * sechSq J σ (p.1 + t * u) (p.2 + t * v) i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sechSq_pos _ _ _ _ _).le
      have h11 : 0 < ∑ i : V, sechSq J σ (p.1 + t * u) (p.2 + t * v) i :=
        Finset.sum_pos (fun i _ ↦ sechSq_pos _ _ _ _ _) Finset.univ_nonempty
      linarith
    exact lt_of_lt_of_le (mul_pos (div_pos hdet_pos htr_pos) huv)
      (negHessian_quad_ge_det_div_trace J σ (p.1 + t * u) (p.2 + t * v) u v)
  have hseg := hstrict.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  have hcomb1 : p.1 + (a * 0 + b * 1) * u = a * p.1 + b * q.1 := by
    dsimp [u]; rw [eq_sub_of_add_eq hab]; ring
  have hcomb2 : p.2 + (a * 0 + b * 1) * v = a * p.2 + b * q.2 := by
    dsimp [v]; rw [eq_sub_of_add_eq hab]; ring
  have hq1 : p.1 + 1 * u = q.1 := by dsimp [u]; ring
  have hq2 : p.2 + 1 * v = q.2 := by dsimp [v]; ring
  simpa only [φ, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    hcomb1, hcomb2, zero_mul, add_zero, hq1, hq2, Pi.neg_apply] using hseg

private lemma le_pseudolikelihood_of_score_zero {J : Matrix V V ℝ} {σ : V → Bool}
    (hc : ConcaveOn ℝ Set.univ (fun r : ℝ × ℝ ↦ pseudolikelihood J σ r.1 r.2))
    {p : ℝ × ℝ} (hS : scoreBeta J σ p.1 p.2 = 0) (hQ : scoreField J σ p.1 p.2 = 0)
    (q : ℝ × ℝ) :
    pseudolikelihood J σ q.1 q.2 ≤ pseudolikelihood J σ p.1 p.2 := by
  set u := q.1 - p.1
  set v := q.2 - p.2
  let ψ : ℝ → ℝ := fun t ↦ pseudolikelihood J σ (p.1 + t * u) (p.2 + t * v)
  have hd0 : HasDerivAt ψ 0 0 := by
    have hd := hasDerivAt_pseudolikelihood_line J σ p.1 p.2 u v 0
    simpa [hS, hQ] using hd
  have hconc : ConcaveOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have h := hc.2 (Set.mem_univ (p.1 + s * u, p.2 + s * v))
      (Set.mem_univ (p.1 + t * u, p.2 + t * v)) ha hb hab
    have hc1 : a * (p.1 + s * u) + b * (p.1 + t * u) = p.1 + (a * s + b * t) * u := by
      calc a * (p.1 + s * u) + b * (p.1 + t * u)
          = (a + b) * p.1 + (a * s + b * t) * u := by ring
        _ = p.1 + (a * s + b * t) * u := by rw [hab, one_mul]
    have hc2 : a * (p.2 + s * v) + b * (p.2 + t * v) = p.2 + (a * s + b * t) * v := by
      calc a * (p.2 + s * v) + b * (p.2 + t * v)
          = (a + b) * p.2 + (a * s + b * t) * v := by ring
        _ = p.2 + (a * s + b * t) * v := by rw [hab, one_mul]
    simpa [ψ, smul_eq_mul, hc1, hc2] using h
  have hslope := hconc.slope_le_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hd0
  have hψ0 : ψ 0 = pseudolikelihood J σ p.1 p.2 := by simp [ψ]
  have hψ1 : ψ 1 = pseudolikelihood J σ q.1 q.2 := by
    dsimp [ψ, u, v]; congr 1 <;> ring
  rw [slope_def_field, hψ0, hψ1, sub_zero, div_one, sub_nonpos] at hslope
  exact hslope

/-- Under positive Hessian dispersion $\widetilde{T}_V(\beta_0, h_0 \mid \sigma) > 0$, a point
$p = (\hat{\beta}, \hat{h}) \in \mathbb{R}^2$ is the unique root of $(S, Q) = (0, 0)$ (`IsMPLE`) if
and only if $p$ is the global maximizer of $L(\cdot \mid \sigma)$ on $\mathbb{R}^2$. -/
theorem isMPLE_iff_isMaxOn_of_tildeTN_pos {J : Matrix V V ℝ} {σ : V → Bool} {β₀ h₀ : ℝ}
    (hT : 0 < tildeTN J σ β₀ h₀) (p : ℝ × ℝ) :
    IsMPLE J σ p ↔
      IsMaxOn (fun q : ℝ × ℝ ↦ pseudolikelihood J σ q.1 q.2) Set.univ p := by
  have hsc := strictConcaveOn_pseudolikelihood_of_tildeTN_pos hT
  rw [isMPLE_iff]
  constructor
  · rintro ⟨⟨hS, hQ⟩, -⟩ q _
    exact le_pseudolikelihood_of_score_zero hsc.concaveOn hS hQ q
  · intro hmax
    have hmax_b : IsLocalMax (fun b : ℝ ↦ pseudolikelihood J σ b p.2) p.1 :=
      Filter.Eventually.of_forall fun b ↦ hmax (Set.mem_univ (b, p.2))
    have hmax_h : IsLocalMax (fun x : ℝ ↦ pseudolikelihood J σ p.1 x) p.2 :=
      Filter.Eventually.of_forall fun x ↦ hmax (Set.mem_univ (p.1, x))
    have hp_root : scoreBeta J σ p.1 p.2 = 0 ∧ scoreField J σ p.1 p.2 = 0 :=
      ⟨hmax_b.hasDerivAt_eq_zero (hasDerivAt_pseudolikelihood_beta J σ p.1 p.2),
        hmax_h.hasDerivAt_eq_zero (hasDerivAt_pseudolikelihood_field J σ p.1 p.2)⟩
    refine ⟨hp_root, fun q ⟨hqS, hqQ⟩ ↦ ?_⟩
    by_contra hqp
    have hq_max := le_pseudolikelihood_of_score_zero hsc.concaveOn hqS hqQ p
    have hp_max : pseudolikelihood J σ q.1 q.2 ≤ pseudolikelihood J σ p.1 p.2 :=
      hmax (Set.mem_univ q)
    have heq_val : pseudolikelihood J σ q.1 q.2 = pseudolikelihood J σ p.1 p.2 :=
      le_antisymm hp_max hq_max
    let mid : ℝ × ℝ := ((1 / 2 : ℝ) * q.1 + (1 / 2 : ℝ) * p.1,
      (1 / 2 : ℝ) * q.2 + (1 / 2 : ℝ) * p.2)
    have hmid := hsc.2 (Set.mem_univ q) (Set.mem_univ p) hqp
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid' : (1 / 2 : ℝ) * pseudolikelihood J σ q.1 q.2 +
        (1 / 2 : ℝ) * pseudolikelihood J σ p.1 p.2 <
        pseudolikelihood J σ mid.1 mid.2 := by
      simpa [mid, smul_eq_mul] using hmid
    have hmid_le : pseudolikelihood J σ mid.1 mid.2 ≤ pseudolikelihood J σ p.1 p.2 :=
      hmax (Set.mem_univ mid)
    linarith

/-- Continuous-sphere degeneracy (Section 1.3 Remark, lines 386–396): if the coupling matrix $J$ on
a nonempty finite vertex set $V$ is nonsingular (`IsUnit J.det`), then there exists a vector
$\sigma^* \in \mathbb{R}^V$ on the continuous sphere $\sum_{i \in V} (\sigma^*_i)^2 = |V|$ such
that $J \sigma^*$ is constant and $\widetilde{T}_V(\beta, h; J \sigma^*) = 0$. -/
theorem continuousSphere_exists_detTildeTN_eq_zero [DecidableEq V] [Nonempty V]
    {J : Matrix V V ℝ} (hJ : IsUnit J.det) (β h : ℝ) :
    ∃ σ : V → ℝ, (∑ i : V, (σ i) ^ 2) = (Fintype.card V : ℝ) ∧
      detTildeTN β h (J.mulVec σ) = 0 := by
  let v : V → ℝ := J⁻¹.mulVec (fun _ ↦ 1)
  have hJv : J.mulVec v = fun _ ↦ 1 := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 := congrFun hJv (Classical.arbitrary V)
    rw [hv0, Matrix.mulVec_zero] at h1
    exact zero_ne_one h1
  have hv_sq_pos : 0 < ∑ i : V, (v i) ^ 2 := by
    have ⟨i₀, hi₀⟩ : ∃ i₀ : V, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ i₀))
  let γ : ℝ := Real.sqrt (Fintype.card V : ℝ) / Real.sqrt (∑ i : V, (v i) ^ 2)
  refine ⟨γ • v, ?_, ?_⟩
  · have hsq : ∑ i : V, (γ * v i) ^ 2 = γ ^ 2 * ∑ i : V, (v i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp [Pi.smul_apply, smul_eq_mul, hsq, γ, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg (Fintype.card V)), Real.sq_sqrt hv_sq_pos.le,
      div_mul_cancel₀ _ hv_sq_pos.ne']
  · have hconst : J.mulVec (γ • v) = fun _ ↦ γ := by
      rw [Matrix.mulVec_smul, hJv]
      ext i; simp [Pi.smul_apply]
    rw [detTildeTN_def, hconst]
    simp

end PseudolikelihoodCalculus

end Papers.arxiv_2406_10760
