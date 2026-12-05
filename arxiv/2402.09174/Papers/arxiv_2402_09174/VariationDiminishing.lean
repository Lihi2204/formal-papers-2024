module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Kundu, Shovan Chowdhury, Bidhan
   Modok, "Stochastic Comparisons of Random Extremes from non-identical Random Variables",
   arXiv:2402.09174, https://arxiv.org/abs/2402.09174. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09174.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 3.1: Variation-Diminishing Propositions and Counterexample 3.1

Formalizes Section 3.1 ("Some Propositions", lines 137–277) of Amarjit Kundu, Shovan Chowdhury,
and Bidhan Modok, *"Stochastic Comparisons of Random Extremes from Non-Identical Random
Variables"* (`arXiv:2402.09174`):

- **Proposition 3.1 (`\label{le1}`, `proposition3_1_on`, `proposition3_1`)**: For a strictly
  positive $RR_2$ kernel $K_n(x)$ on $\mathcal{N}^+ \times I$, if $n \mapsto f_n(x)$ changes sign
  at most once from negative to positive on $\mathcal{N}^+$ and $x \mapsto f_n(x)$ is decreasing
  (`AntitoneOn`) on $I$, then $w(x) = \sum_{n=1}^\infty f_n(x) K_n(x)$ changes sign at most once
  from positive to negative on $I$.
- **Proposition 3.2 (`\label{le2}`, `proposition3_2_on`, `proposition3_2`)**: Dual $RR_2$ result
  when $n \mapsto f_n(x)$ changes sign from positive to negative and $x \mapsto f_n(x)$ is
  increasing (`MonotoneOn`).
- **Proposition 3.3 (`\label{le3}`, `proposition3_3_on`, `proposition3_3`)**: For a strictly
  positive $TP_2$ kernel $K_n(x)$ on $\mathcal{N}^+ \times I$, if $n \mapsto f_n(x)$ changes sign
  at most once from positive to negative on $\mathcal{N}^+$ and $x \mapsto f_n(x)$ is decreasing
  (`AntitoneOn`) on $I$, then $w(x) = \sum_{n=1}^\infty f_n(x) K_n(x)$ changes sign at most once
  from positive to negative on $I$.
- **Proposition 3.4 (`\label{le4}`, `proposition3_4_on`, `proposition3_4`)**: Dual $TP_2$ result
  when $n \mapsto f_n(x)$ changes sign from negative to positive and $x \mapsto f_n(x)$ is
  increasing (`MonotoneOn`).
- **Counterexample 3.1 (Cases I–IV, lines 193–276)**:
  Complete verification of all four complementary combinations of $RR_2 / TP_2$, monotonicity in
  $x$, and sign-change direction in $n$, including explicit series summation and multiple sign
  changes of $w_1(x) = \frac{x}{x-1} + 5\ln(1 - \frac{1}{x})$ on $(1, \infty)$ and
  $w_2(x) = \frac{x}{1-x} + 10x\ln(1-x)$ on $(0, 1)$.
-/

public section

namespace Papers.arxiv_2402_09174

open MeasureTheory ProbabilityTheory Set Filter Real

/-! ## Propositions 3.1–3.4: Variation-Diminishing Properties for Series Transforms -/

/-- **Proposition 3.1 on a general domain $I \subseteq \mathbb{R}$ (`\label{le1}`,
`manuscript_revised__1_.tex`, lines 139–162)**:
If $K_n(x) > 0$ is $RR_2$ on $\mathcal{N}^+ \times I$, $n \mapsto f_n(x)$ changes sign at most
once from negative to positive on $\mathcal{N}^+$ for each $x \in I$, $x \mapsto f_n(x)$ is
decreasing (`AntitoneOn`) on $I$ for each $n \in \mathcal{N}^+$, and
$w(x) = \sum_{n=1}^\infty f_n(x) K_n(x)$ is summable on $I$, then $w(x)$ changes sign at most
once from positive to negative on $I$. -/
theorem proposition3_1_on {K f : ℕ → ℝ → ℝ} {I : Set ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < K n x)
    (hK_rr2 : IsRR2KernelOn K posNatSet I)
    (hf_sign : ∀ x ∈ I, ChangesSignNegToPosOn (fun n ↦ f n x) posNatSet)
    (hf_anti : ∀ n ∈ posNatSet, AntitoneOn (fun x ↦ f n x) I)
    (hsum : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * K n x else 0)) :
    ChangesSignPosToNegOn (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) I := by
  rw [changesSignPosToNegOn_iff]
  rw [isRR2KernelOn_iff] at hK_rr2
  intro x hx x₀ hx₀ hle ⟨hwx_neg, hwx₀_pos⟩
  rcases exists_split_of_changesSignNegToPosOn (hf_sign x₀ hx₀) with hall | ⟨n₀, hn₀, hlt, hge⟩
  · have h_nonpos : (∑' n : ℕ, if 1 ≤ n then f n x₀ * K n x₀ else 0) ≤ 0 := by
      refine tsum_nonpos fun n ↦ ?_
      split_ifs with hn
      · have hn_mem : n ∈ posNatSet := mem_posNatSet.mpr hn
        exact mul_nonpos_of_nonpos_of_nonneg (hall n hn_mem) (le_of_lt (hK_pos n hn_mem x₀ hx₀))
      · exact le_rfl
    linarith
  · have h_term : ∀ n : ℕ,
        K n₀ x * (if 1 ≤ n then f n x₀ * K n x₀ else 0) ≤
          K n₀ x₀ * (if 1 ≤ n then f n x * K n x else 0) := by
      intro n
      split_ifs with hn
      · have hn_mem : n ∈ posNatSet := mem_posNatSet.mpr hn
        have h_diff_fn : 0 ≤ f n x - f n x₀ := sub_nonneg.mpr (hf_anti n hn_mem hx hx₀ hle)
        have h_second : 0 ≤ (f n x - f n x₀) * K n x * K n₀ x₀ :=
          mul_nonneg (mul_nonneg h_diff_fn (le_of_lt (hK_pos n hn_mem x hx)))
            (le_of_lt (hK_pos n₀ hn₀ x₀ hx₀))
        have h_first : 0 ≤ f n x₀ * (K n₀ x₀ * K n x - K n₀ x * K n x₀) := by
          rcases lt_or_ge n n₀ with h_lt | h_ge
          · have hfn_nonpos : f n x₀ ≤ 0 := hlt n hn_mem h_lt
            have hrr := hK_rr2 hn_mem hn₀ (le_of_lt h_lt) hx hx₀ hle
            have hK_nonpos : K n₀ x₀ * K n x - K n₀ x * K n x₀ ≤ 0 := by linarith
            exact mul_nonneg_of_nonpos_of_nonpos hfn_nonpos hK_nonpos
          · have hfn_nonneg : 0 ≤ f n x₀ := hge n hn_mem h_ge
            have hrr := hK_rr2 hn₀ hn_mem h_ge hx hx₀ hle
            have hK_nonneg : 0 ≤ K n₀ x₀ * K n x - K n₀ x * K n x₀ := by linarith
            exact mul_nonneg hfn_nonneg hK_nonneg
        linarith
      · simp
    have h_tsum_le :
        K n₀ x * (∑' n : ℕ, if 1 ≤ n then f n x₀ * K n x₀ else 0) ≤
          K n₀ x₀ * (∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) := by
      rw [← Summable.tsum_mul_left (K n₀ x) (hsum x₀ hx₀),
        ← Summable.tsum_mul_left (K n₀ x₀) (hsum x hx)]
      exact ((hsum x₀ hx₀).mul_left (K n₀ x)).tsum_le_tsum h_term
        ((hsum x hx).mul_left (K n₀ x₀))
    have h_lhs_pos : 0 < K n₀ x * (∑' n : ℕ, if 1 ≤ n then f n x₀ * K n x₀ else 0) :=
      mul_pos (hK_pos n₀ hn₀ x hx) hwx₀_pos
    have h_rhs_neg : K n₀ x₀ * (∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) < 0 :=
      mul_neg_of_pos_of_neg (hK_pos n₀ hn₀ x₀ hx₀) hwx_neg
    linarith

/-- **Proposition 3.1 on $\mathcal{R}_+ = (0, \infty)$ (`\label{le1}`,
`manuscript_revised__1_.tex`, lines 139–146)**. -/
theorem proposition3_1 {K f : ℕ → ℝ → ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ posRealSet, 0 < K n x)
    (hK_rr2 : IsRR2KernelOn K posNatSet posRealSet)
    (hf_sign : ∀ x ∈ posRealSet, ChangesSignNegToPosOn (fun n ↦ f n x) posNatSet)
    (hf_anti : ∀ n ∈ posNatSet, AntitoneOn (fun x ↦ f n x) posRealSet)
    (hsum : ∀ x ∈ posRealSet, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * K n x else 0)) :
    ChangesSignPosToNegOn (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) posRealSet :=
  proposition3_1_on hK_pos hK_rr2 hf_sign hf_anti hsum

/-- **Proposition 3.2 on a general domain $I \subseteq \mathbb{R}$ (`\label{le2}`,
`manuscript_revised__1_.tex`, lines 164–172)**:
If $K_n(x) > 0$ is $RR_2$ on $\mathcal{N}^+ \times I$, $n \mapsto f_n(x)$ changes sign at most
once from positive to negative on $\mathcal{N}^+$ for each $x \in I$, $x \mapsto f_n(x)$ is
increasing (`MonotoneOn`) on $I$ for each $n \in \mathcal{N}^+$, and
$w(x) = \sum_{n=1}^\infty f_n(x) K_n(x)$ is summable on $I$, then $w(x)$ changes sign at most
once from negative to positive on $I$. -/
theorem proposition3_2_on {K f : ℕ → ℝ → ℝ} {I : Set ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < K n x)
    (hK_rr2 : IsRR2KernelOn K posNatSet I)
    (hf_sign : ∀ x ∈ I, ChangesSignPosToNegOn (fun n ↦ f n x) posNatSet)
    (hf_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ f n x) I)
    (hsum : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * K n x else 0)) :
    ChangesSignNegToPosOn (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) I := by
  have h_neg : ChangesSignPosToNegOn
      (fun x ↦ ∑' n : ℕ, if 1 ≤ n then (-f n x) * K n x else 0) I := by
    refine proposition3_1_on hK_pos hK_rr2 (fun x hx ↦ ?_) (fun n hn ↦ (hf_mono n hn).neg)
      (fun x hx ↦ ?_)
    · exact changesSignNegToPosOn_neg_iff.mpr (hf_sign x hx)
    · convert (hsum x hx).neg using 1
      ext n
      split_ifs <;> ring
  rw [← changesSignPosToNegOn_neg_iff]
  convert h_neg using 1
  ext x
  rw [← tsum_neg]
  congr 1
  ext n
  split_ifs <;> ring

/-- **Proposition 3.2 on $\mathcal{R}_+ = (0, \infty)$ (`\label{le2}`,
`manuscript_revised__1_.tex`, lines 164–172)**. -/
theorem proposition3_2 {K f : ℕ → ℝ → ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ posRealSet, 0 < K n x)
    (hK_rr2 : IsRR2KernelOn K posNatSet posRealSet)
    (hf_sign : ∀ x ∈ posRealSet, ChangesSignPosToNegOn (fun n ↦ f n x) posNatSet)
    (hf_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ f n x) posRealSet)
    (hsum : ∀ x ∈ posRealSet, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * K n x else 0)) :
    ChangesSignNegToPosOn (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) posRealSet :=
  proposition3_2_on hK_pos hK_rr2 hf_sign hf_mono hsum

/-- **Proposition 3.3 on a general domain $I \subseteq \mathbb{R}$ (`\label{le3}`,
`manuscript_revised__1_.tex`, lines 174–182)**:
If $K_n(x) > 0$ is $TP_2$ on $\mathcal{N}^+ \times I$, $n \mapsto f_n(x)$ changes sign at most
once from positive to negative on $\mathcal{N}^+$ for each $x \in I$, $x \mapsto f_n(x)$ is
decreasing (`AntitoneOn`) on $I$ for each $n \in \mathcal{N}^+$, and
$w(x) = \sum_{n=1}^\infty f_n(x) K_n(x)$ is summable on $I$, then $w(x)$ changes sign at most
once from positive to negative on $I$. -/
theorem proposition3_3_on {K f : ℕ → ℝ → ℝ} {I : Set ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < K n x)
    (hK_tp2 : IsTP2KernelOn K posNatSet I)
    (hf_sign : ∀ x ∈ I, ChangesSignPosToNegOn (fun n ↦ f n x) posNatSet)
    (hf_anti : ∀ n ∈ posNatSet, AntitoneOn (fun x ↦ f n x) I)
    (hsum : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * K n x else 0)) :
    ChangesSignPosToNegOn (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) I := by
  rw [changesSignPosToNegOn_iff]
  rw [isTP2KernelOn_iff] at hK_tp2
  intro x hx x₀ hx₀ hle ⟨hwx_neg, hwx₀_pos⟩
  rcases exists_split_of_changesSignPosToNegOn (hf_sign x₀ hx₀) with hall | ⟨n₀, hn₀, hlt, hge⟩
  · have h_nonneg : 0 ≤ (∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) := by
      refine tsum_nonneg fun n ↦ ?_
      split_ifs with hn
      · have hn_mem : n ∈ posNatSet := mem_posNatSet.mpr hn
        have hfn_nonneg : 0 ≤ f n x := le_trans (hall n hn_mem) (hf_anti n hn_mem hx hx₀ hle)
        exact mul_nonneg hfn_nonneg (le_of_lt (hK_pos n hn_mem x hx))
      · exact le_rfl
    linarith
  · have h_term : ∀ n : ℕ,
        K n₀ x * (if 1 ≤ n then f n x₀ * K n x₀ else 0) ≤
          K n₀ x₀ * (if 1 ≤ n then f n x * K n x else 0) := by
      intro n
      split_ifs with hn
      · have hn_mem : n ∈ posNatSet := mem_posNatSet.mpr hn
        have h_diff_fn : 0 ≤ f n x - f n x₀ := sub_nonneg.mpr (hf_anti n hn_mem hx hx₀ hle)
        have h_second : 0 ≤ (f n x - f n x₀) * K n x * K n₀ x₀ :=
          mul_nonneg (mul_nonneg h_diff_fn (le_of_lt (hK_pos n hn_mem x hx)))
            (le_of_lt (hK_pos n₀ hn₀ x₀ hx₀))
        have h_first : 0 ≤ f n x₀ * (K n₀ x₀ * K n x - K n₀ x * K n x₀) := by
          rcases lt_or_ge n n₀ with h_lt | h_ge
          · have hfn_nonneg : 0 ≤ f n x₀ := hlt n hn_mem h_lt
            have htp := hK_tp2 hn_mem hn₀ (le_of_lt h_lt) hx hx₀ hle
            have hK_nonneg : 0 ≤ K n₀ x₀ * K n x - K n₀ x * K n x₀ := by linarith
            exact mul_nonneg hfn_nonneg hK_nonneg
          · have hfn_nonpos : f n x₀ ≤ 0 := hge n hn_mem h_ge
            have htp := hK_tp2 hn₀ hn_mem h_ge hx hx₀ hle
            have hK_nonpos : K n₀ x₀ * K n x - K n₀ x * K n x₀ ≤ 0 := by linarith
            exact mul_nonneg_of_nonpos_of_nonpos hfn_nonpos hK_nonpos
        linarith
      · simp
    have h_tsum_le :
        K n₀ x * (∑' n : ℕ, if 1 ≤ n then f n x₀ * K n x₀ else 0) ≤
          K n₀ x₀ * (∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) := by
      rw [← Summable.tsum_mul_left (K n₀ x) (hsum x₀ hx₀),
        ← Summable.tsum_mul_left (K n₀ x₀) (hsum x hx)]
      exact ((hsum x₀ hx₀).mul_left (K n₀ x)).tsum_le_tsum h_term
        ((hsum x hx).mul_left (K n₀ x₀))
    have h_lhs_pos : 0 < K n₀ x * (∑' n : ℕ, if 1 ≤ n then f n x₀ * K n x₀ else 0) :=
      mul_pos (hK_pos n₀ hn₀ x hx) hwx₀_pos
    have h_rhs_neg : K n₀ x₀ * (∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) < 0 :=
      mul_neg_of_pos_of_neg (hK_pos n₀ hn₀ x₀ hx₀) hwx_neg
    linarith

/-- **Proposition 3.3 on $\mathcal{R}_+ = (0, \infty)$ (`\label{le3}`,
`manuscript_revised__1_.tex`, lines 174–182)**. -/
theorem proposition3_3 {K f : ℕ → ℝ → ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ posRealSet, 0 < K n x)
    (hK_tp2 : IsTP2KernelOn K posNatSet posRealSet)
    (hf_sign : ∀ x ∈ posRealSet, ChangesSignPosToNegOn (fun n ↦ f n x) posNatSet)
    (hf_anti : ∀ n ∈ posNatSet, AntitoneOn (fun x ↦ f n x) posRealSet)
    (hsum : ∀ x ∈ posRealSet, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * K n x else 0)) :
    ChangesSignPosToNegOn (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) posRealSet :=
  proposition3_3_on hK_pos hK_tp2 hf_sign hf_anti hsum

/-- **Proposition 3.4 on a general domain $I \subseteq \mathbb{R}$ (`\label{le4}`,
`manuscript_revised__1_.tex`, lines 184–192)**:
If $K_n(x) > 0$ is $TP_2$ on $\mathcal{N}^+ \times I$, $n \mapsto f_n(x)$ changes sign at most
once from negative to positive on $\mathcal{N}^+$ for each $x \in I$, $x \mapsto f_n(x)$ is
increasing (`MonotoneOn`) on $I$ for each $n \in \mathcal{N}^+$, and
$w(x) = \sum_{n=1}^\infty f_n(x) K_n(x)$ is summable on $I$, then $w(x)$ changes sign at most
once from negative to positive on $I$. -/
theorem proposition3_4_on {K f : ℕ → ℝ → ℝ} {I : Set ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < K n x)
    (hK_tp2 : IsTP2KernelOn K posNatSet I)
    (hf_sign : ∀ x ∈ I, ChangesSignNegToPosOn (fun n ↦ f n x) posNatSet)
    (hf_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ f n x) I)
    (hsum : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * K n x else 0)) :
    ChangesSignNegToPosOn (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) I := by
  have h_neg : ChangesSignPosToNegOn
      (fun x ↦ ∑' n : ℕ, if 1 ≤ n then (-f n x) * K n x else 0) I := by
    refine proposition3_3_on hK_pos hK_tp2 (fun x hx ↦ ?_) (fun n hn ↦ (hf_mono n hn).neg)
      (fun x hx ↦ ?_)
    · exact changesSignPosToNegOn_neg_iff.mpr (hf_sign x hx)
    · convert (hsum x hx).neg using 1
      ext n
      split_ifs <;> ring
  rw [← changesSignPosToNegOn_neg_iff]
  convert h_neg using 1
  ext x
  rw [← tsum_neg]
  congr 1
  ext n
  split_ifs <;> ring

/-- **Proposition 3.4 on $\mathcal{R}_+ = (0, \infty)$ (`\label{le4}`,
`manuscript_revised__1_.tex`, lines 184–192)**. -/
theorem proposition3_4 {K f : ℕ → ℝ → ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ posRealSet, 0 < K n x)
    (hK_tp2 : IsTP2KernelOn K posNatSet posRealSet)
    (hf_sign : ∀ x ∈ posRealSet, ChangesSignNegToPosOn (fun n ↦ f n x) posNatSet)
    (hf_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ f n x) posRealSet)
    (hsum : ∀ x ∈ posRealSet, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * K n x else 0)) :
    ChangesSignNegToPosOn (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * K n x else 0) posRealSet :=
  proposition3_4_on hK_pos hK_tp2 hf_sign hf_mono hsum

/-! ## Counterexample 3.1 (Cases I–IV, lines 193–276) -/

private theorem hasSum_ite_one_le_iff {g : ℕ → ℝ} {S : ℝ} :
    HasSum (fun n : ℕ ↦ if 1 ≤ n then g n else 0) S ↔ HasSum (fun m : ℕ ↦ g (m + 1)) S := by
  rw [← hasSum_nat_add_iff' (f := fun n : ℕ ↦ if 1 ≤ n then g n else 0) 1]
  simp

private theorem one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

/-! ### Case I and Case II (`\label{fig1.1}`, lines 231–248) -/

/-- The kernel $K_n(x) = \frac{1}{n x^n}$ of Counterexample 3.1, Cases I and II
(`manuscript_revised__1_.tex`, line 232). -/
noncomputable def counterexampleKernel1 (n : ℕ) (x : ℝ) : ℝ :=
  1 / ((n : ℝ) * x ^ n)

theorem counterexampleKernel1_def (n : ℕ) (x : ℝ) :
    counterexampleKernel1 n x = 1 / ((n : ℝ) * x ^ n) := by rfl

@[simp]
theorem counterexampleKernel1_apply (n : ℕ) (x : ℝ) :
    counterexampleKernel1 n x = 1 / ((n : ℝ) * x ^ n) := by rfl

/-- The function $f_n(x) = n x - 5$ of Counterexample 3.1, Case I
(`manuscript_revised__1_.tex`, line 232). -/
def counterexampleFun1 (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * x - 5

theorem counterexampleFun1_def (n : ℕ) (x : ℝ) :
    counterexampleFun1 n x = (n : ℝ) * x - 5 := by rfl

@[simp]
theorem counterexampleFun1_apply (n : ℕ) (x : ℝ) :
    counterexampleFun1 n x = (n : ℝ) * x - 5 := by rfl

/-- The closed-form series sum $w_1(x) = \frac{x}{x-1} + 5\ln(1 - \frac{1}{x})$ of
Counterexample 3.1, Case I (`manuscript_revised__1_.tex`, line 234). -/
noncomputable def counterexampleW1 (x : ℝ) : ℝ :=
  x / (x - 1) + 5 * Real.log (1 - 1 / x)

theorem counterexampleW1_def (x : ℝ) :
    counterexampleW1 x = x / (x - 1) + 5 * Real.log (1 - 1 / x) := by rfl

@[simp]
theorem counterexampleW1_apply (x : ℝ) :
    counterexampleW1 x = x / (x - 1) + 5 * Real.log (1 - 1 / x) := by rfl

/-- On $\mathcal{N}^+ \times (0, \infty)$, $K_n(x) = \frac{1}{n x^n}$ is strictly positive. -/
theorem counterexampleKernel1_pos {n : ℕ} (hn : n ∈ posNatSet) {x : ℝ} (hx : 0 < x) :
    0 < counterexampleKernel1 n x := by
  rw [mem_posNatSet] at hn
  rw [counterexampleKernel1_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Counterexample 3.1, Case I (line 232): $K_n(x) = \frac{1}{n x^n}$ is $RR_2$ in
$n \in \mathcal{N}^+$ and $x \in (0, \infty)$ (and in particular on $(1, \infty)$). -/
theorem isRR2KernelOn_counterexampleKernel1_posRealSet :
    IsRR2KernelOn counterexampleKernel1 posNatSet posRealSet := by
  rw [isRR2KernelOn_iff]
  intro n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx
  rw [mem_posNatSet] at hn₁ hn₂
  rw [mem_posRealSet] at hx₁ hx₂
  simp only [counterexampleKernel1_apply]
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [one_div_mul_one_div, one_div_mul_one_div,
    one_div_le_one_div (by positivity) (by positivity)]
  have h_pow : x₁ ^ (n₂ - n₁) ≤ x₂ ^ (n₂ - n₁) :=
    pow_le_pow_left₀ (le_of_lt hx₁) hx (n₂ - n₁)
  have h_eq1 : x₁ ^ n₂ = x₁ ^ n₁ * x₁ ^ (n₂ - n₁) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have h_eq2 : x₂ ^ n₂ = x₂ ^ n₁ * x₂ ^ (n₂ - n₁) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have h_factor : 0 ≤ (n₁ : ℝ) * (n₂ : ℝ) * x₁ ^ n₁ * x₂ ^ n₁ := by positivity
  calc (n₂ : ℝ) * x₁ ^ n₂ * ((n₁ : ℝ) * x₂ ^ n₁)
      = ((n₁ : ℝ) * (n₂ : ℝ) * x₁ ^ n₁ * x₂ ^ n₁) * x₁ ^ (n₂ - n₁) := by
        rw [h_eq1]; ring
    _ ≤ ((n₁ : ℝ) * (n₂ : ℝ) * x₁ ^ n₁ * x₂ ^ n₁) * x₂ ^ (n₂ - n₁) :=
        mul_le_mul_of_nonneg_left h_pow h_factor
    _ = (n₁ : ℝ) * x₁ ^ n₁ * ((n₂ : ℝ) * x₂ ^ n₂) := by
        rw [h_eq2]; ring

/-- Counterexample 3.1, Case I (line 232): $K_n(x) = \frac{1}{n x^n}$ is $RR_2$ on
$\mathcal{N}^+ \times (1, \infty)$. -/
theorem isRR2KernelOn_counterexampleKernel1 :
    IsRR2KernelOn counterexampleKernel1 posNatSet (Set.Ioi 1) := by
  rw [isRR2KernelOn_iff]
  have h := isRR2KernelOn_iff.mp isRR2KernelOn_counterexampleKernel1_posRealSet
  intro n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx
  exact h hn₁ hn₂ hn (mem_posRealSet.mpr (lt_trans zero_lt_one hx₁))
    (mem_posRealSet.mpr (lt_trans zero_lt_one hx₂)) hx

/-- Counterexample 3.1, Case I (line 232): for each $n \in \mathcal{N}^+$,
$x \mapsto f_n(x) = n x - 5$ is increasing (`MonotoneOn`) on $(1, \infty)$. -/
theorem monotoneOn_counterexampleFun1 (n : ℕ) (_hn : n ∈ posNatSet) :
    MonotoneOn (counterexampleFun1 n) (Set.Ioi 1) := by
  intro x₁ _ x₂ _ hx
  simp only [counterexampleFun1_apply]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Counterexample 3.1, Case I (line 232): for each $x \in (1, \infty)$,
$n \mapsto f_n(x) = n x - 5$ changes sign at most once from negative to positive on
$\mathcal{N}^+$. -/
theorem changesSignNegToPosOn_counterexampleFun1 (x : ℝ) (hx : x ∈ Set.Ioi 1) :
    ChangesSignNegToPosOn (fun n ↦ counterexampleFun1 n x) posNatSet := by
  rw [changesSignNegToPosOn_iff]
  intro n₁ _ n₂ _ hn ⟨h1, h2⟩
  simp only [counterexampleFun1_apply] at h1 h2
  have hn_le : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  nlinarith

/-- Counterexample 3.1, Case I (line 234): for $x > 1$, the series
$\sum_{n=1}^\infty (n x - 5) \frac{1}{n x^n}$ has sum
$w_1(x) = \frac{x}{x-1} + 5\ln(1 - \frac{1}{x})$. -/
theorem hasSum_counterexample1 {x : ℝ} (hx : 1 < x) :
    HasSum (fun n : ℕ ↦ if 1 ≤ n then counterexampleFun1 n x * counterexampleKernel1 n x else 0)
      (counterexampleW1 x) := by
  rw [hasSum_ite_one_le_iff, counterexampleW1_apply]
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hx_sub_pos : 0 < x - 1 := sub_pos.mpr hx
  have h_inv_nonneg : 0 ≤ 1 / x := by positivity
  have h_inv_lt_one : 1 / x < 1 := (div_lt_one hx_pos).mpr hx
  have h_abs_lt_one : |1 / x| < 1 := by
    rw [abs_of_nonneg h_inv_nonneg]
    exact h_inv_lt_one
  have h_geom : HasSum (fun m : ℕ ↦ (1 / x) ^ m) (x / (x - 1)) := by
    have h1 := hasSum_geometric_of_lt_one h_inv_nonneg h_inv_lt_one
    have h_eq : (1 - 1 / x)⁻¹ = x / (x - 1) := by
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have hx1_ne : x - 1 ≠ 0 := ne_of_gt hx_sub_pos
      field_simp
    rwa [h_eq] at h1
  have h_log := Real.hasSum_pow_div_log_of_abs_lt_one h_abs_lt_one
  have h_comb := h_geom.sub (h_log.mul_left 5)
  have h_val : x / (x - 1) - 5 * -Real.log (1 - 1 / x) =
      x / (x - 1) + 5 * Real.log (1 - 1 / x) := by ring
  rw [h_val] at h_comb
  refine h_comb.congr_fun fun m ↦ ?_
  simp only [counterexampleFun1_apply, counterexampleKernel1_apply]
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1_pos
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  rw [one_div_pow, one_div_pow, pow_succ x m, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Counterexample 3.1, Case I (line 234): `tsum` form of the series evaluation
$\sum_{n=1}^\infty f_n(x) K_n(x) = w_1(x)$ for $x > 1$. -/
theorem tsum_counterexample1 {x : ℝ} (hx : 1 < x) :
    (∑' n : ℕ, if 1 ≤ n then counterexampleFun1 n x * counterexampleKernel1 n x else 0) =
      counterexampleW1 x :=
  (hasSum_counterexample1 hx).tsum_eq

/-- Counterexample 3.1, Case I: $w_1(25/24) > 0$ near $x = 1^+$. -/
theorem counterexampleW1_pos_at_25_div_24 : 0 < counterexampleW1 (25 / 24) := by
  rw [counterexampleW1_apply]
  have h_sub : (1 - 1 / (25 / 24 : ℝ)) = (25 : ℝ)⁻¹ := by norm_num
  have h_frac : (25 / 24 : ℝ) / (25 / 24 - 1) = 25 := by norm_num
  rw [h_sub, h_frac, Real.log_inv]
  have h_log : Real.log 25 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h1 : (25 : ℝ) < (2 : ℝ) ^ 5 := by norm_num
    have h2 : (2 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ two_lt_exp_one (by positivity) (by norm_num)
    have h3 : (Real.exp 1) ^ 5 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  linarith

/-- Counterexample 3.1, Case I: $w_1(2) < 0$ at $x = 2$. -/
theorem counterexampleW1_neg_at_two : counterexampleW1 2 < 0 := by
  rw [counterexampleW1_apply]
  have h_sub : (1 - 1 / (2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
  have h_frac : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [h_sub, h_frac, Real.log_inv]
  linarith [one_half_lt_log_two]

/-- Counterexample 3.1, Case I: $w_1(5) > 0$ at $x = 5$. -/
theorem counterexampleW1_pos_at_five : 0 < counterexampleW1 5 := by
  rw [counterexampleW1_apply]
  have h_sub : (1 - 1 / (5 : ℝ)) = (5 / 4 : ℝ)⁻¹ := by norm_num
  have h_frac : (5 : ℝ) / (5 - 1) = 5 / 4 := by norm_num
  rw [h_sub, h_frac, Real.log_inv]
  have h_log := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 5 / 4) (by norm_num)
  linarith

/-- Counterexample 3.1, Case I (line 236, Figure 1 `\label{fig1.1}`): $w_1(x)$ does not satisfy
`ChangesSignNegToPosOn` on $(1, \infty)$. -/
theorem not_changesSignNegToPosOn_counterexampleW1 :
    ¬ ChangesSignNegToPosOn counterexampleW1 (Set.Ioi 1) := by
  rw [changesSignNegToPosOn_iff]
  intro h
  exact h (show (1 : ℝ) < 25 / 24 by norm_num) (show (1 : ℝ) < 2 by norm_num) (by norm_num)
    ⟨counterexampleW1_pos_at_25_div_24, counterexampleW1_neg_at_two⟩

/-- Counterexample 3.1, Case I (line 236, Figure 1 `\label{fig1.1}`): $w_1(x)$ does not satisfy
`ChangesSignPosToNegOn` on $(1, \infty)$. -/
theorem not_changesSignPosToNegOn_counterexampleW1 :
    ¬ ChangesSignPosToNegOn counterexampleW1 (Set.Ioi 1) := by
  rw [changesSignPosToNegOn_iff]
  intro h
  exact h (show (1 : ℝ) < 2 by norm_num) (show (1 : ℝ) < 5 by norm_num) (by norm_num)
    ⟨counterexampleW1_neg_at_two, counterexampleW1_pos_at_five⟩

/-- The function $f_n(x) = 5 - n x$ of Counterexample 3.1, Case II
(`manuscript_revised__1_.tex`, line 244). -/
def counterexampleFun2 (n : ℕ) (x : ℝ) : ℝ :=
  5 - (n : ℝ) * x

theorem counterexampleFun2_def (n : ℕ) (x : ℝ) :
    counterexampleFun2 n x = 5 - (n : ℝ) * x := by rfl

@[simp]
theorem counterexampleFun2_apply (n : ℕ) (x : ℝ) :
    counterexampleFun2 n x = 5 - (n : ℝ) * x := by rfl

/-- Counterexample 3.1, Case II (line 244): for each $n \in \mathcal{N}^+$,
$x \mapsto f_n(x) = 5 - n x$ is decreasing (`AntitoneOn`) on $(1, \infty)$. -/
theorem antitoneOn_counterexampleFun2 (n : ℕ) (_hn : n ∈ posNatSet) :
    AntitoneOn (counterexampleFun2 n) (Set.Ioi 1) := by
  intro x₁ _ x₂ _ hx
  simp only [counterexampleFun2_apply]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- Counterexample 3.1, Case II (line 244): for each $x \in (1, \infty)$,
$n \mapsto f_n(x) = 5 - n x$ changes sign at most once from positive to negative on
$\mathcal{N}^+$. -/
theorem changesSignPosToNegOn_counterexampleFun2 (x : ℝ) (hx : x ∈ Set.Ioi 1) :
    ChangesSignPosToNegOn (fun n ↦ counterexampleFun2 n x) posNatSet := by
  rw [changesSignPosToNegOn_iff]
  intro n₁ _ n₂ _ hn ⟨h1, h2⟩
  simp only [counterexampleFun2_apply] at h1 h2
  have hn_le : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  nlinarith

/-- Counterexample 3.1, Case II (line 246): for $x > 1$, the series
$\sum_{n=1}^\infty (5 - n x) \frac{1}{n x^n}$ equals $-w_1(x)$. -/
theorem tsum_counterexample2 {x : ℝ} (hx : 1 < x) :
    (∑' n : ℕ, if 1 ≤ n then counterexampleFun2 n x * counterexampleKernel1 n x else 0) =
      -counterexampleW1 x := by
  rw [← tsum_counterexample1 hx, ← tsum_neg]
  congr 1
  ext n
  split_ifs with hn
  · simp only [counterexampleFun2_apply, counterexampleFun1_apply]
    ring
  · ring

/-- Counterexample 3.1, Case II (line 248): $-w_1(x)$ satisfies neither
`ChangesSignNegToPosOn` nor `ChangesSignPosToNegOn` on $(1, \infty)$. -/
theorem not_changesSign_neg_counterexampleW1 :
    ¬ ChangesSignNegToPosOn (fun x ↦ -counterexampleW1 x) (Set.Ioi 1) ∧
      ¬ ChangesSignPosToNegOn (fun x ↦ -counterexampleW1 x) (Set.Ioi 1) := by
  rw [changesSignNegToPosOn_neg_iff, changesSignPosToNegOn_neg_iff]
  exact ⟨not_changesSignPosToNegOn_counterexampleW1, not_changesSignNegToPosOn_counterexampleW1⟩

/-! ### Case III and Case IV (`\label{fig1.2}`, lines 249–276) -/

/-- The kernel $K_n(x) = \frac{x^n}{n}$ of Counterexample 3.1, Cases III and IV
(`manuscript_revised__1_.tex`, line 250). -/
noncomputable def counterexampleKernel2 (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n / (n : ℝ)

theorem counterexampleKernel2_def (n : ℕ) (x : ℝ) :
    counterexampleKernel2 n x = x ^ n / (n : ℝ) := by rfl

@[simp]
theorem counterexampleKernel2_apply (n : ℕ) (x : ℝ) :
    counterexampleKernel2 n x = x ^ n / (n : ℝ) := by rfl

/-- The function $f_n(x) = n - 10 x$ of Counterexample 3.1, Case III
(`manuscript_revised__1_.tex`, line 250). -/
def counterexampleFun3 (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) - 10 * x

theorem counterexampleFun3_def (n : ℕ) (x : ℝ) :
    counterexampleFun3 n x = (n : ℝ) - 10 * x := by rfl

@[simp]
theorem counterexampleFun3_apply (n : ℕ) (x : ℝ) :
    counterexampleFun3 n x = (n : ℝ) - 10 * x := by rfl

/-- The closed-form series sum $w_2(x) = \frac{x}{1-x} + 10 x \ln(1-x)$ of
Counterexample 3.1, Case III (`manuscript_revised__1_.tex`, line 255). -/
noncomputable def counterexampleW2 (x : ℝ) : ℝ :=
  x / (1 - x) + 10 * x * Real.log (1 - x)

theorem counterexampleW2_def (x : ℝ) :
    counterexampleW2 x = x / (1 - x) + 10 * x * Real.log (1 - x) := by rfl

@[simp]
theorem counterexampleW2_apply (x : ℝ) :
    counterexampleW2 x = x / (1 - x) + 10 * x * Real.log (1 - x) := by rfl

/-- On $\mathcal{N}^+ \times (0, \infty)$, $K_n(x) = \frac{x^n}{n}$ is strictly positive. -/
theorem counterexampleKernel2_pos {n : ℕ} (hn : n ∈ posNatSet) {x : ℝ} (hx : 0 < x) :
    0 < counterexampleKernel2 n x := by
  rw [mem_posNatSet] at hn
  rw [counterexampleKernel2_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Counterexample 3.1, Case III (line 250): $K_n(x) = \frac{x^n}{n}$ is $TP_2$ in
$n \in \mathcal{N}^+$ and $x \in (0, \infty)$. -/
theorem isTP2KernelOn_counterexampleKernel2_posRealSet :
    IsTP2KernelOn counterexampleKernel2 posNatSet posRealSet := by
  rw [isTP2KernelOn_iff]
  intro n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx
  rw [mem_posNatSet] at hn₁ hn₂
  rw [mem_posRealSet] at hx₁ hx₂
  simp only [counterexampleKernel2_apply]
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h_pow : x₁ ^ (n₂ - n₁) ≤ x₂ ^ (n₂ - n₁) :=
    pow_le_pow_left₀ (le_of_lt hx₁) hx (n₂ - n₁)
  have h_eq1 : x₁ ^ n₂ = x₁ ^ n₁ * x₁ ^ (n₂ - n₁) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have h_eq2 : x₂ ^ n₂ = x₂ ^ n₁ * x₂ ^ (n₂ - n₁) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have h_factor : 0 ≤ (n₁ : ℝ) * (n₂ : ℝ) * x₁ ^ n₁ * x₂ ^ n₁ := by positivity
  calc x₁ ^ n₂ * x₂ ^ n₁ * ((n₁ : ℝ) * (n₂ : ℝ))
      = ((n₁ : ℝ) * (n₂ : ℝ) * x₁ ^ n₁ * x₂ ^ n₁) * x₁ ^ (n₂ - n₁) := by
        rw [h_eq1]; ring
    _ ≤ ((n₁ : ℝ) * (n₂ : ℝ) * x₁ ^ n₁ * x₂ ^ n₁) * x₂ ^ (n₂ - n₁) :=
        mul_le_mul_of_nonneg_left h_pow h_factor
    _ = x₁ ^ n₁ * x₂ ^ n₂ * ((n₂ : ℝ) * (n₁ : ℝ)) := by
        rw [h_eq2]; ring

/-- Counterexample 3.1, Case III (line 250): $K_n(x) = \frac{x^n}{n}$ is $TP_2$ on
$\mathcal{N}^+ \times (0, 1)$. -/
theorem isTP2KernelOn_counterexampleKernel2 :
    IsTP2KernelOn counterexampleKernel2 posNatSet (Set.Ioo 0 1) := by
  rw [isTP2KernelOn_iff]
  have h := isTP2KernelOn_iff.mp isTP2KernelOn_counterexampleKernel2_posRealSet
  intro n₁ hn₁ n₂ hn₂ hn x₁ hx₁ x₂ hx₂ hx
  exact h hn₁ hn₂ hn (mem_posRealSet.mpr hx₁.1) (mem_posRealSet.mpr hx₂.1) hx

/-- Counterexample 3.1, Case III (line 250): for each $n \in \mathcal{N}^+$,
$x \mapsto f_n(x) = n - 10 x$ is decreasing (`AntitoneOn`) on $(0, 1)$. -/
theorem antitoneOn_counterexampleFun3 (n : ℕ) (_hn : n ∈ posNatSet) :
    AntitoneOn (counterexampleFun3 n) (Set.Ioo 0 1) := by
  intro x₁ _ x₂ _ hx
  simp only [counterexampleFun3_apply]
  linarith

/-- Counterexample 3.1, Case III (line 250): for each $x \in (0, 1)$,
$n \mapsto f_n(x) = n - 10 x$ changes sign at most once from negative to positive on
$\mathcal{N}^+$. -/
theorem changesSignNegToPosOn_counterexampleFun3 (x : ℝ) (_hx : x ∈ Set.Ioo 0 1) :
    ChangesSignNegToPosOn (fun n ↦ counterexampleFun3 n x) posNatSet := by
  rw [changesSignNegToPosOn_iff]
  intro n₁ _ n₂ _ hn ⟨h1, h2⟩
  simp only [counterexampleFun3_apply] at h1 h2
  have hn_le : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
  linarith

/-- Counterexample 3.1, Case III (lines 253–255): for $x \in (0, 1)$, the series
$\sum_{n=1}^\infty (n - 10 x) \frac{x^n}{n}$ has sum
$w_2(x) = \frac{x}{1-x} + 10 x \ln(1-x)$. -/
theorem hasSum_counterexample3 {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasSum (fun n : ℕ ↦ if 1 ≤ n then counterexampleFun3 n x * counterexampleKernel2 n x else 0)
      (counterexampleW2 x) := by
  rw [hasSum_ite_one_le_iff, counterexampleW2_apply]
  have hx_pos : 0 < x := hx.1
  have hx_lt_one : x < 1 := hx.2
  have h_abs_lt_one : |x| < 1 := by
    rw [abs_of_pos hx_pos]
    exact hx_lt_one
  have h_geom : HasSum (fun m : ℕ ↦ x * x ^ m) (x / (1 - x)) := by
    have h1 := (hasSum_geometric_of_lt_one (le_of_lt hx_pos) hx_lt_one).mul_left x
    rwa [← div_eq_mul_inv] at h1
  have h_log := Real.hasSum_pow_div_log_of_abs_lt_one h_abs_lt_one
  have h_comb := h_geom.sub (h_log.mul_left (10 * x))
  have h_val : x / (1 - x) - 10 * x * -Real.log (1 - x) =
      x / (1 - x) + 10 * x * Real.log (1 - x) := by ring
  rw [h_val] at h_comb
  refine h_comb.congr_fun fun m ↦ ?_
  simp only [counterexampleFun3_apply, counterexampleKernel2_apply]
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1_pos
  rw [pow_succ' x m, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Counterexample 3.1, Case III (lines 253–255): `tsum` form of the series evaluation
$\sum_{n=1}^\infty f_n(x) K_n(x) = w_2(x)$ for $x \in (0, 1)$. -/
theorem tsum_counterexample3 {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (∑' n : ℕ, if 1 ≤ n then counterexampleFun3 n x * counterexampleKernel2 n x else 0) =
      counterexampleW2 x :=
  (hasSum_counterexample3 hx).tsum_eq

/-- Counterexample 3.1, Case III: $w_2(1/10) > 0$ at $x = 1/10$. -/
theorem counterexampleW2_pos_at_one_tenth : 0 < counterexampleW2 (1 / 10) := by
  rw [counterexampleW2_apply]
  have h_sub : (1 - (1 / 10 : ℝ)) = (10 / 9 : ℝ)⁻¹ := by norm_num
  have h_frac : (1 / 10 : ℝ) / (1 - 1 / 10) = 1 / 9 := by norm_num
  have h_mul : (10 : ℝ) * (1 / 10) = 1 := by norm_num
  rw [h_frac, h_sub, h_mul, one_mul, Real.log_inv]
  have h_log := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 10 / 9) (by norm_num)
  linarith

/-- Counterexample 3.1, Case III: $w_2(1/2) < 0$ at $x = 1/2$. -/
theorem counterexampleW2_neg_at_one_half : counterexampleW2 (1 / 2) < 0 := by
  rw [counterexampleW2_apply]
  have h_sub : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
  have h_frac : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have h_mul : (10 : ℝ) * (1 / 2) = 5 := by norm_num
  rw [h_frac, h_sub, h_mul, Real.log_inv]
  linarith [one_half_lt_log_two]

/-- Counterexample 3.1, Case III: $w_2(99/100) > 0$ near $x = 1^-$. -/
theorem counterexampleW2_pos_at_99_div_100 : 0 < counterexampleW2 (99 / 100) := by
  rw [counterexampleW2_apply]
  have h_sub : (1 - (99 / 100 : ℝ)) = (100 : ℝ)⁻¹ := by norm_num
  have h_frac : (99 / 100 : ℝ) / (1 - 99 / 100) = 99 := by norm_num
  have h_mul : (10 : ℝ) * (99 / 100) = 99 / 10 := by norm_num
  rw [h_frac, h_sub, h_mul, Real.log_inv]
  have h_log : Real.log 100 < 10 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h1 : (100 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
    have h2 : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ two_lt_exp_one (by positivity) (by norm_num)
    have h3 : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  linarith

/-- Counterexample 3.1, Case III (line 256, Figure 2 `\label{fig1.2}`): $w_2(x)$ does not satisfy
`ChangesSignNegToPosOn` on $(0, 1)$. -/
theorem not_changesSignNegToPosOn_counterexampleW2 :
    ¬ ChangesSignNegToPosOn counterexampleW2 (Set.Ioo 0 1) := by
  rw [changesSignNegToPosOn_iff]
  intro h
  exact h ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (show (1 / 10 : ℝ) ≤ 1 / 2 by norm_num)
    ⟨counterexampleW2_pos_at_one_tenth, counterexampleW2_neg_at_one_half⟩

/-- Counterexample 3.1, Case III (line 256, Figure 2 `\label{fig1.2}`): $w_2(x)$ does not satisfy
`ChangesSignPosToNegOn` on $(0, 1)$. -/
theorem not_changesSignPosToNegOn_counterexampleW2 :
    ¬ ChangesSignPosToNegOn counterexampleW2 (Set.Ioo 0 1) := by
  rw [changesSignPosToNegOn_iff]
  intro h
  exact h ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (show (1 / 2 : ℝ) ≤ 99 / 100 by norm_num)
    ⟨counterexampleW2_neg_at_one_half, counterexampleW2_pos_at_99_div_100⟩

/-- The function $f_n(x) = 10 x - n$ of Counterexample 3.1, Case IV
(`manuscript_revised__1_.tex`, line 271). -/
def counterexampleFun4 (n : ℕ) (x : ℝ) : ℝ :=
  10 * x - (n : ℝ)

theorem counterexampleFun4_def (n : ℕ) (x : ℝ) :
    counterexampleFun4 n x = 10 * x - (n : ℝ) := by rfl

@[simp]
theorem counterexampleFun4_apply (n : ℕ) (x : ℝ) :
    counterexampleFun4 n x = 10 * x - (n : ℝ) := by rfl

/-- Counterexample 3.1, Case IV (line 271): for each $n \in \mathcal{N}^+$,
$x \mapsto f_n(x) = 10 x - n$ is increasing (`MonotoneOn`) on $(0, 1)$. -/
theorem monotoneOn_counterexampleFun4 (n : ℕ) (_hn : n ∈ posNatSet) :
    MonotoneOn (counterexampleFun4 n) (Set.Ioo 0 1) := by
  intro x₁ _ x₂ _ hx
  simp only [counterexampleFun4_apply]
  linarith

/-- Counterexample 3.1, Case IV (line 271): for each $x \in (0, 1)$,
$n \mapsto f_n(x) = 10 x - n$ changes sign at most once from positive to negative on
$\mathcal{N}^+$. -/
theorem changesSignPosToNegOn_counterexampleFun4 (x : ℝ) (_hx : x ∈ Set.Ioo 0 1) :
    ChangesSignPosToNegOn (fun n ↦ counterexampleFun4 n x) posNatSet := by
  rw [changesSignPosToNegOn_iff]
  intro n₁ _ n₂ _ hn ⟨h1, h2⟩
  simp only [counterexampleFun4_apply] at h1 h2
  have hn_le : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
  linarith

/-- Counterexample 3.1, Case IV (line 273): for $x \in (0, 1)$, the series
$\sum_{n=1}^\infty (10 x - n) \frac{x^n}{n}$ equals $-w_2(x)$. -/
theorem tsum_counterexample4 {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (∑' n : ℕ, if 1 ≤ n then counterexampleFun4 n x * counterexampleKernel2 n x else 0) =
      -counterexampleW2 x := by
  rw [← tsum_counterexample3 hx, ← tsum_neg]
  congr 1
  ext n
  split_ifs with hn
  · simp only [counterexampleFun4_apply, counterexampleFun3_apply]
    ring
  · ring

/-- Counterexample 3.1, Case IV (line 276): $-w_2(x)$ satisfies neither
`ChangesSignNegToPosOn` nor `ChangesSignPosToNegOn` on $(0, 1)$. -/
theorem not_changesSign_neg_counterexampleW2 :
    ¬ ChangesSignNegToPosOn (fun x ↦ -counterexampleW2 x) (Set.Ioo 0 1) ∧
      ¬ ChangesSignPosToNegOn (fun x ↦ -counterexampleW2 x) (Set.Ioo 0 1) := by
  rw [changesSignNegToPosOn_neg_iff, changesSignPosToNegOn_neg_iff]
  exact ⟨not_changesSignPosToNegOn_counterexampleW2, not_changesSignNegToPosOn_counterexampleW2⟩

end Papers.arxiv_2402_09174
