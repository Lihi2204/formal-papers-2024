module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Gonzalo Cao Labora, "An
   approach to Borwein integrals from the point of view of residue theory", arXiv:2407.15856
   (v1), https://arxiv.org/abs/2407.15856v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BorweinIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Borwein Integrals with Three Dominant Frequencies

This module formalizes Section 3.2 of Daniel Cao Labora and Gonzalo Cao Labora,
*"An approach to Borwein integrals from the point of view of residue theory"*
(`arXiv:2407.15856v1`), under standard Lean axioms, building directly on
`PaperLib.Analysis.SpecialFunctions.BorweinIntegral` and
`PaperLib.Analysis.SpecialFunctions.Sinc`.

When the first frequency $a_0$ is not dominant on its own, but the first three frequencies
$a_0 \ge a_1 \ge a_2 \ge \cdots > 0$ satisfy the dominance condition
$$a_1 + a_2 - a_0 > \sum_{k=3}^{n-1} a_k,$$
we formalize:

1. **Sign equivalence and inclusion-exclusion**: `borweinFreq_pos_iff_two_of_three`,
   `sign_borweinFreq_eq_sign_sum_three`, and `sum_pos_borweinFreq_eq_incl_excl`.
2. **Multinomial sign-sum evaluations**: closed-form evaluations of the pair sums $\mathcal{S}_{ij}$
   (`sum_borweinFreq_pow_mul_parity_pair_true`) and triple sum $\mathcal{S}_{123}$
   (`sum_borweinFreq_pow_mul_parity_triple_true`) via `Real.sum_borweinParity_mul_pow_eq_ite_odd`.
3. **Theorem 3.2 (`three_dominant_frequencies_borwein`)**: closed-form evaluation of
   $\int_{\mathbb{R}} \prod_{j=0}^{n-1} \mathrm{sinc}(a_j x) \, dx$ for $n \ge 3$ in terms of the
   $\ell^2$ sum $\sum_{k=0}^{n-1} a_k^2$ and $a_0, a_1, a_2$.
4. **Remarks 1–3**:
   - Remark 1 (`three_dominant_remark_eq_fst`): simplified formula when $a_0 = a_1$.
   - Remark 2 (`three_dominant_remark_three`): simplified formula when $n = 3$.
   - Remark 3 (`integral_tprod_sinc_three_dominant`): infinite-product limit $n \to \infty$ via
     `MeasureTheory.tendsto_integral_of_dominated_convergence`.
5. **Examples 3.6 and 3.7**:
   - Example 3.6 (`three_dominant_example_unit_head`): unit-head case $a_0 = a_1 = a_2 = 1$ with
     $\sum_{j=3}^{n-1} a_j < 1$.
   - Example 3.7 (`three_dominant_example_inv_factorial`): reciprocal factorial sequence
     $a_j = 1 / j!$ over $j \ge 0$.

## Main declarations

* `Papers.arxiv_2407_15856.borweinFreq_pos_iff_two_of_three` and
  `Papers.arxiv_2407_15856.sign_borweinFreq_eq_sign_sum_three`:
  sign equivalence `\eqref{eq:signs}`.
* `Papers.arxiv_2407_15856.sum_pos_borweinFreq_eq_incl_excl`: inclusion-exclusion decomposition
  `\eqref{eq:Sdec}`.
* `Papers.arxiv_2407_15856.sum_borweinFreq_pow_mul_parity_pair_true` and
  `Papers.arxiv_2407_15856.sum_borweinFreq_pow_mul_parity_triple_true`: multinomial evaluations
  of $\mathcal{S}_{ij}$ and $\mathcal{S}_{123}$.
* `Papers.arxiv_2407_15856.three_dominant_frequencies_borwein`:
  Theorem 3.2.
* `Papers.arxiv_2407_15856.three_dominant_remark_eq_fst`,
  `Papers.arxiv_2407_15856.three_dominant_remark_three`, and
  `Papers.arxiv_2407_15856.integral_tprod_sinc_three_dominant`: Remarks 1, 2, and 3.
* `Papers.arxiv_2407_15856.three_dominant_example_unit_head` and
  `Papers.arxiv_2407_15856.three_dominant_example_inv_factorial`: Examples 3.6 and 3.7.

## Source correspondence

* `ComplexBorwein.tex` (`arXiv:2407.15856v1`, Section 3.2):
  - Theorem 3.2: `three_dominant_frequencies_borwein`.
  - Equation `\eqref{eq:signs}`: `borweinFreq_pos_iff_two_of_three`,
    `sign_borweinFreq_eq_sign_sum_three`.
  - Equation `\eqref{eq:Sdec}`: `sum_pos_borweinFreq_eq_incl_excl`.
  - Equations `\eqref{eq:Sother}` and `\eqref{eq:S123}`:
    `sum_borweinFreq_pow_mul_parity_pair_true`, `sum_borweinFreq_pow_mul_parity_triple_true`.
  - First Remark (case $a_1 = a_2$, i.e. $a_0 = a_1$ in 0-based indexing):
    `three_dominant_remark_eq_fst`.
  - Second Remark (case $n = 3$): `three_dominant_remark_three`.
  - Third Remark (limit $n \to \infty$ via Dominated Convergence):
    `summable_sq_of_summable_antitone`, `multipliable_sinc_mul`, `tendsto_prod_sinc_mul`,
    `integrable_tprod_sinc_mul`, `tendsto_integral_prod_sinc_atTop_nat`, and
    `integral_tprod_sinc_three_dominant`.
  - Example 3.6: `three_dominant_example_unit_head`.
  - Example 3.7: `three_dominant_example_inv_factorial`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Nat Topology

namespace Papers.arxiv_2407_15856

/-! ### Sign Equivalence and Inclusion-Exclusion Decomposition -/

private def twoOfThree {n : ℕ} (hn : 3 ≤ n) (σ : Fin n → Bool) : Prop :=
  (σ ⟨0, by omega⟩ = true ∧ σ ⟨1, by omega⟩ = true) ∨
  (σ ⟨0, by omega⟩ = true ∧ σ ⟨2, by omega⟩ = true) ∨
  (σ ⟨1, by omega⟩ = true ∧ σ ⟨2, by omega⟩ = true)

private lemma twoOfThree_not_iff {n : ℕ} (hn : 3 ≤ n) (σ : Fin n → Bool) :
    twoOfThree hn (fun j ↦ !σ j) ↔ ¬twoOfThree hn σ := by
  simp only [twoOfThree]
  cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;> cases σ ⟨2, by omega⟩ <;> decide

private lemma borweinFreq_pos_of_twoOfThree {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha_pos : ∀ j : Fin n, 0 < a j) (ha_anti : Antitone a)
    (h_dom : ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) <
      a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨0, by omega⟩)
    (σ : Fin n → Bool) (hσ : twoOfThree hn σ) :
    0 < Real.borweinFreq a σ := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  let j₂ : Fin n := ⟨2, by omega⟩
  let T : Finset (Fin n) := {j₀, j₁, j₂}
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hj₀₂ : j₀ ≠ j₂ := by simp [j₀, j₂, Fin.ext_iff]
  have hj₁₂ : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
  have huniv : (Finset.univ : Finset (Fin n)) = T ∪ (Finset.univ \ T) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
  have hdisj : Disjoint T (Finset.univ \ T) := disjoint_sdiff_self_right
  have hsplit_freq : Real.borweinFreq a σ =
      Real.signWeight (σ j₀) * a j₀ + Real.signWeight (σ j₁) * a j₁ +
        Real.signWeight (σ j₂) * a j₂ +
        ∑ k ∈ Finset.univ \ T, Real.signWeight (σ k) * a k := by
    rw [Real.borweinFreq_apply]
    nth_rw 1 [huniv]
    rw [Finset.sum_union hdisj]
    have hT : (∑ k ∈ T, Real.signWeight (σ k) * a k) =
        Real.signWeight (σ j₀) * a j₀ + Real.signWeight (σ j₁) * a j₁ +
          Real.signWeight (σ j₂) * a j₂ := by
      rw [Finset.sum_insert (by simp [hj₀₁, hj₀₂]),
        Finset.sum_insert (by simp [hj₁₂]), Finset.sum_singleton, add_assoc]
    rw [hT]
  have hhead_ge : a j₁ + a j₂ - a j₀ ≤
      Real.signWeight (σ j₀) * a j₀ + Real.signWeight (σ j₁) * a j₁ +
        Real.signWeight (σ j₂) * a j₂ := by
    have ha₀_pos : 0 < a j₀ := ha_pos j₀
    have ha₁_le : a j₁ ≤ a j₀ := ha_anti (by simp [j₀, j₁])
    have ha₂_le : a j₂ ≤ a j₀ := ha_anti (by simp [j₀, j₂])
    rcases hσ with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · rw [h0, h1, Real.signWeight_true, one_mul, one_mul]
      cases σ j₂ <;> simp <;> linarith
    · rw [h0, h2, Real.signWeight_true, one_mul, one_mul]
      cases σ j₁ <;> simp <;> linarith
    · rw [h1, h2, Real.signWeight_true, one_mul, one_mul]
      cases σ j₀ <;> simp <;> linarith
  have htail_eq : (∑ k ∈ Finset.univ \ T, a k) =
      ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    dsimp only [T, j₀, j₁, j₂]
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or, Finset.mem_filter, Fin.ext_iff]
    omega
  have htail_ge : -(∑ k ∈ Finset.univ \ T, a k) ≤
      ∑ k ∈ Finset.univ \ T, Real.signWeight (σ k) * a k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    cases h : σ k
    · simp
    · simp only [Real.signWeight_true, one_mul, neg_le_self_iff]
      exact (ha_pos k).le
  linarith

/-- **Sign equivalence**: under the three-dominant-frequencies hypothesis,
`0 < Real.borweinFreq a σ` holds if and only if at least two of `σ 0, σ 1, σ 2` are `true`. -/
theorem borweinFreq_pos_iff_two_of_three {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha_pos : ∀ j : Fin n, 0 < a j) (ha_anti : Antitone a)
    (h_dom : ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) <
      a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨0, by omega⟩)
    (σ : Fin n → Bool) :
    0 < Real.borweinFreq a σ ↔
      ((σ ⟨0, by omega⟩ = true ∧ σ ⟨1, by omega⟩ = true) ∨
       (σ ⟨0, by omega⟩ = true ∧ σ ⟨2, by omega⟩ = true) ∨
       (σ ⟨1, by omega⟩ = true ∧ σ ⟨2, by omega⟩ = true)) := by
  constructor
  · intro hpos
    by_contra hnot
    have hnot_two : twoOfThree hn (fun j ↦ !σ j) := (twoOfThree_not_iff hn σ).mpr hnot
    have hpos_neg := borweinFreq_pos_of_twoOfThree hn a ha_pos ha_anti h_dom (fun j ↦ !σ j) hnot_two
    rw [Real.borweinFreq_not] at hpos_neg
    linarith
  · intro htwo
    exact borweinFreq_pos_of_twoOfThree hn a ha_pos ha_anti h_dom σ htwo

/-- **Sign equivalence in `SignType.sign` form**:
`SignType.sign (borweinFreq a σ) = SignType.sign (signWeight (σ 0) + signWeight (σ 1) +
signWeight (σ 2))`. -/
theorem sign_borweinFreq_eq_sign_sum_three {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha_pos : ∀ j : Fin n, 0 < a j) (ha_anti : Antitone a)
    (h_dom : ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) <
      a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨0, by omega⟩)
    (σ : Fin n → Bool) :
    SignType.sign (Real.borweinFreq a σ) =
      SignType.sign (Real.signWeight (σ ⟨0, by omega⟩) +
        Real.signWeight (σ ⟨1, by omega⟩) + Real.signWeight (σ ⟨2, by omega⟩)) := by
  by_cases htwo : twoOfThree hn σ
  · have hpos1 : 0 < Real.borweinFreq a σ :=
      (borweinFreq_pos_iff_two_of_three hn a ha_pos ha_anti h_dom σ).mpr htwo
    have hpos2 : 0 < Real.signWeight (σ ⟨0, by omega⟩) +
        Real.signWeight (σ ⟨1, by omega⟩) + Real.signWeight (σ ⟨2, by omega⟩) := by
      dsimp only [twoOfThree] at htwo
      cases h0 : σ ⟨0, by omega⟩ <;> cases h1 : σ ⟨1, by omega⟩ <;>
        cases h2 : σ ⟨2, by omega⟩ <;> simp_all; norm_num
    rw [_root_.sign_pos hpos1, _root_.sign_pos hpos2]
  · have hnot_two : twoOfThree hn (fun j ↦ !σ j) := (twoOfThree_not_iff hn σ).mpr htwo
    have hpos_neg : 0 < Real.borweinFreq a (fun j ↦ !σ j) :=
      borweinFreq_pos_of_twoOfThree hn a ha_pos ha_anti h_dom (fun j ↦ !σ j) hnot_two
    rw [Real.borweinFreq_not] at hpos_neg
    have hneg1 : Real.borweinFreq a σ < 0 := by linarith
    have hneg2 : Real.signWeight (σ ⟨0, by omega⟩) +
        Real.signWeight (σ ⟨1, by omega⟩) + Real.signWeight (σ ⟨2, by omega⟩) < 0 := by
      dsimp only [twoOfThree] at htwo
      cases h0 : σ ⟨0, by omega⟩ <;> cases h1 : σ ⟨1, by omega⟩ <;>
        cases h2 : σ ⟨2, by omega⟩ <;> simp_all; norm_num
    rw [_root_.sign_neg hneg1, _root_.sign_neg hneg2]

/-- **Inclusion-exclusion decomposition**: for any weight
`f : (Fin n → Bool) → ℝ`, summing over `0 < Real.borweinFreq a σ` decomposes as
`S₁₂ + S₁₃ + S₂₃ - 2 * S₁₂₃`. -/
theorem sum_pos_borweinFreq_eq_incl_excl {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha_pos : ∀ j : Fin n, 0 < a j) (ha_anti : Antitone a)
    (h_dom : ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) <
      a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨0, by omega⟩)
    (f : (Fin n → Bool) → ℝ) :
    (∑ σ : Fin n → Bool, if 0 < Real.borweinFreq a σ then f σ else 0) =
      (∑ σ ∈ Finset.univ.filter
        (fun σ : Fin n → Bool ↦ σ ⟨0, by omega⟩ = true ∧ σ ⟨1, by omega⟩ = true), f σ) +
      (∑ σ ∈ Finset.univ.filter
        (fun σ : Fin n → Bool ↦ σ ⟨0, by omega⟩ = true ∧ σ ⟨2, by omega⟩ = true), f σ) +
      (∑ σ ∈ Finset.univ.filter
        (fun σ : Fin n → Bool ↦ σ ⟨1, by omega⟩ = true ∧ σ ⟨2, by omega⟩ = true), f σ) -
      2 * (∑ σ ∈ Finset.univ.filter
        (fun σ : Fin n → Bool ↦
          σ ⟨0, by omega⟩ = true ∧ σ ⟨1, by omega⟩ = true ∧ σ ⟨2, by omega⟩ = true), f σ) := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [borweinFreq_pos_iff_two_of_three hn a ha_pos ha_anti h_dom σ]
  cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;> cases σ ⟨2, by omega⟩ <;> simp; ring

/-! ### Multinomial Evaluations of Pair and Triple Sign Sums -/

private lemma borweinFreq_pow_mul_parity_eq_multinomial {n : ℕ} (a : Fin n → ℝ)
    (σ : Fin n → Bool) :
    Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
        (Nat.multinomial Finset.univ p : ℝ) * (∏ k : Fin n, a k ^ p k) *
          (∏ k : Fin n, Real.signWeight (σ k) ^ (p k + 1)) := by
  rw [Real.borweinFreq_apply, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.borweinParity_apply, mul_assoc, mul_assoc (↑(Nat.multinomial Finset.univ p) : ℝ)]
  congr 1
  have hprod : (∏ k : Fin n, Real.signWeight (σ k) ^ p k) *
      (∏ k : Fin n, Real.signWeight (σ k)) =
      ∏ k : Fin n, Real.signWeight (σ k) ^ (p k + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring
  rw [Finset.prod_congr rfl (fun k _ ↦ mul_pow (Real.signWeight (σ k)) (a k) (p k)),
    Finset.prod_mul_distrib, mul_right_comm, hprod, mul_comm]

/-- Multinomial evaluation of the pair sign sum $\mathcal{S}_{uv}$ via odd-parity multinomial
cancellation for any two distinct indices `u ≠ v` in `Fin n` (`2 ≤ n`). -/
theorem sum_borweinFreq_pow_mul_parity_pair_true {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    {u v : Fin n} (huv : u ≠ v) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ u = true ∧ σ v = true),
        Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ) =
      (2 : ℝ) ^ (n - 2) * (Nat.factorial (n - 1) : ℝ) * (a u + a v) *
        ∏ k ∈ Finset.univ \ ({u, v} : Finset (Fin n)), a k := by
  classical
  have hn2 : (n - 2) + 1 = n - 1 := by omega
  let T : Finset (Fin n) := {u, v}
  let R : Finset (Fin n) := Finset.univ \ T
  have hT_card : T.card = 2 := Finset.card_pair huv
  have hR_card : R.card = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT_card]
  have huniv : (Finset.univ : Finset (Fin n)) = T ∪ R :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
  have hdisj : Disjoint T R := disjoint_sdiff_self_right
  let A : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun σ : Fin n → Bool ↦ σ u = true ∧ σ v = true)
  have hfilter : A = Finset.univ.filter (fun σ : Fin n → Bool ↦ ∀ k ∈ T, σ k = true) := by
    ext σ
    simp [A, T]
  let p₁ : Fin n → ℕ := fun k ↦ if k = u then 1 else if k = v then 0 else 1
  let p₂ : Fin n → ℕ := fun k ↦ if k = u then 0 else if k = v then 1 else 1
  have hp₁₂ : p₁ ≠ p₂ := by
    intro h
    have := congr_fun h u
    simp [p₁, p₂] at this
  have hp₁_sum : (∑ k : Fin n, p₁ k) = n - 1 := by
    rw [huniv, Finset.sum_union hdisj, Finset.sum_pair huv]
    have hR1 : (∑ k ∈ R, p₁ k) = n - 2 := by
      have hcon : (∑ k ∈ R, p₁ k) = ∑ _k ∈ R, (1 : ℕ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkT : k ∉ T := (Finset.mem_sdiff.mp hk).2
          have hku : k ≠ u := fun h ↦ hkT (by simp [T, h])
          have hkv : k ≠ v := fun h ↦ hkT (by simp [T, h])
          simp [p₁, hku, hkv]
      rw [hcon, Finset.sum_const, smul_eq_mul, mul_one, hR_card]
    have hp₁u : p₁ u = 1 := by simp [p₁]
    have hp₁v : p₁ v = 0 := by simp [p₁, huv.symm]
    rw [hp₁u, hp₁v, hR1]
    omega
  have hp₂_sum : (∑ k : Fin n, p₂ k) = n - 1 := by
    rw [huniv, Finset.sum_union hdisj, Finset.sum_pair huv]
    have hR1 : (∑ k ∈ R, p₂ k) = n - 2 := by
      have hcon : (∑ k ∈ R, p₂ k) = ∑ _k ∈ R, (1 : ℕ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkT : k ∉ T := (Finset.mem_sdiff.mp hk).2
          have hku : k ≠ u := fun h ↦ hkT (by simp [T, h])
          simp [p₂, hku]
      rw [hcon, Finset.sum_const, smul_eq_mul, mul_one, hR_card]
    have hp₂u : p₂ u = 0 := by simp [p₂]
    have hp₂v : p₂ v = 1 := by simp [p₂, huv.symm]
    rw [hp₂u, hp₂v, hR1]
    omega
  have hp₁_odd : ∀ k ∉ T, Odd (p₁ k) := by
    intro k hk
    have hku : k ≠ u := fun h ↦ hk (by simp [T, h])
    have hkv : k ≠ v := fun h ↦ hk (by simp [T, h])
    simp only [p₁, hku, hkv, ↓reduceIte]
    exact odd_one
  have hp₂_odd : ∀ k ∉ T, Odd (p₂ k) := by
    intro k hk
    have hku : k ≠ u := fun h ↦ hk (by simp [T, h])
    simp only [p₂, hku, ↓reduceIte]
    split_ifs
    · exact odd_one
    · exact odd_one
  let term : (Fin n → ℕ) → ℝ := fun p ↦
    (Nat.multinomial Finset.univ p : ℝ) * (∏ k : Fin n, a k ^ p k) *
      (if ∀ k ∉ T, Odd (p k) then (2 : ℝ) ^ (n - 2) else 0)
  have huniq : ∀ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
      p ≠ p₁ → p ≠ p₂ → term p = 0 := by
    intro p hp hne1 hne2
    by_cases hodd : ∀ k ∉ T, Odd (p k)
    · exfalso
      have hsum_p : (∑ k : Fin n, p k) = n - 1 := (Finset.mem_piAntidiag.mp hp).1
      have hge1 : ∀ k ∈ R, 1 ≤ p k := fun k hk ↦ (hodd k (Finset.mem_sdiff.mp hk).2).pos
      have heven : ∀ k ∈ R, Even (p k - 1) := fun k hk ↦ by
        rcases hodd k (Finset.mem_sdiff.mp hk).2 with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hR_split : (∑ k ∈ R, p k) = (∑ k ∈ R, (p k - 1)) + (n - 2) := by
        have hcon : (∑ k ∈ R, p k) = ∑ k ∈ R, ((p k - 1) + 1) :=
          Finset.sum_congr rfl fun k hk ↦ (Nat.sub_add_cancel (hge1 k hk)).symm
        rw [hcon, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hR_card]
      have hsplit_p : p u + p v + ∑ k ∈ R, p k = n - 1 := by
        rw [huniv, Finset.sum_union hdisj, Finset.sum_pair huv] at hsum_p
        exact hsum_p
      have htotal1 : p u + p v + ∑ k ∈ R, (p k - 1) = 1 := by linarith
      have hs_even : Even (∑ k ∈ R, (p k - 1)) := Finset.even_sum (fun k ↦ p k - 1) heven
      rcases hs_even with ⟨r, hr⟩
      have hr0 : r = 0 := by omega
      have hs0 : (∑ k ∈ R, (p k - 1)) = 0 := by omega
      have hpuv1 : p u + p v = 1 := by omega
      have hp_rest : ∀ k ∈ R, p k = 1 := fun k hk ↦ by
        have hsub0 : p k - 1 = 0 := (Finset.sum_eq_zero_iff.mp hs0) k hk
        have hk1 := hge1 k hk
        omega
      rcases Nat.add_eq_one_iff.mp hpuv1 with ⟨hpu, hpv⟩ | ⟨hpu, hpv⟩
      · apply hne2
        ext k
        by_cases hku : k = u
        · rw [hku]
          simp [p₂, hpu]
        · by_cases hkv : k = v
          · rw [hkv]
            simp [p₂, huv.symm, hpv]
          · have hkR : k ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, by simp [T, hku, hkv]⟩
            simp [p₂, hku, hp_rest k hkR]
      · apply hne1
        ext k
        by_cases hku : k = u
        · rw [hku]
          simp [p₁, hpu]
        · by_cases hkv : k = v
          · rw [hkv]
            simp [p₁, huv.symm, hpv]
          · have hkR : k ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, by simp [T, hku, hkv]⟩
            simp [p₁, hku, hkv, hp_rest k hkR]
    · simp [term, hodd]
  have hsum_eq :
      (∑ σ ∈ A, Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ) =
        term p₁ + term p₂ := by
    calc
      (∑ σ ∈ A, Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ)
          = ∑ σ ∈ A, ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
              (Nat.multinomial Finset.univ p : ℝ) * (∏ k : Fin n, a k ^ p k) *
                (∏ k : Fin n, Real.signWeight (σ k) ^ (p k + 1)) :=
            Finset.sum_congr rfl fun σ _ ↦ borweinFreq_pow_mul_parity_eq_multinomial a σ
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
            (Nat.multinomial Finset.univ p : ℝ) * (∏ k : Fin n, a k ^ p k) *
              ∑ σ ∈ A, ∏ k : Fin n, Real.signWeight (σ k) ^ (p k + 1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1), term p := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [hfilter, Real.sum_borweinParity_mul_pow_eq_ite_odd n T p, hT_card]
      _ = term p₁ + term p₂ :=
            Finset.sum_eq_add p₁ p₂ hp₁₂ (fun p hp ⟨h1, h2⟩ ↦ huniq p hp h1 h2)
              (by simp [hp₁_sum]) (by simp [hp₂_sum])
  have hmult₁ : Nat.multinomial Finset.univ p₁ = Nat.factorial (n - 1) := by
    rw [Nat.multinomial, hp₁_sum]
    have hprod1 : (∏ k : Fin n, (p₁ k)!) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        by_cases hku : k = u
        · subst hku; simp [p₁]
        · by_cases hkv : k = v
          · subst hkv; simp [p₁, huv.symm]
          · simp [p₁, hku, hkv]
    rw [hprod1, Nat.div_one]
  have hmult₂ : Nat.multinomial Finset.univ p₂ = Nat.factorial (n - 1) := by
    rw [Nat.multinomial, hp₂_sum]
    have hprod1 : (∏ k : Fin n, (p₂ k)!) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        by_cases hku : k = u
        · subst hku; simp [p₂]
        · simp [p₂, hku]
    rw [hprod1, Nat.div_one]
  have hprod₁ : (∏ k : Fin n, a k ^ p₁ k) = a u * ∏ k ∈ R, a k := by
    have hRprod : (∏ k ∈ R, a k ^ p₁ k) = ∏ k ∈ R, a k :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hkT : k ∉ T := (Finset.mem_sdiff.mp hk).2
        have hku : k ≠ u := fun h ↦ hkT (by simp [T, h])
        have hkv : k ≠ v := fun h ↦ hkT (by simp [T, h])
        simp [p₁, hku, hkv]
    have hp₁u : a u ^ p₁ u = a u := by simp [p₁]
    have hp₁v : a v ^ p₁ v = 1 := by simp [p₁, huv.symm]
    rw [huniv, Finset.prod_union hdisj, Finset.prod_pair huv, hp₁u, hp₁v, hRprod, mul_one]
  have hprod₂ : (∏ k : Fin n, a k ^ p₂ k) = a v * ∏ k ∈ R, a k := by
    have hRprod : (∏ k ∈ R, a k ^ p₂ k) = ∏ k ∈ R, a k :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hkT : k ∉ T := (Finset.mem_sdiff.mp hk).2
        have hku : k ≠ u := fun h ↦ hkT (by simp [T, h])
        simp [p₂, hku]
    have hp₂u : a u ^ p₂ u = 1 := by simp [p₂]
    have hp₂v : a v ^ p₂ v = a v := by simp [p₂, huv.symm]
    rw [huniv, Finset.prod_union hdisj, Finset.prod_pair huv, hp₂u, hp₂v, hRprod, one_mul]
  have hterm₁ : term p₁ =
      (Nat.factorial (n - 1) : ℝ) * (a u * ∏ k ∈ R, a k) * (2 : ℝ) ^ (n - 2) := by
    dsimp only [term]
    rw [ite_eq_left hp₁_odd, hmult₁, hprod₁]
  have hterm₂ : term p₂ =
      (Nat.factorial (n - 1) : ℝ) * (a v * ∏ k ∈ R, a k) * (2 : ℝ) ^ (n - 2) := by
    dsimp only [term]
    rw [ite_eq_left hp₂_odd, hmult₂, hprod₂]
  rw [hsum_eq, hterm₁, hterm₂]
  ring

private def pTripleA {n : ℕ} (T : Finset (Fin n)) (k₀ : Fin n) : Fin n → ℕ :=
  fun k ↦ if k = k₀ then 3 else if k ∈ T then 0 else 1

private def pTripleB {n : ℕ} (j₀ j₁ j₂ : Fin n) (q₀ q₁ q₂ : ℕ) : Fin n → ℕ :=
  fun k ↦ if k = j₀ then q₀ else if k = j₁ then q₁ else if k = j₂ then q₂ else 1

private lemma pTripleA_injOn {n : ℕ} (T : Finset (Fin n)) :
    Set.InjOn (pTripleA T) (Finset.univ \ T : Finset (Fin n)) := by
  intro k₁ hk₁ k₂ _ h
  have hk₁T : k₁ ∉ T := (Finset.mem_sdiff.mp hk₁).2
  have hev := congr_fun h k₁
  simp only [pTripleA, ↓reduceIte, hk₁T] at hev
  split_ifs at hev with hk
  · exact hk
  · omega

private lemma nat_triple_sum_eq_two {x y z : ℕ} (h : x + y + z = 2) :
    (x = 2 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 2 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 2) ∨
    (x = 1 ∧ y = 1 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 1) ∨ (x = 0 ∧ y = 1 ∧ z = 1) := by
  omega

/-- Multinomial evaluation of the triple sign sum $\mathcal{S}_{123}$
for any `n ≥ 3` and `a : Fin n → ℝ`. -/
theorem sum_borweinFreq_pow_mul_parity_triple_true {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) :
    (∑ σ ∈ Finset.univ.filter
        (fun σ : Fin n → Bool ↦
          σ ⟨0, by omega⟩ = true ∧ σ ⟨1, by omega⟩ = true ∧ σ ⟨2, by omega⟩ = true),
        Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ) =
      (2 : ℝ) ^ (n - 3) * (Nat.factorial (n - 1) : ℝ) *
        (∏ k ∈ Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)),
          a k) *
        ((1 / 6 : ℝ) *
          (∑ k ∈ Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)),
            a k ^ 2) +
          (1 / 2 : ℝ) * (a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩) ^ 2) := by
  classical
  have hn3 : (n - 3) + 2 = n - 1 := by omega
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  let j₂ : Fin n := ⟨2, by omega⟩
  let T : Finset (Fin n) := {j₀, j₁, j₂}
  let R : Finset (Fin n) := Finset.univ \ T
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hj₀₂ : j₀ ≠ j₂ := by simp [j₀, j₂, Fin.ext_iff]
  have hj₁₂ : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
  have hj₀T : j₀ ∈ T := by simp [T]
  have hj₁T : j₁ ∈ T := by simp [T]
  have hj₂T : j₂ ∈ T := by simp [T]
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hj₀₁, hj₀₂]), Finset.card_pair hj₁₂]
  have hR_card : R.card = n - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT_card]
  have huniv : (Finset.univ : Finset (Fin n)) = T ∪ R :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
  have hdisj : Disjoint T R := disjoint_sdiff_self_right
  have hsum_split : ∀ p : Fin n → ℕ,
      (∑ k : Fin n, p k) = p j₀ + p j₁ + p j₂ + ∑ k ∈ R, p k := by
    intro p
    rw [huniv, Finset.sum_union hdisj,
      Finset.sum_insert (by simp [hj₀₁, hj₀₂]), Finset.sum_pair hj₁₂]
    ring
  let A : Finset (Fin n → Bool) := Finset.univ.filter
    (fun σ : Fin n → Bool ↦ σ j₀ = true ∧ σ j₁ = true ∧ σ j₂ = true)
  have hfilter : A = Finset.univ.filter (fun σ : Fin n → Bool ↦ ∀ k ∈ T, σ k = true) := by
    ext σ
    simp [A, T]
  let P_A : Finset (Fin n → ℕ) := R.image (pTripleA T)
  let b₂₀₀ := pTripleB j₀ j₁ j₂ 2 0 0
  let b₀₂₀ := pTripleB j₀ j₁ j₂ 0 2 0
  let b₀₀₂ := pTripleB j₀ j₁ j₂ 0 0 2
  let b₁₁₀ := pTripleB j₀ j₁ j₂ 1 1 0
  let b₁₀₁ := pTripleB j₀ j₁ j₂ 1 0 1
  let b₀₁₁ := pTripleB j₀ j₁ j₂ 0 1 1
  let P_B : Finset (Fin n → ℕ) := {b₂₀₀, b₀₂₀, b₀₀₂, b₁₁₀, b₁₀₁, b₀₁₁}
  have hpA_mem : ∀ k₀ ∈ R,
      pTripleA T k₀ ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1) := by
    intro k₀ hk₀
    have hk₀T : k₀ ∉ T := (Finset.mem_sdiff.mp hk₀).2
    have hsum : (∑ k : Fin n, pTripleA T k₀ k) = n - 1 := by
      rw [hsum_split]
      have h0 : pTripleA T k₀ j₀ = 0 := by
        simp [pTripleA, ne_of_mem_of_not_mem hj₀T hk₀T, hj₀T]
      have h1 : pTripleA T k₀ j₁ = 0 := by
        simp [pTripleA, ne_of_mem_of_not_mem hj₁T hk₀T, hj₁T]
      have h2 : pTripleA T k₀ j₂ = 0 := by
        simp [pTripleA, ne_of_mem_of_not_mem hj₂T hk₀T, hj₂T]
      have hR_sum : (∑ k ∈ R, pTripleA T k₀ k) = (n - 3) + 2 := by
        rw [← Finset.add_sum_erase R _ hk₀]
        have hk₀_val : pTripleA T k₀ k₀ = 3 := by simp [pTripleA]
        have herase : (∑ k ∈ R.erase k₀, pTripleA T k₀ k) =
            ∑ _k ∈ R.erase k₀, (1 : ℕ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
            have hkT : k ∉ T := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk).2).2
            simp [pTripleA, hne, hkT]
        rw [hk₀_val, herase, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem hk₀, hR_card]
        have hpos : 1 ≤ n - 3 := hR_card ▸ Finset.card_pos.mpr ⟨k₀, hk₀⟩
        have hsub1 : (n - 3 - 1) + 1 = n - 3 := Nat.sub_add_cancel hpos
        linarith
      rw [h0, h1, h2, hR_sum]
      linarith
    simp [hsum]
  have hpB_mem : ∀ q₀ q₁ q₂ : ℕ, q₀ + q₁ + q₂ = 2 →
      pTripleB j₀ j₁ j₂ q₀ q₁ q₂ ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1) := by
    intro q₀ q₁ q₂ hq
    have hsum : (∑ k : Fin n, pTripleB j₀ j₁ j₂ q₀ q₁ q₂ k) = n - 1 := by
      rw [hsum_split]
      have hR1 : (∑ k ∈ R, pTripleB j₀ j₁ j₂ q₀ q₁ q₂ k) = n - 3 := by
        have hcon : (∑ k ∈ R, pTripleB j₀ j₁ j₂ q₀ q₁ q₂ k) = ∑ _k ∈ R, (1 : ℕ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkT : k ∉ T := (Finset.mem_sdiff.mp hk).2
            have hk0 : k ≠ j₀ := fun h ↦ hkT (h ▸ hj₀T)
            have hk1 : k ≠ j₁ := fun h ↦ hkT (h ▸ hj₁T)
            have hk2 : k ≠ j₂ := fun h ↦ hkT (h ▸ hj₂T)
            simp [pTripleB, hk0, hk1, hk2]
        rw [hcon, Finset.sum_const, smul_eq_mul, mul_one, hR_card]
      have hp0 : pTripleB j₀ j₁ j₂ q₀ q₁ q₂ j₀ = q₀ := by simp [pTripleB]
      have hp1 : pTripleB j₀ j₁ j₂ q₀ q₁ q₂ j₁ = q₁ := by simp [pTripleB, hj₀₁.symm]
      have hp2 : pTripleB j₀ j₁ j₂ q₀ q₁ q₂ j₂ = q₂ := by
        simp [pTripleB, hj₀₂.symm, hj₁₂.symm]
      rw [hp0, hp1, hp2, hR1]
      linarith
    simp [hsum]
  have hsub : P_A ∪ P_B ⊆ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1) := by
    refine Finset.union_subset ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨k₀, hk₀, rfl⟩
      exact hpA_mem k₀ hk₀
    · intro p hp
      simp only [P_B, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hpB_mem _ _ _ (by decide)
  let term : (Fin n → ℕ) → ℝ := fun p ↦
    (Nat.multinomial Finset.univ p : ℝ) * (∏ k : Fin n, a k ^ p k) *
      (if ∀ k ∉ T, Odd (p k) then (2 : ℝ) ^ (n - 3) else 0)
  have hzero_outside : ∀ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
      p ∉ P_A ∪ P_B → term p = 0 := by
    intro p hp hpnot
    by_cases hodd : ∀ k ∉ T, Odd (p k)
    · exfalso
      apply hpnot
      have hsum_p : (∑ k : Fin n, p k) = n - 1 := (Finset.mem_piAntidiag.mp hp).1
      have hge1 : ∀ k ∈ R, 1 ≤ p k := fun k hk ↦ (hodd k (Finset.mem_sdiff.mp hk).2).pos
      have heven : ∀ k ∈ R, Even (p k - 1) := fun k hk ↦ by
        rcases hodd k (Finset.mem_sdiff.mp hk).2 with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      have hR_split : (∑ k ∈ R, p k) = (∑ k ∈ R, (p k - 1)) + (n - 3) := by
        have hcon : (∑ k ∈ R, p k) = ∑ k ∈ R, ((p k - 1) + 1) :=
          Finset.sum_congr rfl fun k hk ↦ (Nat.sub_add_cancel (hge1 k hk)).symm
        rw [hcon, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hR_card]
      have htotal2 : p j₀ + p j₁ + p j₂ + ∑ k ∈ R, (p k - 1) = 2 := by
        have hs := hsum_split p
        linarith
      have hs_even : Even (∑ k ∈ R, (p k - 1)) := Finset.even_sum (fun k ↦ p k - 1) heven
      rcases hs_even with ⟨r, hr⟩
      have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with rfl | rfl
      · have hs0 : (∑ k ∈ R, (p k - 1)) = 0 := by omega
        have hp_rest : ∀ k ∈ R, p k = 1 := fun k hk ↦ by
          have hsub0 : p k - 1 = 0 := (Finset.sum_eq_zero_iff.mp hs0) k hk
          have hk1 := hge1 k hk
          omega
        have hp_eq : p = pTripleB j₀ j₁ j₂ (p j₀) (p j₁) (p j₂) := by
          ext k
          by_cases hk0 : k = j₀
          · subst hk0; simp [pTripleB]
          · by_cases hk1 : k = j₁
            · subst hk1; simp [pTripleB, hj₀₁.symm]
            · by_cases hk2 : k = j₂
              · subst hk2; simp [pTripleB, hj₀₂.symm, hj₁₂.symm]
              · have hkR : k ∈ R := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ k, by simp [T, hk0, hk1, hk2]⟩
                simp [pTripleB, hk0, hk1, hk2, hp_rest k hkR]
        refine Finset.mem_union_right _ ?_
        rw [hp_eq]
        have hq_cases := nat_triple_sum_eq_two (by omega : p j₀ + p j₁ + p j₂ = 2)
        rcases hq_cases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          simp [h0, h1, h2, P_B, b₂₀₀, b₀₂₀, b₀₀₂, b₁₁₀, b₁₀₁, b₀₁₁]
      · have hs2 : (∑ k ∈ R, (p k - 1)) = 2 := by omega
        have hp0 : p j₀ = 0 ∧ p j₁ = 0 ∧ p j₂ = 0 := by omega
        have hex : ∃ k₀ ∈ R, p k₀ - 1 ≠ 0 := by
          by_contra! h
          have : (∑ k ∈ R, (p k - 1)) = 0 := Finset.sum_eq_zero h
          omega
        obtain ⟨k₀, hk₀, hk₀_ne⟩ := hex
        have hk₀_le : p k₀ - 1 ≤ 2 :=
          hs2 ▸ Finset.single_le_sum (f := fun k ↦ p k - 1) (fun _ _ ↦ Nat.zero_le _) hk₀
        rcases heven k₀ hk₀ with ⟨m, hm⟩
        have hm1 : m = 1 := by omega
        have hpk₀ : p k₀ = 3 := by omega
        have herase0 : (∑ k ∈ R.erase k₀, (p k - 1)) = 0 := by
          have hadd := Finset.add_sum_erase R (fun k ↦ p k - 1) hk₀
          omega
        have hp_rest : ∀ k ∈ R.erase k₀, p k = 1 := fun k hk ↦ by
          have hsub0 : p k - 1 = 0 := (Finset.sum_eq_zero_iff.mp herase0) k hk
          have hk1 := hge1 k (Finset.mem_erase.mp hk).2
          omega
        have hk₀T : k₀ ∉ T := (Finset.mem_sdiff.mp hk₀).2
        have hp_eq : p = pTripleA T k₀ := by
          ext k
          by_cases hk : k = k₀
          · subst hk; simp [pTripleA, hpk₀]
          · by_cases hkT : k ∈ T
            · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hkT
              rcases hkT with rfl | rfl | rfl <;>
                simp [pTripleA, hk, hj₀T, hj₁T, hj₂T, hp0]
            · have hkR : k ∈ R.erase k₀ := Finset.mem_erase.mpr
                ⟨hk, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkT⟩⟩
              simp [pTripleA, hk, hkT, hp_rest k hkR]
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k₀, hk₀, hp_eq.symm⟩)
    · simp [term, hodd]
  have hdisj_AB : Disjoint P_A P_B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_image.mp hpA with ⟨k₀, hk₀, rfl⟩
    have hk₀T : k₀ ∉ T := (Finset.mem_sdiff.mp hk₀).2
    have hk₀0 : j₀ ≠ k₀ := ne_of_mem_of_not_mem hj₀T hk₀T
    have hk₀1 : j₁ ≠ k₀ := ne_of_mem_of_not_mem hj₁T hk₀T
    have hk₀2 : j₂ ≠ k₀ := ne_of_mem_of_not_mem hj₂T hk₀T
    have hsumA : pTripleA T k₀ j₀ + pTripleA T k₀ j₁ + pTripleA T k₀ j₂ = 0 := by
      simp [pTripleA, hk₀0, hk₀1, hk₀2, hj₀T, hj₁T, hj₂T]
    simp only [P_B, Finset.mem_insert, Finset.mem_singleton] at hpB
    rcases hpB with h | h | h | h | h | h <;>
      have h0 := congr_fun h j₀ <;>
      have h1 := congr_fun h j₁ <;>
      have h2 := congr_fun h j₂ <;>
      dsimp only [b₂₀₀, b₀₂₀, b₀₀₂, b₁₁₀, b₁₀₁, b₀₁₁] at h0 h1 h2 <;>
      simp [pTripleB, hj₀₁.symm, hj₀₂.symm, hj₁₂.symm] at h0 h1 h2 <;>
      omega
  have hsum_PA :
      (∑ p ∈ P_A, term p) =
        (2 : ℝ) ^ (n - 3) * (Nat.factorial (n - 1) : ℝ) * (∏ k ∈ R, a k) *
          ((1 / 6 : ℝ) * ∑ k ∈ R, a k ^ 2) := by
    rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h ↦ pTripleA_injOn T hk₁ hk₂ h)]
    have htermA : ∀ k₀ ∈ R, term (pTripleA T k₀) =
        (2 : ℝ) ^ (n - 3) * (Nat.factorial (n - 1) : ℝ) * (∏ k ∈ R, a k) *
          ((1 / 6 : ℝ) * a k₀ ^ 2) := by
      intro k₀ hk₀
      have hk₀T : k₀ ∉ T := (Finset.mem_sdiff.mp hk₀).2
      have hp_mem := hpA_mem k₀ hk₀
      have hsumA : (∑ k : Fin n, pTripleA T k₀ k) = n - 1 :=
        (Finset.mem_piAntidiag.mp hp_mem).1
      have hoddA : ∀ k ∉ T, Odd (pTripleA T k₀ k) := by
        intro k hk
        by_cases hkk₀ : k = k₀
        · subst hkk₀
          simp only [pTripleA, ↓reduceIte]
          exact ⟨1, by norm_num⟩
        · simp only [pTripleA, hkk₀, hk, ↓reduceIte]
          exact odd_one
      have hmultA : (Nat.multinomial Finset.univ (pTripleA T k₀) : ℝ) =
          (Nat.factorial (n - 1) : ℝ) / 6 := by
        have hnat : Nat.multinomial Finset.univ (pTripleA T k₀) = Nat.factorial (n - 1) / 6 := by
          rw [Nat.multinomial, hsumA]
          have hprod_fact : (∏ k : Fin n, (pTripleA T k₀ k)!) = 6 := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
            have hk₀f : (pTripleA T k₀ k₀)! = 6 := by simp [pTripleA, Nat.factorial]
            have hrestf : (∏ k ∈ Finset.univ.erase k₀, (pTripleA T k₀ k)!) = 1 :=
              Finset.prod_eq_one fun k hk ↦ by
                have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
                by_cases hkT : k ∈ T <;> simp [pTripleA, hne, hkT]
            rw [hk₀f, hrestf, mul_one]
          rw [hprod_fact]
        have hdvd : 6 ∣ Nat.factorial (n - 1) := by
          have hRpos : 1 ≤ n - 3 := hR_card ▸ Finset.card_pos.mpr ⟨k₀, hk₀⟩
          have h3le : 3 ≤ n - 1 := by omega
          have h6 : 6 = Nat.factorial 3 := by decide
          rw [h6]
          exact Nat.factorial_dvd_factorial h3le
        rw [hnat, Nat.cast_div hdvd (by norm_num)]
        norm_num
      have hprodA : (∏ k : Fin n, a k ^ pTripleA T k₀ k) = (∏ k ∈ R, a k) * a k₀ ^ 2 := by
        rw [huniv, Finset.prod_union hdisj]
        have hT1 : (∏ k ∈ T, a k ^ pTripleA T k₀ k) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            have hne : k ≠ k₀ := ne_of_mem_of_not_mem hk hk₀T
            simp [pTripleA, hne, hk]
        have hRprod : (∏ k ∈ R, a k ^ pTripleA T k₀ k) = (∏ k ∈ R, a k) * a k₀ ^ 2 := by
          rw [← Finset.mul_prod_erase R _ hk₀, ← Finset.mul_prod_erase R a hk₀]
          have hk₀a : a k₀ ^ pTripleA T k₀ k₀ = a k₀ ^ 3 := by simp [pTripleA]
          have hrest : (∏ k ∈ R.erase k₀, a k ^ pTripleA T k₀ k) = ∏ k ∈ R.erase k₀, a k :=
            Finset.prod_congr rfl fun k hk ↦ by
              have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
              have hkT : k ∉ T := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk).2).2
              simp [pTripleA, hne, hkT]
          rw [hk₀a, hrest]
          ring
        rw [hT1, one_mul, hRprod]
      dsimp only [term]
      rw [ite_eq_left hoddA, hmultA, hprodA]
      ring
    rw [Finset.sum_congr rfl htermA, ← Finset.mul_sum, ← Finset.mul_sum]
  have htermB_eval : ∀ q₀ q₁ q₂ : ℕ, q₀ + q₁ + q₂ = 2 →
      term (pTripleB j₀ j₁ j₂ q₀ q₁ q₂) =
        (2 : ℝ) ^ (n - 3) * (Nat.factorial (n - 1) : ℝ) * (∏ k ∈ R, a k) *
          ((a j₀ ^ q₀ * a j₁ ^ q₁ * a j₂ ^ q₂) / ((q₀ ! : ℝ) * (q₁ ! : ℝ) * (q₂ ! : ℝ))) := by
    intro q₀ q₁ q₂ hq
    let p := pTripleB j₀ j₁ j₂ q₀ q₁ q₂
    have hp_mem := hpB_mem q₀ q₁ q₂ hq
    have hsumB : (∑ k : Fin n, p k) = n - 1 := (Finset.mem_piAntidiag.mp hp_mem).1
    have hoddB : ∀ k ∉ T, Odd (p k) := by
      intro k hk
      have hk0 : k ≠ j₀ := fun h ↦ hk (h ▸ hj₀T)
      have hk1 : k ≠ j₁ := fun h ↦ hk (h ▸ hj₁T)
      have hk2 : k ≠ j₂ := fun h ↦ hk (h ▸ hj₂T)
      simp only [p, pTripleB, hk0, hk1, hk2, ↓reduceIte]
      exact odd_one
    have hmultB : (Nat.multinomial Finset.univ p : ℝ) =
        (Nat.factorial (n - 1) : ℝ) / ((q₀ ! : ℝ) * (q₁ ! : ℝ) * (q₂ ! : ℝ)) := by
      have hprod_fact : (∏ k : Fin n, (p k)!) = q₀ ! * q₁ ! * q₂ ! := by
        have hR1 : (∏ k ∈ R, (p k)!) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            have hkT : k ∉ T := (Finset.mem_sdiff.mp hk).2
            have hk0 : k ≠ j₀ := fun h ↦ hkT (h ▸ hj₀T)
            have hk1 : k ≠ j₁ := fun h ↦ hkT (h ▸ hj₁T)
            have hk2 : k ≠ j₂ := fun h ↦ hkT (h ▸ hj₂T)
            simp [p, pTripleB, hk0, hk1, hk2]
        rw [huniv, Finset.prod_union hdisj,
          Finset.prod_insert (by simp [hj₀₁, hj₀₂]), Finset.prod_pair hj₁₂, hR1]
        simp [p, pTripleB, hj₀₁.symm, hj₀₂.symm, hj₁₂.symm, mul_assoc]
      have hdvd : q₀ ! * q₁ ! * q₂ ! ∣ Nat.factorial (n - 1) := by
        rw [← hprod_fact, ← hsumB]
        exact Nat.prod_factorial_dvd_factorial_sum Finset.univ p
      rw [Nat.multinomial, hsumB, hprod_fact, Nat.cast_div hdvd (by positivity)]
      push_cast
      rfl
    have hprodB : (∏ k : Fin n, a k ^ p k) =
        (∏ k ∈ R, a k) * (a j₀ ^ q₀ * a j₁ ^ q₁ * a j₂ ^ q₂) := by
      have hRprod : (∏ k ∈ R, a k ^ p k) = ∏ k ∈ R, a k :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hkT : k ∉ T := (Finset.mem_sdiff.mp hk).2
          have hk0 : k ≠ j₀ := fun h ↦ hkT (h ▸ hj₀T)
          have hk1 : k ≠ j₁ := fun h ↦ hkT (h ▸ hj₁T)
          have hk2 : k ≠ j₂ := fun h ↦ hkT (h ▸ hj₂T)
          simp [p, pTripleB, hk0, hk1, hk2]
      rw [huniv, Finset.prod_union hdisj,
        Finset.prod_insert (by simp [hj₀₁, hj₀₂]), Finset.prod_pair hj₁₂, hRprod]
      simp [p, pTripleB, hj₀₁.symm, hj₀₂.symm, hj₁₂.symm]
      ring
    dsimp only [term]
    rw [ite_eq_left hoddB, hmultB, hprodB]
    ring
  have hsum_PB :
      (∑ p ∈ P_B, term p) =
        (2 : ℝ) ^ (n - 3) * (Nat.factorial (n - 1) : ℝ) * (∏ k ∈ R, a k) *
          ((1 / 2 : ℝ) * (a j₀ + a j₁ + a j₂) ^ 2) := by
    have hne1 : b₂₀₀ ∉ ({b₀₂₀, b₀₀₂, b₁₁₀, b₁₀₁, b₀₁₁} : Finset (Fin n → ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h | h) <;> have := congr_fun h j₀ <;>
        simp [b₂₀₀, b₀₂₀, b₀₀₂, b₁₁₀, b₁₀₁, b₀₁₁, pTripleB] at this
    have hne2 : b₀₂₀ ∉ ({b₀₀₂, b₁₁₀, b₁₀₁, b₀₁₁} : Finset (Fin n → ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h) <;> have := congr_fun h j₁ <;>
        simp [b₀₂₀, b₀₀₂, b₁₁₀, b₁₀₁, b₀₁₁, pTripleB, hj₀₁.symm] at this
    have hne3 : b₀₀₂ ∉ ({b₁₁₀, b₁₀₁, b₀₁₁} : Finset (Fin n → ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> have := congr_fun h j₂ <;>
        simp [b₀₀₂, b₁₁₀, b₁₀₁, b₀₁₁, pTripleB, hj₀₂.symm, hj₁₂.symm] at this
    have hne4 : b₁₁₀ ∉ ({b₁₀₁, b₀₁₁} : Finset (Fin n → ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · have := congr_fun h j₁
        simp [b₁₁₀, b₁₀₁, pTripleB, hj₀₁.symm] at this
      · have := congr_fun h j₀
        simp [b₁₁₀, b₀₁₁, pTripleB] at this
    have hne5 : b₁₀₁ ∉ ({b₀₁₁} : Finset (Fin n → ℕ)) := by
      simp only [Finset.mem_singleton]
      intro h
      have := congr_fun h j₀
      simp [b₁₀₁, b₀₁₁, pTripleB] at this
    dsimp only [P_B]
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
      Finset.sum_insert hne4, Finset.sum_insert hne5, Finset.sum_singleton]
    rw [htermB_eval 2 0 0 (by decide), htermB_eval 0 2 0 (by decide),
      htermB_eval 0 0 2 (by decide), htermB_eval 1 1 0 (by decide),
      htermB_eval 1 0 1 (by decide), htermB_eval 0 1 1 (by decide)]
    norm_num [Nat.factorial]
    ring
  calc
    (∑ σ ∈ A, Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ)
        = ∑ σ ∈ A, ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
            (Nat.multinomial Finset.univ p : ℝ) * (∏ k : Fin n, a k ^ p k) *
              (∏ k : Fin n, Real.signWeight (σ k) ^ (p k + 1)) :=
          Finset.sum_congr rfl fun σ _ ↦ borweinFreq_pow_mul_parity_eq_multinomial a σ
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1),
          (Nat.multinomial Finset.univ p : ℝ) * (∏ k : Fin n, a k ^ p k) *
            ∑ σ ∈ A, ∏ k : Fin n, Real.signWeight (σ k) ^ (p k + 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).piAntidiag (n - 1), term p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hfilter, Real.sum_borweinParity_mul_pow_eq_ite_odd n T p, hT_card]
    _ = ∑ p ∈ P_A ∪ P_B, term p :=
          (Finset.sum_subset hsub hzero_outside).symm
    _ = (∑ p ∈ P_A, term p) + (∑ p ∈ P_B, term p) :=
          Finset.sum_union hdisj_AB
    _ = (2 : ℝ) ^ (n - 3) * (Nat.factorial (n - 1) : ℝ) * (∏ k ∈ R, a k) *
          ((1 / 6 : ℝ) * ∑ k ∈ R, a k ^ 2 + (1 / 2 : ℝ) * (a j₀ + a j₁ + a j₂) ^ 2) := by
          rw [hsum_PA, hsum_PB]
          ring

/-! ### Theorem 3.2 and Remarks 1 & 2 -/

/-- **Three-dominant-frequencies Borwein theorem**: For `n ≥ 3` and a non-increasing sequence of
positive real numbers `a : Fin n → ℝ` satisfying `∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) <
a 1 + a 2 - a 0`,
$$\int_{\mathbb{R}} \prod_{j=0}^{n-1} \mathrm{sinc}(a_j x) \, dx =
  \pi \cdot \frac{-\sum_{k=0}^{n-1} a_k^2 - 2(a_0^2 + a_1^2 + a_2^2) +
    6(a_0 a_1 + a_1 a_2 + a_0 a_2)}{12 a_0 a_1 a_2}.$$ -/
theorem three_dominant_frequencies_borwein {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha_pos : ∀ j : Fin n, 0 < a j) (ha_anti : Antitone a)
    (h_dom : ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) <
      a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨0, by omega⟩) :
    (∫ x : ℝ, ∏ j : Fin n, Real.sinc (a j * x)) =
      Real.pi *
        (-(∑ k : Fin n, a k ^ 2) -
          2 * (a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + a ⟨2, by omega⟩ ^ 2) +
          6 * (a ⟨0, by omega⟩ * a ⟨1, by omega⟩ + a ⟨1, by omega⟩ * a ⟨2, by omega⟩ +
            a ⟨0, by omega⟩ * a ⟨2, by omega⟩)) /
        (12 * a ⟨0, by omega⟩ * a ⟨1, by omega⟩ * a ⟨2, by omega⟩) := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  let j₂ : Fin n := ⟨2, by omega⟩
  let T : Finset (Fin n) := {j₀, j₁, j₂}
  let R : Finset (Fin n) := Finset.univ \ T
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hj₀₂ : j₀ ≠ j₂ := by simp [j₀, j₂, Fin.ext_iff]
  have hj₁₂ : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
  have huniv : (Finset.univ : Finset (Fin n)) = T ∪ R :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
  have hdisj : Disjoint T R := disjoint_sdiff_self_right
  have hR₁₂ : Finset.univ \ ({j₀, j₁} : Finset (Fin n)) = insert j₂ R := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or, T, R]
    by_cases hk0 : k = j₀ <;> by_cases hk1 : k = j₁ <;> by_cases hk2 : k = j₂ <;> simp_all
  have hR₁₃ : Finset.univ \ ({j₀, j₂} : Finset (Fin n)) = insert j₁ R := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or, T, R]
    by_cases hk0 : k = j₀ <;> by_cases hk1 : k = j₁ <;> by_cases hk2 : k = j₂ <;> simp_all
  have hR₂₃ : Finset.univ \ ({j₁, j₂} : Finset (Fin n)) = insert j₀ R := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or, T, R]
    by_cases hk0 : k = j₀ <;> by_cases hk1 : k = j₁ <;> by_cases hk2 : k = j₂ <;> simp_all
  have hj₀R : j₀ ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp [T])
  have hj₁R : j₁ ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp [T])
  have hj₂R : j₂ ∉ R := fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp [T])
  have hS₁₂ :
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j₀ = true ∧ σ j₁ = true),
        Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ) =
      (2 : ℝ) ^ (n - 2) * (Nat.factorial (n - 1) : ℝ) *
        (a j₀ + a j₁) * a j₂ * ∏ k ∈ R, a k := by
    rw [sum_borweinFreq_pow_mul_parity_pair_true (by omega) a hj₀₁, hR₁₂,
      Finset.prod_insert hj₂R]
    ring
  have hS₁₃ :
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j₀ = true ∧ σ j₂ = true),
        Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ) =
      (2 : ℝ) ^ (n - 2) * (Nat.factorial (n - 1) : ℝ) *
        (a j₀ + a j₂) * a j₁ * ∏ k ∈ R, a k := by
    rw [sum_borweinFreq_pow_mul_parity_pair_true (by omega) a hj₀₂, hR₁₃,
      Finset.prod_insert hj₁R]
    ring
  have hS₂₃ :
      (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Bool ↦ σ j₁ = true ∧ σ j₂ = true),
        Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ) =
      (2 : ℝ) ^ (n - 2) * (Nat.factorial (n - 1) : ℝ) *
        (a j₁ + a j₂) * a j₀ * ∏ k ∈ R, a k := by
    rw [sum_borweinFreq_pow_mul_parity_pair_true (by omega) a hj₁₂, hR₂₃,
      Finset.prod_insert hj₀R]
    ring
  have hS₁₂₃ :
      (∑ σ ∈ Finset.univ.filter
        (fun σ : Fin n → Bool ↦ σ j₀ = true ∧ σ j₁ = true ∧ σ j₂ = true),
        Real.borweinFreq a σ ^ (n - 1) * Real.borweinParity σ) =
      (2 : ℝ) ^ (n - 3) * (Nat.factorial (n - 1) : ℝ) * (∏ k ∈ R, a k) *
        ((1 / 6 : ℝ) * ∑ k ∈ R, a k ^ 2 + (1 / 2 : ℝ) * (a j₀ + a j₁ + a j₂) ^ 2) :=
    sum_borweinFreq_pow_mul_parity_triple_true hn a
  have h2_pow1 : (2 : ℝ) ^ (n - 1) = 4 * (2 : ℝ) ^ (n - 3) := by
    have hn1 : n - 1 = (n - 3) + 2 := by omega
    rw [hn1, pow_add]
    ring
  have h2_pow2 : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    rw [hn2, pow_add]
    ring
  have hsum_sq_split : (∑ k : Fin n, a k ^ 2) =
      a j₀ ^ 2 + a j₁ ^ 2 + a j₂ ^ 2 + ∑ k ∈ R, a k ^ 2 := by
    rw [huniv, Finset.sum_union hdisj,
      Finset.sum_insert (by simp [hj₀₁, hj₀₂]), Finset.sum_pair hj₁₂]
    ring
  have hprod_split : (∏ k : Fin n, a k) = a j₀ * a j₁ * a j₂ * ∏ k ∈ R, a k := by
    rw [huniv, Finset.prod_union hdisj,
      Finset.prod_insert (by simp [hj₀₁, hj₀₂]), Finset.prod_pair hj₁₂]
    ring
  rw [Real.integral_prod_sinc (by omega) a ha_pos, Real.borweinIntegralValue_def,
    sum_pos_borweinFreq_eq_incl_excl hn a ha_pos ha_anti h_dom,
    hS₁₂, hS₁₃, hS₂₃, hS₁₂₃, hprod_split, hsum_sq_split, h2_pow1, h2_pow2]
  have ha0_ne : a j₀ ≠ 0 := (ha_pos j₀).ne'
  have ha1_ne : a j₁ ≠ 0 := (ha_pos j₁).ne'
  have ha2_ne : a j₂ ≠ 0 := (ha_pos j₂).ne'
  have hR_ne : (∏ k ∈ R, a k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ (ha_pos k).ne'
  have h2_ne : (2 : ℝ) ^ (n - 3) ≠ 0 := by positivity
  have hfact_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [j₀, j₁, j₂] at ha0_ne ha1_ne ha2_ne ⊢
  field_simp
  ring

/-- **Special case $a_0 = a_1$**: When $a_0 = a_1$, the three-dominant-frequencies integral
simplifies to
$$I_n = \pi \left(\frac{1}{a_0} - \frac{a_2}{4 a_0^2} -
  \frac{1}{12 a_2 a_0^2} \sum_{k=3}^{n-1} a_k^2 \right).$$ -/
theorem three_dominant_remark_eq_fst {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha_pos : ∀ j : Fin n, 0 < a j) (ha_anti : Antitone a)
    (ha01 : a ⟨0, by omega⟩ = a ⟨1, by omega⟩)
    (h_dom : ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) <
      a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨0, by omega⟩) :
    (∫ x : ℝ, ∏ j : Fin n, Real.sinc (a j * x)) =
      Real.pi *
        (1 / a ⟨0, by omega⟩ - a ⟨2, by omega⟩ / (4 * a ⟨0, by omega⟩ ^ 2) -
          1 / (12 * a ⟨2, by omega⟩ * a ⟨0, by omega⟩ ^ 2) *
            ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k ^ 2 else 0)) := by
  rw [three_dominant_frequencies_borwein hn a ha_pos ha_anti h_dom]
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  let j₂ : Fin n := ⟨2, by omega⟩
  let T : Finset (Fin n) := {j₀, j₁, j₂}
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hj₀₂ : j₀ ≠ j₂ := by simp [j₀, j₂, Fin.ext_iff]
  have hj₁₂ : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
  have huniv : (Finset.univ : Finset (Fin n)) = T ∪ (Finset.univ \ T) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
  have hsum_tail :
      (∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k ^ 2 else 0)) =
        ∑ k ∈ Finset.univ \ T, a k ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, T, j₀, j₁, j₂]
    omega
  have hsum_sq :
      (∑ k : Fin n, a k ^ 2) =
        a j₀ ^ 2 + a j₁ ^ 2 + a j₂ ^ 2 +
          ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k ^ 2 else 0) := by
    rw [hsum_tail]
    nth_rw 1 [huniv]
    rw [Finset.sum_union disjoint_sdiff_self_right,
      Finset.sum_insert (by simp [hj₀₁, hj₀₂]), Finset.sum_pair hj₁₂]
    ring
  have ha0_ne : a j₀ ≠ 0 := (ha_pos j₀).ne'
  have ha2_ne : a j₂ ≠ 0 := (ha_pos j₂).ne'
  change Real.pi *
      (-(∑ k : Fin n, a k ^ 2) - 2 * (a j₀ ^ 2 + a j₁ ^ 2 + a j₂ ^ 2) +
        6 * (a j₀ * a j₁ + a j₁ * a j₂ + a j₀ * a j₂)) /
      (12 * a j₀ * a j₁ * a j₂) =
    Real.pi * (1 / a j₀ - a j₂ / (4 * a j₀ ^ 2) -
      1 / (12 * a j₂ * a j₀ ^ 2) * ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k ^ 2 else 0))
  have ha01' : a j₀ = a j₁ := ha01
  rw [hsum_sq, ← ha01']
  field_simp
  ring

/-- **Special case $n = 3$**: For $n = 3$ and $a_0 \ge a_1 \ge a_2 > 0$ with
$a_0 < a_1 + a_2$,
$$I_3 = \frac{\pi}{a_0 a_1 a_2} \left(
  \frac{2(a_0 a_1 + a_1 a_2 + a_2 a_0) - (a_0^2 + a_1^2 + a_2^2)}{4} \right).$$ -/
theorem three_dominant_remark_three (a : Fin 3 → ℝ)
    (ha_pos : ∀ j : Fin 3, 0 < a j) (ha_anti : Antitone a)
    (h_dom : a 0 < a 1 + a 2) :
    (∫ x : ℝ, ∏ j : Fin 3, Real.sinc (a j * x)) =
      (Real.pi / (a 0 * a 1 * a 2)) *
        ((2 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 0) -
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) / 4) := by
  have h_dom' : ∑ k : Fin 3, (if 3 ≤ (k : ℕ) then a k else 0) < a 1 + a 2 - a 0 := by
    have h0 : (∑ k : Fin 3, (if 3 ≤ (k : ℕ) then a k else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : ¬(3 ≤ (k : ℕ)) := by omega
        simp [hk]
    rw [h0]
    linarith
  have hthm := three_dominant_frequencies_borwein (n := 3) le_rfl a ha_pos ha_anti h_dom'
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rw [h0, h1, h2] at hthm
  rw [hthm, Fin.sum_univ_three]
  have ha0_ne : a 0 ≠ 0 := (ha_pos 0).ne'
  have ha1_ne : a 1 ≠ 0 := (ha_pos 1).ne'
  have ha2_ne : a 2 ≠ 0 := (ha_pos 2).ne'
  field_simp
  ring

/-! ### Remark 3: Infinite Product Limit $n \to \infty$ by Dominated Convergence -/

/-- For a summable non-increasing sequence of positive real numbers `a : ℕ → ℝ`, the squared
sequence `k ↦ a k ^ 2` is also summable. -/
theorem summable_sq_of_summable_antitone {a : ℕ → ℝ} (ha_pos : ∀ j : ℕ, 0 < a j)
    (ha_anti : Antitone a) (ha_sum : Summable a) :
    Summable (fun k : ℕ ↦ a k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg (a k)) (fun k ↦ ?_)
    (ha_sum.mul_left (a 0))
  have hk_le : a k ≤ a 0 := ha_anti (Nat.zero_le k)
  have hk_pos : 0 < a k := ha_pos k
  calc
    a k ^ 2 = a k * a k := sq (a k)
    _ ≤ a 0 * a k := mul_le_mul_of_nonneg_right hk_le hk_pos.le

private lemma one_sub_sinc_le_sq (u : ℝ) : 1 - Real.sinc u ≤ u ^ 2 := by
  by_cases hu : |u| < Real.pi / 2
  · have hcos : Real.cos u ≤ Real.sinc u := Real.cos_le_sinc hu
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    have hcos2 := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at hcos2
    have htrig : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by linarith
    have hsin_le : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (@Real.abs_sin_le_abs (u / 2)) 2
    nlinarith [sq_nonneg u]
  · have hu_ge : Real.pi / 2 ≤ |u| := not_lt.mp hu
    have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hsq : (9 / 4 : ℝ) < u ^ 2 := by
      rw [← sq_abs u]
      nlinarith
    have hsinc : -1 ≤ Real.sinc u := Real.neg_one_le_sinc u
    linarith

/-- Whenever `∑' k, a k ^ 2` converges, the infinite product `∏' j : ℕ, Real.sinc (a j * x)`
converges (`Multipliable`) for every `x : ℝ`. -/
theorem multipliable_sinc_mul {a : ℕ → ℝ} (ha_sq : Summable (fun k : ℕ ↦ a k ^ 2)) (x : ℝ) :
    Multipliable (fun j : ℕ ↦ Real.sinc (a j * x)) := by
  let g : ℕ → ℝ := fun j ↦ 1 - Real.sinc (a j * x)
  have hg_sum : Summable (fun j : ℕ ↦ ‖g j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (ha_sq.mul_left (x ^ 2))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.sinc_le_one _))]
    calc
      1 - Real.sinc (a j * x) ≤ (a j * x) ^ 2 := one_sub_sinc_le_sq (a j * x)
      _ = x ^ 2 * a j ^ 2 := by ring
  have hprod : Multipliable (fun j : ℕ ↦ 1 - g j) := multipliable_one_sub_of_summable hg_sum
  simpa [g] using hprod

/-- Pointwise convergence of the finite sinc products `∏ j : Fin n, Real.sinc (a j * x)` to
`∏' j : ℕ, Real.sinc (a j * x)` as `n → ∞`. -/
theorem tendsto_prod_sinc_mul {a : ℕ → ℝ} (ha_sq : Summable (fun k : ℕ ↦ a k ^ 2)) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ j : Fin n, Real.sinc (a j * x)) atTop
      (𝓝 (∏' j : ℕ, Real.sinc (a j * x))) := by
  simpa only [← Fin.prod_univ_eq_prod_range] using
    (multipliable_sinc_mul ha_sq x).tendsto_prod_tprod_nat

private lemma norm_prod_sinc_le_two_head (a : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    ‖∏ j : Fin n, Real.sinc (a j * x)‖ ≤ |Real.sinc (a 0 * x) * Real.sinc (a 1 * x)| := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hsub : ({j₀, j₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hsplit :
      (∏ j : Fin n, |Real.sinc (a j * x)|) =
        (|Real.sinc (a 0 * x)| * |Real.sinc (a 1 * x)|) *
          ∏ j ∈ Finset.univ \ ({j₀, j₁} : Finset (Fin n)), |Real.sinc (a j * x)| := by
    rw [← Finset.prod_sdiff hsub, Finset.prod_pair hj₀₁]
    ring
  have hrest :
      (∏ j ∈ Finset.univ \ ({j₀, j₁} : Finset (Fin n)), |Real.sinc (a j * x)|) ≤ 1 :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      (fun j _ ↦ Real.abs_sinc_le_one _)).trans_eq Finset.prod_const_one
  rw [hsplit, abs_mul]
  exact mul_le_of_le_one_right (by positivity) hrest

/-- Measurability and Lebesgue integrability of the infinite sinc product
`x ↦ ∏' j : ℕ, Real.sinc (a j * x)`. -/
theorem integrable_tprod_sinc_mul {a : ℕ → ℝ} (ha_pos : ∀ j : ℕ, 0 < a j)
    (ha_sq : Summable (fun k : ℕ ↦ a k ^ 2)) :
    Integrable (fun x : ℝ ↦ ∏' j : ℕ, Real.sinc (a j * x)) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦ ∏ j : Fin n, Real.sinc (a j * x)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have h_meas : AEStronglyMeasurable (fun x : ℝ ↦ ∏' j : ℕ, Real.sinc (a j * x)) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_meas
      (.of_forall fun x ↦ tendsto_prod_sinc_mul ha_sq x)
  have hbound_int : Integrable (fun x : ℝ ↦ |Real.sinc (a 0 * x) * Real.sinc (a 1 * x)|) := by
    have h2 := Real.integrable_prod_sinc (n := 2) le_rfl (fun j : Fin 2 ↦ a j) (fun j ↦ ha_pos j)
    simpa [Fin.prod_univ_two] using h2.norm
  refine hbound_int.mono' h_meas (.of_forall fun x ↦ ?_)
  have htend : Tendsto (fun n : ℕ ↦ ‖F (n + 2) x‖) atTop
      (𝓝 ‖∏' j : ℕ, Real.sinc (a j * x)‖) :=
    ((tendsto_prod_sinc_mul ha_sq x).comp (tendsto_add_atTop_nat 2)).norm
  exact le_of_tendsto htend (.of_forall fun n ↦ norm_prod_sinc_le_two_head a (by omega) x)

/-- Convergence of the finite-product Lebesgue integrals to the infinite-product Lebesgue integral
by Lebesgue's Dominated Convergence Theorem
(`MeasureTheory.tendsto_integral_of_dominated_convergence`). -/
theorem tendsto_integral_prod_sinc_atTop_nat {a : ℕ → ℝ} (ha_pos : ∀ j : ℕ, 0 < a j)
    (ha_sq : Summable (fun k : ℕ ↦ a k ^ 2)) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ, ∏ j : Fin n, Real.sinc (a j * x)) atTop
      (𝓝 (∫ x : ℝ, ∏' j : ℕ, Real.sinc (a j * x))) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦ ∏ j : Fin (n + 2), Real.sinc (a j * x)
  let bound : ℝ → ℝ := fun x ↦ |Real.sinc (a 0 * x) * Real.sinc (a 1 * x)|
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hbound_int : Integrable bound volume := by
    have h2 := Real.integrable_prod_sinc (n := 2) le_rfl (fun j : Fin 2 ↦ a j) (fun j ↦ ha_pos j)
    simpa [bound, Fin.prod_univ_two] using h2.norm
  have hbound : ∀ n : ℕ, ∀ᵐ x : ℝ ∂volume, ‖F n x‖ ≤ bound x := fun n ↦
    .of_forall fun x ↦ norm_prod_sinc_le_two_head a (by omega) x
  have hlim : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (∏' j : ℕ, Real.sinc (a j * x))) :=
    .of_forall fun x ↦ (tendsto_prod_sinc_mul ha_sq x).comp (tendsto_add_atTop_nat 2)
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
    bound hF_meas hbound_int hbound hlim
  exact (tendsto_add_atTop_iff_nat 2).mp hdct

/-- **Infinite-product limit $n \to \infty$**: For any non-increasing sequence of
positive real numbers `a : ℕ → ℝ` with convergent tail `∑' k, a (k + 3) < a 1 + a 2 - a 0`,
`k ↦ a k ^ 2` is summable and
$$\int_{\mathbb{R}} \prod_{j=0}^{\infty} \mathrm{sinc}(a_j x) \, dx =
  \pi \cdot \frac{-\sum_{k=0}^{\infty} a_k^2 - 2(a_0^2 + a_1^2 + a_2^2) +
    6(a_0 a_1 + a_1 a_2 + a_0 a_2)}{12 a_0 a_1 a_2}.$$ -/
theorem integral_tprod_sinc_three_dominant {a : ℕ → ℝ} (ha_pos : ∀ j : ℕ, 0 < a j)
    (ha_anti : Antitone a) (ha_tail_sum : Summable (fun k : ℕ ↦ a (k + 3)))
    (h_dom : ∑' k : ℕ, a (k + 3) < a 1 + a 2 - a 0) :
    Summable (fun k : ℕ ↦ a k ^ 2) ∧
      (∫ x : ℝ, ∏' j : ℕ, Real.sinc (a j * x)) =
        Real.pi *
          (-(∑' k : ℕ, a k ^ 2) - 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) +
            6 * (a 0 * a 1 + a 1 * a 2 + a 0 * a 2)) /
          (12 * a 0 * a 1 * a 2) := by
  have ha_sum : Summable a := (summable_nat_add_iff 3).mp ha_tail_sum
  have ha_sq : Summable (fun k : ℕ ↦ a k ^ 2) :=
    summable_sq_of_summable_antitone ha_pos ha_anti ha_sum
  refine ⟨ha_sq, ?_⟩
  have h_fin_dom : ∀ n : ℕ, 3 ≤ n →
      ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) < a 1 + a 2 - a 0 := by
    intro n hn
    have hsplit :
        (∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0)) =
          ∑ k ∈ Finset.range (n - 3), a (k + 3) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if 3 ≤ k then a k else 0) n]
      have hrange : Finset.range n = Finset.range 3 ∪ Finset.Ico 3 n := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj_ri : Disjoint (Finset.range 3) (Finset.Ico 3 n) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          rw [Finset.mem_range] at h1
          rw [Finset.mem_Ico] at h2
          omega
      rw [hrange, Finset.sum_union hdisj_ri]
      have h0 : (∑ k ∈ Finset.range 3, (if 3 ≤ k then a k else 0)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk3 : ¬(3 ≤ k) := by
            rw [Finset.mem_range] at hk
            omega
          simp [hk3]
      have hIco : (∑ k ∈ Finset.Ico 3 n, (if 3 ≤ k then a k else 0)) =
          ∑ k ∈ Finset.range (n - 3), a (k + 3) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk3 : 3 ≤ 3 + k := by omega
        rw [ite_eq_left hk3, add_comm 3 k]
      rw [h0, zero_add, hIco]
    have hle : ∑ k ∈ Finset.range (n - 3), a (k + 3) ≤ ∑' k : ℕ, a (k + 3) :=
      ha_tail_sum.sum_le_tsum (Finset.range (n - 3)) fun k _ ↦ (ha_pos (k + 3)).le
    linarith
  have h_ev : ∀ᶠ n : ℕ in atTop,
      (∫ x : ℝ, ∏ j : Fin n, Real.sinc (a j * x)) =
        Real.pi *
          (-(∑ k : Fin n, a k ^ 2) - 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) +
            6 * (a 0 * a 1 + a 1 * a 2 + a 0 * a 2)) /
          (12 * a 0 * a 1 * a 2) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hfin := three_dominant_frequencies_borwein hn (fun j : Fin n ↦ a j)
      (fun j ↦ ha_pos j) (fun i j hij ↦ ha_anti hij) (h_fin_dom n hn)
    exact hfin
  have h_sum_lim :
      Tendsto (fun n : ℕ ↦ ∑ k : Fin n, a k ^ 2) atTop (𝓝 (∑' k : ℕ, a k ^ 2)) := by
    simpa only [← Fin.sum_univ_eq_sum_range] using ha_sq.tendsto_sum_tsum_nat
  have h_rhs_lim :
      Tendsto (fun n : ℕ ↦
        Real.pi *
          (-(∑ k : Fin n, a k ^ 2) - 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) +
            6 * (a 0 * a 1 + a 1 * a 2 + a 0 * a 2)) /
          (12 * a 0 * a 1 * a 2)) atTop
      (𝓝 (Real.pi *
        (-(∑' k : ℕ, a k ^ 2) - 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) +
          6 * (a 0 * a 1 + a 1 * a 2 + a 0 * a 2)) /
        (12 * a 0 * a 1 * a 2))) := by
    refine (((h_sum_lim.neg.sub tendsto_const_nhds).add tendsto_const_nhds).const_mul
      Real.pi).div_const _
  exact tendsto_nhds_unique (tendsto_integral_prod_sinc_atTop_nat ha_pos ha_sq)
    (h_rhs_lim.congr' (h_ev.mono fun _ h ↦ h.symm))

/-! ### Examples 3.6 and 3.7 -/

/-- **Unit-head three-dominant example**: For a finite non-increasing sequence of positive real
numbers
$a_0, \dots, a_{n-1}$ ($n \ge 3$) with $a_0 = a_1 = a_2 = 1$ and $\sum_{j=3}^{n-1} a_j < 1$,
$$\int_{\mathbb{R}} \prod_{j=0}^{n-1} \mathrm{sinc}(a_j x) \, dx =
  \pi \left( 1 - \frac{1}{12} \sum_{j=0}^{n-1} a_j^2 \right).$$ -/
theorem three_dominant_example_unit_head {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha_pos : ∀ j : Fin n, 0 < a j) (ha_anti : Antitone a)
    (ha0 : a ⟨0, by omega⟩ = 1) (ha1 : a ⟨1, by omega⟩ = 1) (ha2 : a ⟨2, by omega⟩ = 1)
    (h_dom : ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) < 1) :
    (∫ x : ℝ, ∏ j : Fin n, Real.sinc (a j * x)) =
      Real.pi * (1 - (1 / 12 : ℝ) * ∑ j : Fin n, a j ^ 2) := by
  have h_dom' : ∑ k : Fin n, (if 3 ≤ (k : ℕ) then a k else 0) <
      a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨0, by omega⟩ := by
    rw [ha0, ha1, ha2]
    linarith
  rw [three_dominant_frequencies_borwein hn a ha_pos ha_anti h_dom', ha0, ha1, ha2]
  ring

/-- **Reciprocal-factorial infinite-product identity**: For the reciprocal factorial sequence $a_j =
1 / j!$ ($j \ge 0$),
$$\int_{-\infty}^{\infty} \prod_{j=0}^{\infty} \mathrm{sinc}\left( \frac{x}{j!} \right) dx =
  \pi \left( \frac{5}{4} - \frac{1}{6} \sum_{j=0}^{\infty} \frac{1}{(j!)^2} \right).$$ -/
theorem three_dominant_example_inv_factorial :
    (∫ x : ℝ, ∏' j : ℕ, Real.sinc (x / (Nat.factorial j : ℝ))) =
      Real.pi * (5 / 4 - (1 / 6 : ℝ) * ∑' j : ℕ, ((Nat.factorial j : ℝ) ^ 2)⁻¹) := by
  let a : ℕ → ℝ := fun j ↦ (Nat.factorial j : ℝ)⁻¹
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos j))
  have ha_anti : Antitone a := fun i j hij ↦
    inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos i))
      (Nat.cast_le.mpr (Nat.factorial_le hij))
  have ha_sum : Summable a := by
    simpa [a] using NormedSpace.expSeries_div_summable (1 : ℝ)
  have ha_tail_sum : Summable (fun k : ℕ ↦ a (k + 3)) :=
    (summable_nat_add_iff 3).mpr ha_sum
  have hexp1 : (∑' j : ℕ, a j) = Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp [a]
  have hhead : (∑ j ∈ Finset.range 3, a j) = 5 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, a, Nat.factorial]
    norm_num
  have htail_eq : (∑' k : ℕ, a (k + 3)) = Real.exp 1 - 5 / 2 := by
    have hsplit := ha_sum.sum_add_tsum_nat_add 3
    rw [hhead, hexp1] at hsplit
    linarith
  have ha012 : a 1 + a 2 - a 0 = 1 / 2 := by
    simp only [a, Nat.factorial]
    norm_num
  have h_dom : ∑' k : ℕ, a (k + 3) < a 1 + a 2 - a 0 := by
    rw [htail_eq, ha012]
    linarith [Real.exp_one_lt_d9]
  have hres := (integral_tprod_sinc_three_dominant ha_pos ha_anti ha_tail_sum h_dom).2
  have hprod_eq :
      (fun x : ℝ ↦ ∏' j : ℕ, Real.sinc (x / (Nat.factorial j : ℝ))) =
        fun x : ℝ ↦ ∏' j : ℕ, Real.sinc (a j * x) := by
    ext x
    congr 1
    ext j
    rw [div_eq_inv_mul]
  have hsq_eq : (∑' k : ℕ, a k ^ 2) = ∑' j : ℕ, ((Nat.factorial j : ℝ) ^ 2)⁻¹ := by
    refine tsum_congr fun k ↦ ?_
    simp [a, inv_pow]
  rw [hprod_eq, hres, hsq_eq]
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = 1 := by simp [a]
  have ha2 : a 2 = 1 / 2 := by simp [a, Nat.factorial]
  rw [ha0, ha1, ha2]
  ring

end Papers.arxiv_2407_15856
