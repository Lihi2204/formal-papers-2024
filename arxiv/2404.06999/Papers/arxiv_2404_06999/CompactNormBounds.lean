module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06999.ApproxDiagonalizationStep2

/-!
# Hilbert–Schmidt Compactness and Small-Norm Bounds for Remainder Operators

This module proves Hilbert–Schmidt compactness and quantitative $O((N + 1)^{-1/2})$ operator-norm
bounds for the remainder operators $\mathcal{M}^{(c)}$,
$\tilde{\mathcal{M}}^{(d)}$, and $\tilde{\mathcal{M}}^{(c)}$ in Treschev's *On quantum Floquet
theorem*.

## Main declarations

* `Papers.arxiv_2404_06999.isCompactOperator_of_decay_bound`: compactness of any operator
  satisfying the remainder decay estimate for $\alpha \ge 3$.
* `Papers.arxiv_2404_06999.isCompactOperator_and_norm_le_of_four_regime`: compactness and
  $O((N + 1)^{-1/2})$ operator-norm bound for operators satisfying the four-regime estimate.
* `Papers.arxiv_2404_06999.isCompactOperator_and_norm_tildeMd_le`: compactness and
  $O((N + 1)^{-1/2})$ operator-norm bound for $\tilde{\mathcal{M}}^{(d)}$.

## Source correspondence

* Compactness of $\mathcal{M}^{(c)}$ from (`Section 1`, line 285):
  `isCompactOperator_of_decay_bound`.
* Compactness and norm decay of $\tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}$
  (`Section 1`, lines 329–330, and `Section 4.2`):
  `isCompactOperator_and_norm_le_of_four_regime`, `isCompactOperator_and_norm_tildeMd_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace Matrix Real
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Compactness from the off-diagonal decay estimate -/

/-- Any bounded operator on $\ell^2(\mathbb{Z}, \mathbb{C})$ whose entries satisfy
with $\alpha \ge 3$ and $\beta \ge 0$ is Hilbert–Schmidt and hence compact. -/
theorem isCompactOperator_of_decay_bound {α : ℕ} {β C : ℝ} (hα : 3 ≤ α) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (T : SeqL2 →L[ℂ] SeqL2)
    (hT : ∀ j k : ℤ, ‖seqMatrixEntry T j k‖ ≤
      C * Real.exp (-β * |(j - k : ℝ)|) /
        (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1))) :
    IsCompactOperator T := by
  have h1 : Summable (fun j : ℤ ↦ C ^ 2 / (japaneseBracket j) ^ 2) :=
    ((summable_inv_japaneseBracket_pow le_rfl).mul_left (C ^ 2)).congr fun j ↦ by
      simp only [div_eq_mul_inv, one_mul]
  have h2 : Summable (fun k : ℤ ↦ 1 / (japaneseBracket k) ^ 2) :=
    summable_inv_japaneseBracket_pow le_rfl
  have hprod : Summable (fun p : ℤ × ℤ ↦
      (C ^ 2 / (japaneseBracket p.1) ^ 2) * (1 / (japaneseBracket p.2) ^ 2)) :=
    h1.mul_of_nonneg h2 (fun _ ↦ div_nonneg (sq_nonneg C) (japaneseBracket_pow_pos _ 2).le)
      (fun _ ↦ div_nonneg zero_le_one (japaneseBracket_pow_pos _ 2).le)
  have h_hs : Summable (fun p : ℤ × ℤ ↦ ‖seqMatrixEntry T p.1 p.2‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun ⟨j, k⟩ ↦ ?_) hprod
    have hexp : Real.exp (-β * |(j - k : ℝ)|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (j - k : ℝ)])
    have hpow2 : (japaneseBracket (j - k)) ^ 2 ≤ (japaneseBracket (j - k)) ^ (α - 1) :=
      pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
    have hpow : 1 ≤ (japaneseBracket (j - k)) ^ (α - 1) :=
      (one_le_japaneseBracket_pow _ 2).trans hpow2
    have hden : japaneseBracket j * japaneseBracket k ≤
        japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1) :=
      le_mul_of_one_le_right
        (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le) hpow
    have h1' : ‖seqMatrixEntry T j k‖ ≤ C / (japaneseBracket j * japaneseBracket k) :=
      (hT j k).trans (div_le_div₀ hC (mul_le_of_le_one_right hC hexp)
        (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) hden)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans_eq ?_
    rw [div_pow]; ring
  have h_eq : T = mkHilbertSchmidtCLM (seqMatrixEntry T) h_hs := by
    apply ext_seqMatrixEntry; intro j k
    rw [seqMatrixEntry_mkHilbertSchmidtCLM]
  rw [h_eq]
  exact isCompactOperator_mkHilbertSchmidtCLM (seqMatrixEntry T) h_hs

/-! ### 2. Tail-sum estimates for the four-regime remainder bound -/

private lemma tsum_inv_jb_sq_le_convConst :
    (∑' j : ℤ, 1 / (japaneseBracket j) ^ 2) ≤ convConst 2 := by
  rw [convConst_def]
  have heq : (∑' j : ℤ, 1 / (japaneseBracket j) ^ 2) =
      ∑' k : ℤ, 1 / (japaneseBracket k) ^ (2 : ℝ) :=
    tsum_congr fun k ↦ by norm_num
  rw [heq]
  have hnn : 0 ≤ ∑' k : ℤ, 1 / (japaneseBracket k) ^ (2 : ℝ) :=
    tsum_nonneg fun k ↦ div_nonneg zero_le_one (japaneseBracket_rpow_pos k 2).le
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) + 1) := by norm_num
  linarith [mul_le_mul_of_nonneg_right hpow hnn]

private lemma tsum_inv_jb_three_halves_le_convConst :
    (∑' j : ℤ, 1 / (japaneseBracket j) ^ (3 / 2 : ℝ)) ≤ convConst (3 / 2) := by
  rw [convConst_def]
  have hnn : 0 ≤ ∑' k : ℤ, 1 / (japaneseBracket k) ^ (3 / 2 : ℝ) :=
    tsum_nonneg fun k ↦ div_nonneg zero_le_one (japaneseBracket_rpow_pos k (3 / 2)).le
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) + 1) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hpow hnn]

private lemma summable_outer_jb_sq (N : ℕ) (C : ℝ) :
    Summable (fun p : ℤ × ℤ ↦
      if (N : ℤ) < |p.1| ∧ (N : ℤ) < |p.2| then
        C ^ 2 / ((japaneseBracket p.1) ^ 2 * (japaneseBracket p.2) ^ 2)
      else 0) := by
  have h1 : Summable (fun j : ℤ ↦ C ^ 2 / (japaneseBracket j) ^ 2) :=
    ((summable_inv_japaneseBracket_pow le_rfl).mul_left (C ^ 2)).congr fun j ↦ by
      simp only [div_eq_mul_inv, one_mul]
  have h2 : Summable (fun k : ℤ ↦ 1 / (japaneseBracket k) ^ 2) :=
    summable_inv_japaneseBracket_pow le_rfl
  have hprod : Summable (fun p : ℤ × ℤ ↦
      (C ^ 2 / (japaneseBracket p.1) ^ 2) * (1 / (japaneseBracket p.2) ^ 2)) :=
    h1.mul_of_nonneg h2 (fun _ ↦ div_nonneg (sq_nonneg C) (japaneseBracket_pow_pos _ 2).le)
      (fun _ ↦ div_nonneg zero_le_one (japaneseBracket_pow_pos _ 2).le)
  refine Summable.of_nonneg_of_le (fun p ↦ by
    split_ifs
    · exact div_nonneg (sq_nonneg C)
        (mul_nonneg (japaneseBracket_pow_pos _ 2).le (japaneseBracket_pow_pos _ 2).le)
    · exact le_rfl) (fun ⟨j, k⟩ ↦ ?_) hprod
  split_ifs
  · exact le_of_eq (by ring)
  · exact mul_nonneg (div_nonneg (sq_nonneg C) (japaneseBracket_pow_pos _ 2).le)
      (div_nonneg zero_le_one (japaneseBracket_pow_pos _ 2).le)

private lemma tsum_outer_jb_sq_le (N : ℕ) (C : ℝ) :
    (∑' p : ℤ × ℤ,
      if (N : ℤ) < |p.1| ∧ (N : ℤ) < |p.2| then
        C ^ 2 / ((japaneseBracket p.1) ^ 2 * (japaneseBracket p.2) ^ 2)
      else 0) ≤
      C ^ 2 * (convConst (3 / 2)) ^ 2 / (N + 1 : ℝ) := by
  have hbase : Summable (fun j : ℤ ↦ 1 / (japaneseBracket j) ^ (3 / 2 : ℝ)) :=
    summable_inv_japaneseBracket_rpow (ν := 3 / 2) (by norm_num)
  have h1 : Summable (fun j : ℤ ↦
      (C ^ 2 / (N + 1 : ℝ)) * (1 / (japaneseBracket j) ^ (3 / 2 : ℝ))) :=
    hbase.mul_left (C ^ 2 / (N + 1 : ℝ))
  have hprod : Summable (fun p : ℤ × ℤ ↦
      ((C ^ 2 / (N + 1 : ℝ)) * (1 / (japaneseBracket p.1) ^ (3 / 2 : ℝ))) *
        (1 / (japaneseBracket p.2) ^ (3 / 2 : ℝ))) :=
    h1.mul_of_nonneg hbase
      (fun _ ↦ mul_nonneg (div_nonneg (sq_nonneg C) (by positivity))
        (div_nonneg zero_le_one (japaneseBracket_rpow_pos _ (3 / 2)).le))
      (fun _ ↦ div_nonneg zero_le_one (japaneseBracket_rpow_pos _ (3 / 2)).le)
  have hpt : ∀ p : ℤ × ℤ,
      (if (N : ℤ) < |p.1| ∧ (N : ℤ) < |p.2| then
        C ^ 2 / ((japaneseBracket p.1) ^ 2 * (japaneseBracket p.2) ^ 2)
      else 0) ≤
      ((C ^ 2 / (N + 1 : ℝ)) * (1 / (japaneseBracket p.1) ^ (3 / 2 : ℝ))) *
        (1 / (japaneseBracket p.2) ^ (3 / 2 : ℝ)) := by
    intro ⟨j, k⟩
    split_ifs with hjk
    · have hj_ge : (N + 1 : ℝ) ≤ japaneseBracket j := by
        have habs : (N + 1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.add_one_le_iff.mpr hjk.1
        linarith [japaneseBracket_def j]
      have hk_ge : (N + 1 : ℝ) ≤ japaneseBracket k := by
        have habs : (N + 1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.add_one_le_iff.mpr hjk.2
        linarith [japaneseBracket_def k]
      have h_half_j : (N + 1 : ℝ) ^ (1 / 2 : ℝ) * (japaneseBracket j) ^ (3 / 2 : ℝ) ≤
          (japaneseBracket j) ^ 2 := by
        have h1' : (N + 1 : ℝ) ^ (1 / 2 : ℝ) ≤ (japaneseBracket j) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hj_ge (by norm_num)
        calc
          (N + 1 : ℝ) ^ (1 / 2 : ℝ) * (japaneseBracket j) ^ (3 / 2 : ℝ)
            ≤ (japaneseBracket j) ^ (1 / 2 : ℝ) * (japaneseBracket j) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h1' (japaneseBracket_rpow_pos j (3 / 2)).le
          _ = (japaneseBracket j) ^ ((1 / 2 : ℝ) + (3 / 2 : ℝ)) :=
              (Real.rpow_add (japaneseBracket_pos j) (1 / 2) (3 / 2)).symm
          _ = (japaneseBracket j) ^ 2 := by norm_num
      have h_half_k : (N + 1 : ℝ) ^ (1 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ) ≤
          (japaneseBracket k) ^ 2 := by
        have h1' : (N + 1 : ℝ) ^ (1 / 2 : ℝ) ≤ (japaneseBracket k) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hk_ge (by norm_num)
        calc
          (N + 1 : ℝ) ^ (1 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ)
            ≤ (japaneseBracket k) ^ (1 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h1' (japaneseBracket_rpow_pos k (3 / 2)).le
          _ = (japaneseBracket k) ^ ((1 / 2 : ℝ) + (3 / 2 : ℝ)) :=
              (Real.rpow_add (japaneseBracket_pos k) (1 / 2) (3 / 2)).symm
          _ = (japaneseBracket k) ^ 2 := by norm_num
      have h_prod_den :
          (N + 1 : ℝ) * ((japaneseBracket j) ^ (3 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ)) ≤
            (japaneseBracket j) ^ 2 * (japaneseBracket k) ^ 2 := by
        have hmul := mul_le_mul h_half_j h_half_k
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (japaneseBracket_rpow_pos _ _).le)
          (sq_nonneg (japaneseBracket j))
        have hN_pow : (N + 1 : ℝ) ^ (1 / 2 : ℝ) * (N + 1 : ℝ) ^ (1 / 2 : ℝ) = (N + 1 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        calc
          (N + 1 : ℝ) * ((japaneseBracket j) ^ (3 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ))
            = ((N + 1 : ℝ) ^ (1 / 2 : ℝ) * (japaneseBracket j) ^ (3 / 2 : ℝ)) *
                ((N + 1 : ℝ) ^ (1 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ)) := by
              calc
                (N + 1 : ℝ) *
                    ((japaneseBracket j) ^ (3 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ))
                  = ((N + 1 : ℝ) ^ (1 / 2 : ℝ) * (N + 1 : ℝ) ^ (1 / 2 : ℝ)) *
                      ((japaneseBracket j) ^ (3 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ)) := by
                    rw [hN_pow]
                _ = ((N + 1 : ℝ) ^ (1 / 2 : ℝ) * (japaneseBracket j) ^ (3 / 2 : ℝ)) *
                      ((N + 1 : ℝ) ^ (1 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ)) := by
                    ring
          _ ≤ (japaneseBracket j) ^ 2 * (japaneseBracket k) ^ 2 := hmul
      have hden_pos :
          0 < (N + 1 : ℝ) *
            ((japaneseBracket j) ^ (3 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ)) :=
        mul_pos (by positivity)
          (mul_pos (japaneseBracket_rpow_pos _ (3 / 2)) (japaneseBracket_rpow_pos _ (3 / 2)))
      have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
      have hjbj : (japaneseBracket j) ^ (3 / 2 : ℝ) ≠ 0 :=
        (japaneseBracket_rpow_pos j (3 / 2)).ne'
      have hjbk : (japaneseBracket k) ^ (3 / 2 : ℝ) ≠ 0 :=
        (japaneseBracket_rpow_pos k (3 / 2)).ne'
      calc
        C ^ 2 / ((japaneseBracket j) ^ 2 * (japaneseBracket k) ^ 2)
          ≤ C ^ 2 / ((N + 1 : ℝ) *
              ((japaneseBracket j) ^ (3 / 2 : ℝ) * (japaneseBracket k) ^ (3 / 2 : ℝ))) :=
            div_le_div_of_nonneg_left (sq_nonneg C) hden_pos h_prod_den
        _ = ((C ^ 2 / (N + 1 : ℝ)) * (1 / (japaneseBracket j) ^ (3 / 2 : ℝ))) *
              (1 / (japaneseBracket k) ^ (3 / 2 : ℝ)) := by
            field_simp [hN1, hjbj, hjbk]
    · exact mul_nonneg
        (mul_nonneg (div_nonneg (sq_nonneg C) (by positivity))
          (div_nonneg zero_le_one (japaneseBracket_rpow_pos _ (3 / 2)).le))
        (div_nonneg zero_le_one (japaneseBracket_rpow_pos _ (3 / 2)).le)
  refine ((summable_outer_jb_sq N C).tsum_le_tsum hpt hprod).trans ?_
  rw [hprod.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right]
  have htsum_nn : 0 ≤ ∑' j : ℤ, 1 / (japaneseBracket j) ^ (3 / 2 : ℝ) :=
    tsum_nonneg fun j ↦ div_nonneg zero_le_one (japaneseBracket_rpow_pos j (3 / 2)).le
  have hprod_le :
      (∑' j : ℤ, 1 / (japaneseBracket j) ^ (3 / 2 : ℝ)) *
        (∑' j : ℤ, 1 / (japaneseBracket j) ^ (3 / 2 : ℝ)) ≤
        convConst (3 / 2) * convConst (3 / 2) :=
    mul_le_mul tsum_inv_jb_three_halves_le_convConst tsum_inv_jb_three_halves_le_convConst
      htsum_nn (convConst_nonneg (3 / 2))
  calc
    (C ^ 2 / (N + 1 : ℝ) * ∑' j : ℤ, 1 / (japaneseBracket j) ^ (3 / 2 : ℝ)) *
        ∑' j : ℤ, 1 / (japaneseBracket j) ^ (3 / 2 : ℝ)
      = (C ^ 2 / (N + 1 : ℝ)) *
          ((∑' j : ℤ, 1 / (japaneseBracket j) ^ (3 / 2 : ℝ)) *
            ∑' j : ℤ, 1 / (japaneseBracket j) ^ (3 / 2 : ℝ)) := by ring
    _ ≤ (C ^ 2 / (N + 1 : ℝ)) * (convConst (3 / 2) * convConst (3 / 2)) :=
        mul_le_mul_of_nonneg_left hprod_le (div_nonneg (sq_nonneg C) (by positivity))
    _ = C ^ 2 * (convConst (3 / 2)) ^ 2 / (N + 1 : ℝ) := by ring

private lemma summable_indicator_symmBox (N : ℕ) :
    Summable (fun k : ℤ ↦ if |k| ≤ (N : ℤ) then (1 : ℝ) else 0) := by
  refine ((summable_inv_japaneseBracket_pow le_rfl).mul_left ((N + 1 : ℝ) ^ 2)).of_nonneg_of_le
    (fun k ↦ by split_ifs <;> norm_num) (fun k ↦ ?_)
  split_ifs with hk
  · have hle : japaneseBracket k ≤ (N + 1 : ℝ) := by
      have habs : |(k : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hk
      linarith [japaneseBracket_def k]
    have hsq : (japaneseBracket k) ^ 2 ≤ (N + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (japaneseBracket_pos k).le hle 2
    rw [mul_one_div, one_le_div (japaneseBracket_pow_pos k 2)]
    exact hsq
  · exact mul_nonneg (by positivity) (div_nonneg zero_le_one (japaneseBracket_pow_pos k 2).le)

private lemma tsum_indicator_symmBox (N : ℕ) :
    (∑' k : ℤ, if |k| ≤ (N : ℤ) then (1 : ℝ) else 0) = (2 * (N : ℝ) + 1) := by
  let s_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  rw [tsum_eq_sum (s := s_N) fun k hk ↦ ite_eq_right_iff.mpr fun habs ↦
    absurd (Finset.mem_Icc.mpr (abs_le.mp habs)) hk]
  have hcard : (s_N.card : ℝ) = 2 * (N : ℝ) + 1 := by
    dsimp only [s_N]
    rw [Int.card_Icc]
    have hdiff : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [hdiff]; push_cast; ring
  have hsum_eq : (∑ k ∈ s_N, if |k| ≤ (N : ℤ) then (1 : ℝ) else 0) = ∑ _k ∈ s_N, (1 : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦
      ite_eq_left_iff.mpr fun hnot ↦ absurd (abs_le.mpr (Finset.mem_Icc.mp hk)) hnot
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

private lemma summable_strip_jb_sq (N : ℕ) (C : ℝ) :
    Summable (fun p : ℤ × ℤ ↦
      if |p.2| ≤ (N : ℤ) ∧ (N : ℤ) < |p.1| then
        C ^ 2 / (japaneseBracket p.1) ^ 4
      else 0) := by
  have h1 : Summable (fun j : ℤ ↦ C ^ 2 / (japaneseBracket j) ^ 4) :=
    ((summable_inv_japaneseBracket_pow (n := 4) (by omega)).mul_left (C ^ 2)).congr fun j ↦ by
      simp only [div_eq_mul_inv, one_mul]
  have hprod : Summable (fun p : ℤ × ℤ ↦
      (C ^ 2 / (japaneseBracket p.1) ^ 4) * (if |p.2| ≤ (N : ℤ) then (1 : ℝ) else 0)) :=
    h1.mul_of_nonneg (summable_indicator_symmBox N)
      (fun _ ↦ div_nonneg (sq_nonneg C) (japaneseBracket_pow_pos _ 4).le)
      (fun _ ↦ by dsimp only; split_ifs <;> norm_num)
  refine Summable.of_nonneg_of_le (fun p ↦ by
    split_ifs
    · exact div_nonneg (sq_nonneg C) (japaneseBracket_pow_pos _ 4).le
    · exact le_rfl) (fun ⟨j, k⟩ ↦ ?_) hprod
  by_cases hk : |k| ≤ (N : ℤ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), mul_one]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg C) (japaneseBracket_pow_pos _ 4).le
  · have hnot : ¬(|k| ≤ (N : ℤ) ∧ (N : ℤ) < |j|) := fun ⟨h1', _⟩ ↦ hk h1'
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero]

private lemma tsum_strip_jb_sq_le (N : ℕ) (C : ℝ) :
    (∑' p : ℤ × ℤ,
      if |p.2| ≤ (N : ℤ) ∧ (N : ℤ) < |p.1| then
        C ^ 2 / (japaneseBracket p.1) ^ 4
      else 0) ≤
      2 * C ^ 2 * convConst 2 / (N + 1 : ℝ) := by
  have h1 : Summable (fun j : ℤ ↦ (C ^ 2 / (N + 1 : ℝ) ^ 2) * (1 / (japaneseBracket j) ^ 2)) :=
    (summable_inv_japaneseBracket_pow le_rfl).mul_left (C ^ 2 / (N + 1 : ℝ) ^ 2)
  have hprod : Summable (fun p : ℤ × ℤ ↦
      ((C ^ 2 / (N + 1 : ℝ) ^ 2) * (1 / (japaneseBracket p.1) ^ 2)) *
        (if |p.2| ≤ (N : ℤ) then (1 : ℝ) else 0)) :=
    h1.mul_of_nonneg (summable_indicator_symmBox N)
      (fun _ ↦ mul_nonneg (div_nonneg (sq_nonneg C) (by positivity))
        (div_nonneg zero_le_one (japaneseBracket_pow_pos _ 2).le))
      (fun _ ↦ by dsimp only; split_ifs <;> norm_num)
  have hpt : ∀ p : ℤ × ℤ,
      (if |p.2| ≤ (N : ℤ) ∧ (N : ℤ) < |p.1| then
        C ^ 2 / (japaneseBracket p.1) ^ 4
      else 0) ≤
      ((C ^ 2 / (N + 1 : ℝ) ^ 2) * (1 / (japaneseBracket p.1) ^ 2)) *
        (if |p.2| ≤ (N : ℤ) then (1 : ℝ) else 0) := by
    intro ⟨j, k⟩
    by_cases hk : |k| ≤ (N : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), mul_one]
      split_ifs with hjk
      · have hj_ge : (N + 1 : ℝ) ≤ japaneseBracket j := by
          have habs : (N + 1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.add_one_le_iff.mpr hjk.2
          linarith [japaneseBracket_def j]
        have hj_sq : (N + 1 : ℝ) ^ 2 ≤ (japaneseBracket j) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hj_ge 2
        have hden_pos : 0 < (N + 1 : ℝ) ^ 2 * (japaneseBracket j) ^ 2 :=
          mul_pos (by positivity) (japaneseBracket_pow_pos _ 2)
        have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
        calc
          C ^ 2 / (japaneseBracket j) ^ 4
            = C ^ 2 / ((japaneseBracket j) ^ 2 * (japaneseBracket j) ^ 2) := by ring
          _ ≤ C ^ 2 / ((N + 1 : ℝ) ^ 2 * (japaneseBracket j) ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg C) hden_pos
                (mul_le_mul_of_nonneg_right hj_sq (japaneseBracket_pow_pos _ 2).le)
          _ = (C ^ 2 / (N + 1 : ℝ) ^ 2) * (1 / (japaneseBracket j) ^ 2) := by
              field_simp [hN1, japaneseBracket_ne_zero j]
      · exact mul_nonneg (div_nonneg (sq_nonneg C) (by positivity))
          (div_nonneg zero_le_one (japaneseBracket_pow_pos _ 2).le)
    · have hnot : ¬(|k| ≤ (N : ℤ) ∧ (N : ℤ) < |j|) := fun ⟨h1', _⟩ ↦ hk h1'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero]
  refine ((summable_strip_jb_sq N C).tsum_le_tsum hpt hprod).trans ?_
  rw [hprod.tsum_prod]
  simp only [tsum_mul_left, tsum_mul_right, tsum_indicator_symmBox]
  have h_num : (2 * (N : ℝ) + 1) ≤ 2 * (N + 1 : ℝ) := by linarith
  have hden_pos : 0 < (N + 1 : ℝ) ^ 2 := by positivity
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  have hcoeff_nn : 0 ≤ C ^ 2 / (N + 1 : ℝ) ^ 2 := by positivity
  calc
    (C ^ 2 / (N + 1 : ℝ) ^ 2 * ∑' j : ℤ, 1 / (japaneseBracket j) ^ 2) * (2 * (N : ℝ) + 1)
      ≤ (C ^ 2 / (N + 1 : ℝ) ^ 2 * convConst 2) * (2 * (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left tsum_inv_jb_sq_le_convConst hcoeff_nn) (by positivity)
    _ = (C ^ 2 * convConst 2 * (2 * (N : ℝ) + 1)) / (N + 1 : ℝ) ^ 2 := by ring
    _ ≤ (C ^ 2 * convConst 2 * (2 * (N + 1 : ℝ))) / (N + 1 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h_num (mul_nonneg (sq_nonneg C) (convConst_nonneg 2)))
          hden_pos.le
    _ = 2 * C ^ 2 * convConst 2 / (N + 1 : ℝ) := by field_simp [hN1]

/-! ### 3. Compactness and norm decay of $\tilde{\mathcal{M}}^{(c)}, \tilde{\mathcal{M}}^{(d)}$ -/

/-- Any operator `tildeMc` satisfying the four-regime decay bounds with
$\alpha \ge 3$ and $\beta \ge 0$ is Hilbert–Schmidt and compact on $\ell^2(\mathbb{Z})$, with
operator norm $O((N + 1)^{-1/2})$. -/
theorem isCompactOperator_and_norm_le_of_four_regime
    {α : ℕ} {β C : ℝ} (hα : 3 ≤ α) (hβ : 0 ≤ β) (hC : 0 ≤ C) (N : ℕ)
    (tildeMc : SeqL2 →L[ℂ] SeqL2)
    (h_four : ∀ j k : ℤ,
      (((N : ℤ) < |j| ∧ (N : ℤ) < |k|) →
        ‖seqMatrixEntry tildeMc j k‖ ≤
          C * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1))) ∧
      ((|k| ≤ (N : ℤ) ∧ (N : ℤ) < |j|) →
        ‖seqMatrixEntry tildeMc j k‖ ≤
          C * Real.exp (-β * (|(j : ℝ)| - (N : ℝ))) / (japaneseBracket j) ^ 2) ∧
      ((|j| ≤ (N : ℤ) ∧ (N : ℤ) < |k|) →
        ‖seqMatrixEntry tildeMc j k‖ ≤
          C * Real.exp (-β * (|(k : ℝ)| - (N : ℝ))) / (japaneseBracket k) ^ 2) ∧
      ((|j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ)) →
        ‖seqMatrixEntry tildeMc j k‖ ≤ C / (N + 1 : ℝ) ^ 2)) :
    IsCompactOperator tildeMc ∧
      ‖tildeMc‖ ≤ C * Real.sqrt (4 + 4 * convConst 2 + (convConst (3 / 2)) ^ 2) /
        Real.sqrt (N + 1 : ℝ) := by
  let s_box : Finset (ℤ × ℤ) :=
    Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  let M_box : ℤ × ℤ → ℝ := fun p ↦
    if p ∈ s_box then C ^ 2 / (N + 1 : ℝ) ^ 4 else 0
  let M_b : ℤ × ℤ → ℝ := fun p ↦
    if |p.2| ≤ (N : ℤ) ∧ (N : ℤ) < |p.1| then C ^ 2 / (japaneseBracket p.1) ^ 4 else 0
  let M_c : ℤ × ℤ → ℝ := fun p ↦
    if |p.1| ≤ (N : ℤ) ∧ (N : ℤ) < |p.2| then C ^ 2 / (japaneseBracket p.2) ^ 4 else 0
  let M_a : ℤ × ℤ → ℝ := fun p ↦
    if (N : ℤ) < |p.1| ∧ (N : ℤ) < |p.2| then
      C ^ 2 / ((japaneseBracket p.1) ^ 2 * (japaneseBracket p.2) ^ 2)
    else 0
  have h_sum_box : Summable M_box := summable_of_ne_finset_zero (s := s_box) fun p hp ↦ by
    simp [M_box, hp]
  have h_sum_b : Summable M_b := summable_strip_jb_sq N C
  have h_sum_c : Summable M_c :=
    ((Equiv.prodComm ℤ ℤ).summable_iff.mpr (summable_strip_jb_sq N C)).congr fun ⟨j, k⟩ ↦ rfl
  have h_sum_a : Summable M_a := summable_outer_jb_sq N C
  have h_pt : ∀ p : ℤ × ℤ, ‖seqMatrixEntry tildeMc p.1 p.2‖ ^ 2 ≤
      M_box p + M_b p + M_c p + M_a p := by
    intro ⟨j, k⟩
    by_cases hj : |j| ≤ (N : ℤ)
    · by_cases hk : |k| ≤ (N : ℤ)
      · have hmem : (j, k) ∈ s_box :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hj),
            Finset.mem_Icc.mpr (abs_le.mp hk)⟩
        have h1 := (h_four j k).2.2.2 ⟨hj, hk⟩
        have hsq : ‖seqMatrixEntry tildeMc j k‖ ^ 2 ≤ C ^ 2 / (N + 1 : ℝ) ^ 4 := by
          refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
          rw [div_pow]; ring
        have hnn : 0 ≤ M_b (j, k) + M_c (j, k) + M_a (j, k) := by
          dsimp only [M_b, M_c, M_a]; positivity
        have hbox_eq : M_box (j, k) = C ^ 2 / (N + 1 : ℝ) ^ 4 :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot
        linarith
      · have hk' : (N : ℤ) < |k| := not_le.mp hk
        have h1 := (h_four j k).2.2.1 ⟨hj, hk'⟩
        have hexp : Real.exp (-β * (|(k : ℝ)| - (N : ℝ))) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hk_ge : (N : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk'.le
          nlinarith
        have h1' : ‖seqMatrixEntry tildeMc j k‖ ≤ C / (japaneseBracket k) ^ 2 := by
          refine h1.trans (div_le_div_of_nonneg_right ?_ (japaneseBracket_pow_pos _ 2).le)
          exact mul_le_of_le_one_right hC hexp
        have hsq : ‖seqMatrixEntry tildeMc j k‖ ^ 2 ≤ C ^ 2 / (japaneseBracket k) ^ 4 := by
          refine (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans_eq ?_
          rw [div_pow]; ring
        have hmc_eq : M_c (j, k) = C ^ 2 / (japaneseBracket k) ^ 4 :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hj, hk'⟩ hnot
        have hnn1 : 0 ≤ M_box (j, k) + M_b (j, k) := by dsimp only [M_box, M_b]; positivity
        have hnn2 : 0 ≤ M_a (j, k) := by dsimp only [M_a]; positivity
        linarith
    · have hj' : (N : ℤ) < |j| := not_le.mp hj
      by_cases hk : |k| ≤ (N : ℤ)
      · have h1 := (h_four j k).2.1 ⟨hk, hj'⟩
        have hexp : Real.exp (-β * (|(j : ℝ)| - (N : ℝ))) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hj_ge : (N : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj'.le
          nlinarith
        have h1' : ‖seqMatrixEntry tildeMc j k‖ ≤ C / (japaneseBracket j) ^ 2 := by
          refine h1.trans (div_le_div_of_nonneg_right ?_ (japaneseBracket_pow_pos _ 2).le)
          exact mul_le_of_le_one_right hC hexp
        have hsq : ‖seqMatrixEntry tildeMc j k‖ ^ 2 ≤ C ^ 2 / (japaneseBracket j) ^ 4 := by
          refine (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans_eq ?_
          rw [div_pow]; ring
        have hmb_eq : M_b (j, k) = C ^ 2 / (japaneseBracket j) ^ 4 :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hk, hj'⟩ hnot
        have hnn1 : 0 ≤ M_box (j, k) := by dsimp only [M_box]; positivity
        have hnn2 : 0 ≤ M_c (j, k) + M_a (j, k) := by dsimp only [M_c, M_a]; positivity
        linarith
      · have hk' : (N : ℤ) < |k| := not_le.mp hk
        have h1 := (h_four j k).1 ⟨hj', hk'⟩
        have hexp : Real.exp (-β * |(j - k : ℝ)|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (j - k : ℝ)])
        have hpow2 : (japaneseBracket (j - k)) ^ 2 ≤ (japaneseBracket (j - k)) ^ (α - 1) :=
          pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
        have hpow : 1 ≤ (japaneseBracket (j - k)) ^ (α - 1) :=
          (one_le_japaneseBracket_pow _ 2).trans hpow2
        have hden : japaneseBracket j * japaneseBracket k ≤
            japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1) :=
          le_mul_of_one_le_right
            (mul_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le) hpow
        have h1' : ‖seqMatrixEntry tildeMc j k‖ ≤
            C / (japaneseBracket j * japaneseBracket k) := by
          refine h1.trans (div_le_div₀ hC (mul_le_of_le_one_right hC hexp)
            (mul_pos (japaneseBracket_pos _) (japaneseBracket_pos _)) hden)
        have hsq : ‖seqMatrixEntry tildeMc j k‖ ^ 2 ≤
            C ^ 2 / ((japaneseBracket j) ^ 2 * (japaneseBracket k) ^ 2) := by
          refine (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans_eq ?_
          rw [div_pow]; ring
        have hma_eq : M_a (j, k) =
            C ^ 2 / ((japaneseBracket j) ^ 2 * (japaneseBracket k) ^ 2) :=
          ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hj', hk'⟩ hnot
        have hnn : 0 ≤ M_box (j, k) + M_b (j, k) + M_c (j, k) := by
          dsimp only [M_box, M_b, M_c]; positivity
        linarith
  have h_hs : Summable (fun p : ℤ × ℤ ↦ ‖seqMatrixEntry tildeMc p.1 p.2‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) h_pt
      (((h_sum_box.add h_sum_b).add h_sum_c).add h_sum_a)
  have h_eq_hs : tildeMc = mkHilbertSchmidtCLM (seqMatrixEntry tildeMc) h_hs := by
    apply ext_seqMatrixEntry; intro j k
    rw [seqMatrixEntry_mkHilbertSchmidtCLM]
  refine ⟨?_, ?_⟩
  · rw [h_eq_hs]
    exact isCompactOperator_mkHilbertSchmidtCLM (seqMatrixEntry tildeMc) h_hs
  · rw [h_eq_hs]
    have h_tsum_box : (∑' p : ℤ × ℤ, M_box p) ≤ 4 * C ^ 2 / (N + 1 : ℝ) := by
      rw [tsum_eq_sum (s := s_box) (fun p hp ↦ by simp [M_box, hp])]
      have hsum : (∑ p ∈ s_box, M_box p) = (s_box.card : ℝ) * (C ^ 2 / (N + 1 : ℝ) ^ 4) := by
        simp [M_box]
      rw [hsum]
      have hcard_1d : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = 2 * (N : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hdiff : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
        rw [hdiff]; push_cast; ring
      have hcard : (s_box.card : ℝ) = (2 * (N : ℝ) + 1) ^ 2 := by
        dsimp only [s_box]; rw [Finset.card_product, Nat.cast_mul, hcard_1d, sq]
      rw [hcard]
      have hle1 : (2 * (N : ℝ) + 1) ^ 2 ≤ (2 * (N + 1 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hden_pos : 0 < (N + 1 : ℝ) ^ 4 := by positivity
      have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
      calc
        (2 * (N : ℝ) + 1) ^ 2 * (C ^ 2 / (N + 1 : ℝ) ^ 4)
          ≤ (2 * (N + 1 : ℝ)) ^ 2 * (C ^ 2 / (N + 1 : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hle1 (div_nonneg (sq_nonneg C) hden_pos.le)
        _ = 4 * C ^ 2 / (N + 1 : ℝ) ^ 2 := by
            field_simp [hN1]; ring
        _ ≤ 4 * C ^ 2 / (N + 1 : ℝ) := by
            have hsq_ge : (N + 1 : ℝ) ≤ (N + 1 : ℝ) ^ 2 := by
              rw [sq]; exact le_mul_of_one_le_right (by positivity) (by linarith)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
    have h_tsum_b : (∑' p : ℤ × ℤ, M_b p) ≤ 2 * C ^ 2 * convConst 2 / (N + 1 : ℝ) :=
      tsum_strip_jb_sq_le N C
    have h_tsum_c : (∑' p : ℤ × ℤ, M_c p) ≤ 2 * C ^ 2 * convConst 2 / (N + 1 : ℝ) := by
      have heq : (∑' p : ℤ × ℤ, M_c p) = ∑' p : ℤ × ℤ, M_b p :=
        (Equiv.prodComm ℤ ℤ).tsum_eq M_b
      rw [heq]; exact tsum_strip_jb_sq_le N C
    have h_tsum_a : (∑' p : ℤ × ℤ, M_a p) ≤ C ^ 2 * (convConst (3 / 2)) ^ 2 / (N + 1 : ℝ) :=
      tsum_outer_jb_sq_le N C
    have h_tsum_all :
        (∑' p : ℤ × ℤ, ‖seqMatrixEntry tildeMc p.1 p.2‖ ^ 2) ≤
          (C * Real.sqrt (4 + 4 * convConst 2 + (convConst (3 / 2)) ^ 2) /
            Real.sqrt (N + 1 : ℝ)) ^ 2 := by
      have hc2 := convConst_nonneg 2
      have hc32 := convConst_nonneg (3 / 2)
      calc
        (∑' p : ℤ × ℤ, ‖seqMatrixEntry tildeMc p.1 p.2‖ ^ 2)
          ≤ ∑' p : ℤ × ℤ, (M_box p + M_b p + M_c p + M_a p) :=
            h_hs.tsum_le_tsum h_pt (((h_sum_box.add h_sum_b).add h_sum_c).add h_sum_a)
        _ = (∑' p : ℤ × ℤ, M_box p) + (∑' p : ℤ × ℤ, M_b p) +
              (∑' p : ℤ × ℤ, M_c p) + (∑' p : ℤ × ℤ, M_a p) := by
            rw [((h_sum_box.add h_sum_b).add h_sum_c).tsum_add h_sum_a,
              (h_sum_box.add h_sum_b).tsum_add h_sum_c, h_sum_box.tsum_add h_sum_b]
        _ ≤ 4 * C ^ 2 / (N + 1 : ℝ) + 2 * C ^ 2 * convConst 2 / (N + 1 : ℝ) +
              2 * C ^ 2 * convConst 2 / (N + 1 : ℝ) +
              C ^ 2 * (convConst (3 / 2)) ^ 2 / (N + 1 : ℝ) :=
            add_le_add (add_le_add (add_le_add h_tsum_box h_tsum_b) h_tsum_c) h_tsum_a
        _ = (C * Real.sqrt (4 + 4 * convConst 2 + (convConst (3 / 2)) ^ 2) /
              Real.sqrt (N + 1 : ℝ)) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            ring
    refine (norm_mkHilbertSchmidtCLM_le (seqMatrixEntry tildeMc) h_hs).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h_tsum_all⟩

/-- Compactness and quantitative $O((N + 1)^{-1/2})$ norm decay of the outer anti-diagonal
operator $\tilde{\mathcal{M}}^{(d)}$. -/
theorem isCompactOperator_and_norm_tildeMd_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ}
    {α γ : ℕ} {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 3 ≤ α)
    {h : ℝ} (hh : 0 < h) (N : ℕ) :
    IsCompactOperator (tildeMd V hV h N) ∧
      ‖tildeMd V hV h N‖ ≤
        (4 * Real.pi * c_v / h) * Real.sqrt (convConst 2) / Real.sqrt (N + 1 : ℝ) := by
  let C_d : ℝ := 4 * Real.pi * c_v / h
  have hC_d : 0 ≤ C_d := div_nonneg (mul_nonneg (by positivity) hV.cv_nonneg) hh.le
  let M_d : ℤ × ℤ → ℝ := fun p ↦
    if p.1 = -p.2 ∧ (N : ℤ) < |p.2| then C_d ^ 2 / (japaneseBracket p.2) ^ 4 else 0
  let f : ℤ → ℤ × ℤ := fun k ↦ (-k, k)
  have hf_inj : Function.Injective f := fun a b hab ↦ (Prod.mk.inj hab).2
  have hf_out : ∀ p : ℤ × ℤ, p ∉ Set.range f → M_d p = 0 := by
    intro ⟨j, k⟩ hnot
    dsimp only [M_d]
    refine ite_eq_right_iff.mpr fun hjk ↦ ?_
    exact False.elim (hnot ⟨k, Prod.ext hjk.1.symm rfl⟩)
  have h_sum_d : Summable M_d := by
    have hbase : Summable (fun k : ℤ ↦ C_d ^ 2 / (japaneseBracket k) ^ 4) :=
      ((summable_inv_japaneseBracket_pow (n := 4) (by omega)).mul_left (C_d ^ 2)).congr fun k ↦ by
        simp only [div_eq_mul_inv, one_mul]
    have he : Summable (M_d ∘ f) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by
        dsimp only [M_d, f, Function.comp_apply]
        split_ifs
        · exact div_nonneg (sq_nonneg C_d) (japaneseBracket_pow_pos _ 4).le
        · exact le_rfl) (fun k ↦ ?_) hbase
      dsimp only [M_d, f, Function.comp_apply]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg C_d) (japaneseBracket_pow_pos _ 4).le
    exact (hf_inj.summable_iff hf_out).mp he
  have h_pt : ∀ p : ℤ × ℤ, ‖seqMatrixEntry (tildeMd V hV h N) p.1 p.2‖ ^ 2 ≤ M_d p := by
    intro ⟨j, k⟩
    rw [seqMatrixEntry_tildeMd]
    dsimp only [M_d]
    by_cases hle : |j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), norm_zero, zero_pow two_ne_zero]
      split_ifs
      · exact div_nonneg (sq_nonneg C_d) (japaneseBracket_pow_pos _ 4).le
      · exact le_rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
      by_cases hjk : j = -k
      · have hk_gt : (N : ℤ) < |k| := by
          by_contra hk_le
          exact hle ⟨by rw [hjk, abs_neg]; exact not_lt.mp hk_le, not_lt.mp hk_le⟩
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hjk, hk_gt⟩ hnot)]
        have h1 := norm_seqMatrixEntry_monodromyMdAt_le V hV hh (2 * Real.pi) j k
        rw [← monodromyMd_def, abs_of_pos Real.two_pi_pos] at h1
        have hexp : Real.exp (-β * |(j - k : ℝ)|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (j - k : ℝ)])
        have hjb_ge : japaneseBracket k ≤ japaneseBracket (j - k) := by
          rw [hjk, japaneseBracket_def, japaneseBracket_def]
          have habs : |(k : ℝ)| ≤ |((-k - k : ℤ) : ℝ)| := by
            push_cast
            have h2 : |-((k : ℝ)) - (k : ℝ)| = 2 * |(k : ℝ)| := by
              rw [show -((k : ℝ)) - (k : ℝ) = -2 * (k : ℝ) by ring, abs_mul, abs_neg,
                abs_of_pos zero_lt_two]
            linarith [abs_nonneg (k : ℝ)]
          linarith
        have hpow_ge : (japaneseBracket k) ^ 2 ≤ (japaneseBracket (j - k)) ^ α :=
          (pow_le_pow_left₀ (japaneseBracket_pos _).le hjb_ge 2).trans
            (pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega))
        have h1' : ‖seqMatrixEntry (monodromyMd V hV h) j k‖ ≤ C_d / (japaneseBracket k) ^ 2 := by
          refine h1.trans (div_le_div₀ hC_d ?_ (japaneseBracket_pow_pos _ 2) hpow_ge)
          have hpi := Real.pi_pos.le
          have hcv := hV.cv_nonneg
          have hmul1 : (2 * Real.pi * c_v / h) * Real.exp (-β * |(j - k : ℝ)|) ≤
              2 * Real.pi * c_v / h :=
            mul_le_of_le_one_right (by positivity) hexp
          refine hmul1.trans (div_le_div_of_nonneg_right ?_ hh.le)
          nlinarith
        refine (pow_le_pow_left₀ (norm_nonneg _) h1' 2).trans_eq ?_
        rw [div_pow]; ring
      · simp [seqMatrixEntry_monodromyMd, hjk]
  have h_hs : Summable (fun p : ℤ × ℤ ↦ ‖seqMatrixEntry (tildeMd V hV h N) p.1 p.2‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) h_pt h_sum_d
  have h_eq_hs : tildeMd V hV h N =
      mkHilbertSchmidtCLM (seqMatrixEntry (tildeMd V hV h N)) h_hs := by
    apply ext_seqMatrixEntry; intro j k
    rw [seqMatrixEntry_mkHilbertSchmidtCLM]
  refine ⟨?_, ?_⟩
  · rw [h_eq_hs]
    exact isCompactOperator_mkHilbertSchmidtCLM (seqMatrixEntry (tildeMd V hV h N)) h_hs
  · rw [h_eq_hs]
    have hsupp : Function.support M_d ⊆ Set.range f := by
      intro ⟨j, k⟩ hp
      rw [Function.mem_support] at hp
      by_contra hnot
      exact hp (hf_out (j, k) hnot)
    have h_tsum_d : (∑' p : ℤ × ℤ, M_d p) = ∑' k : ℤ, M_d (f k) :=
      (hf_inj.tsum_eq hsupp).symm
    have h_tsum_bound :
        (∑' p : ℤ × ℤ, M_d p) ≤
          (C_d * Real.sqrt (convConst 2) / Real.sqrt (N + 1 : ℝ)) ^ 2 := by
      rw [h_tsum_d]
      have hsum1 : Summable (fun k : ℤ ↦ M_d (f k)) := (hf_inj.summable_iff hf_out).mpr h_sum_d
      have hsum2 : Summable (fun k : ℤ ↦
          (C_d ^ 2 / (N + 1 : ℝ)) * (1 / (japaneseBracket k) ^ 2)) :=
        (summable_inv_japaneseBracket_pow le_rfl).mul_left (C_d ^ 2 / (N + 1 : ℝ))
      have hpt_k : ∀ k : ℤ,
          M_d (f k) ≤ (C_d ^ 2 / (N + 1 : ℝ)) * (1 / (japaneseBracket k) ^ 2) := by
        intro k
        dsimp only [M_d, f]
        split_ifs with hk
        · have hk_ge : (N + 1 : ℝ) ≤ japaneseBracket k := by
            have habs : (N + 1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.add_one_le_iff.mpr hk.2
            linarith [japaneseBracket_def k]
          have h1_le : (1 : ℝ) ≤ (N + 1 : ℝ) := by linarith
          have hden_pos : 0 < (N + 1 : ℝ) * (japaneseBracket k) ^ 2 :=
            mul_pos (by positivity) (japaneseBracket_pow_pos _ 2)
          have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
          calc
            C_d ^ 2 / (japaneseBracket k) ^ 4
              = C_d ^ 2 / ((japaneseBracket k) ^ 2 * (japaneseBracket k) ^ 2) := by ring
            _ ≤ C_d ^ 2 / ((N + 1 : ℝ) * (japaneseBracket k) ^ 2) := by
                have hmul : (N + 1 : ℝ) * (japaneseBracket k) ^ 2 ≤
                    (japaneseBracket k) ^ 2 * (japaneseBracket k) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (hk_ge.trans (by
                      rw [sq]; exact le_mul_of_one_le_right (japaneseBracket_pos k).le
                        (one_le_japaneseBracket k)))
                    (japaneseBracket_pow_pos _ 2).le
                exact div_le_div_of_nonneg_left (sq_nonneg C_d) hden_pos hmul
            _ = (C_d ^ 2 / (N + 1 : ℝ)) * (1 / (japaneseBracket k) ^ 2) := by
                field_simp [hN1, japaneseBracket_ne_zero k]
        · exact mul_nonneg (div_nonneg (sq_nonneg C_d) (by positivity))
            (div_nonneg zero_le_one (japaneseBracket_pow_pos _ 2).le)
      refine (hsum1.tsum_le_tsum hpt_k hsum2).trans ?_
      rw [tsum_mul_left]
      calc
        (C_d ^ 2 / (N + 1 : ℝ)) * ∑' k : ℤ, 1 / (japaneseBracket k) ^ 2
          ≤ (C_d ^ 2 / (N + 1 : ℝ)) * convConst 2 :=
            mul_le_mul_of_nonneg_left tsum_inv_jb_sq_le_convConst
              (div_nonneg (sq_nonneg C_d) (by positivity))
        _ = (C_d * Real.sqrt (convConst 2) / Real.sqrt (N + 1 : ℝ)) ^ 2 := by
            simp only [div_pow, mul_pow, Real.sq_sqrt (convConst_nonneg 2),
              Real.sq_sqrt (show (0 : ℝ) ≤ (N + 1 : ℝ) by positivity)]
            dsimp only [C_d]
            ring
    refine (norm_mkHilbertSchmidtCLM_le (seqMatrixEntry (tildeMd V hV h N)) h_hs).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      (h_hs.tsum_le_tsum h_pt h_sum_d).trans h_tsum_bound⟩

end Papers.arxiv_2404_06999
