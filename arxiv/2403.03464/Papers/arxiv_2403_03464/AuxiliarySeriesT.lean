module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v1),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.AuxiliarySeries

/-!
# Closed-Form Evaluations and Parity Specializations for $T_M$ and $\widetilde{T}_M$

This module completes Appendix B (Lemma `\ref{le:T-Exp}`) of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v1`), proving the closed-form product
evaluations and even/odd parity specializations for the five-variable constrained auxiliary series
$T_M$ and $\widetilde{T}_M$ in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2403_03464.auxSeriesT_eq`, `auxSeriesTTilde_eq`, `auxSeriesT_two_mul`,
  `auxSeriesT_two_mul_add_one`, `auxSeriesTTilde_two_mul`, `auxSeriesTTilde_two_mul_add_one`
  (and `*_complex` specializations): closed-form product evaluations and parity specializations
  for $T_M$ and $\widetilde{T}_M$.

## Source correspondence

Corresponds to Lemma `\ref{le:T-Exp}` (`\eqref{eq:TM-exp}`, `\eqref{eq:TM-exp-tilde}`,
`\eqref{eq:T-2M}`, `\eqref{eq:T-2M+1}`, and even/odd $\widetilde{T}_M$) in Appendix B of
`main.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_03464

section SeriesTMain

private lemma sum_qCV_general {K : Type*} [Field K] {q₀ c : K}
    (hq0 : q₀ ≠ 0) (hq1 : ∀ k : ℕ, 1 - q₀ ^ (k + 1) ≠ 0)
    (U W : ℕ) (hc : TauCeti.qPochhammer c q₀ U ≠ 0) :
    ∑ n ∈ Finset.range (U + 1),
      TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ n *
        TauCeti.qPochhammer ((q₀ ^ W)⁻¹) q₀ n /
        (TauCeti.qPochhammer q₀ q₀ n * TauCeti.qPochhammer c q₀ n) * q₀ ^ n =
      TauCeti.qPochhammer (c * q₀ ^ W) q₀ U *
        q₀ ^ (-((U : ℤ) * (W : ℤ))) / TauCeti.qPochhammer c q₀ U := by
  let term : ℕ → ℕ → K → ℕ → K := fun A B d n ↦
    TauCeti.qPochhammer ((q₀ ^ A)⁻¹) q₀ n * TauCeti.qPochhammer ((q₀ ^ B)⁻¹) q₀ n /
      (TauCeti.qPochhammer q₀ q₀ n * TauCeti.qPochhammer d q₀ n) * q₀ ^ n
  let S : ℕ → ℕ → K → K := fun A B d ↦ ∑ n ∈ Finset.range (A + 1), term A B d n
  change S U W c = _
  induction U generalizing W c with
  | zero => simp [S, term]
  | succ U ih =>
    rcases eq_or_ne W 0 with rfl | hW0
    · dsimp [S]; rw [Finset.sum_range_succ']
      have hzero : (∑ k ∈ Finset.range (U + 1), term (U + 1) 0 c (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [term, TauCeti.qPochhammer_one_left_succ]
      rw [hzero, zero_add]; simp [term, div_self hc]
    · obtain ⟨W', rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
      have hc_U : TauCeti.qPochhammer c q₀ U ≠ 0 := by
        rw [TauCeti.qPochhammer_succ] at hc; exact left_ne_zero_of_mul hc
      have hc_left := TauCeti.qPochhammer_succ_left c q₀ U
      have hc1 : 1 - c ≠ 0 := by rw [hc_left] at hc; exact left_ne_zero_of_mul hc
      have hc_qU : TauCeti.qPochhammer (c * q₀) q₀ U ≠ 0 := by
        rw [hc_left] at hc; exact right_ne_zero_of_mul hc
      have hpoch_diff : ∀ k : ℕ,
          TauCeti.qPochhammer ((q₀ ^ (U + 1))⁻¹) q₀ (k + 1) =
            TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ (k + 1) -
              (q₀ ^ (U + 1))⁻¹ * (1 - q₀ ^ (k + 1)) *
                TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ k := fun k ↦ by
        rw [TauCeti.qPochhammer_succ_left ((q₀ ^ (U + 1))⁻¹) q₀ k,
          TauCeti.qPochhammer_succ ((q₀ ^ U)⁻¹) q₀ k,
          show (q₀ ^ (U + 1))⁻¹ * q₀ = (q₀ ^ U)⁻¹ by
            rw [pow_succ]; field_simp [hq0, pow_ne_zero U hq0]]
        have hqpow : (q₀ ^ (U + 1))⁻¹ * q₀ ^ (k + 1) = (q₀ ^ U)⁻¹ * q₀ ^ k := by
          rw [pow_succ q₀ U, pow_succ' q₀ k]; field_simp [hq0, pow_ne_zero U hq0]
        linear_combination -TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ k * hqpow
      dsimp [S]; rw [Finset.sum_range_succ']
      have hterm0 : term (U + 1) (W' + 1) c 0 = 1 := by simp [term]
      rw [hterm0]
      have hsplit_sum :
          (∑ k ∈ Finset.range (U + 1), term (U + 1) (W' + 1) c (k + 1)) =
          (∑ k ∈ Finset.range (U + 1), term U (W' + 1) c (k + 1)) -
          (q₀ ^ U)⁻¹ * (1 - (q₀ ^ (W' + 1))⁻¹) / (1 - c) * S U W' (c * q₀) := by
        dsimp [S]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk; dsimp [term]; rw [hpoch_diff k]
        have hW_step :
            TauCeti.qPochhammer ((q₀ ^ (W' + 1))⁻¹) q₀ (k + 1) =
              (1 - (q₀ ^ (W' + 1))⁻¹) * TauCeti.qPochhammer ((q₀ ^ W')⁻¹) q₀ k := by
          rw [TauCeti.qPochhammer_succ_left,
            show (q₀ ^ (W' + 1))⁻¹ * q₀ = (q₀ ^ W')⁻¹ by
              rw [pow_succ]; field_simp [hq0, pow_ne_zero W' hq0]]
        have hq_step : TauCeti.qPochhammer q₀ q₀ (k + 1) =
            TauCeti.qPochhammer q₀ q₀ k * (1 - q₀ ^ (k + 1)) := by
          rw [TauCeti.qPochhammer_succ, ← pow_succ']
        have hqk_ne : TauCeti.qPochhammer q₀ q₀ k ≠ 0 := by
          rw [TauCeti.qPochhammer_ne_zero_iff]
          exact fun j _ hj ↦ hq1 j (by rw [pow_succ', hj, sub_self])
        have hck_ne : TauCeti.qPochhammer (c * q₀) q₀ k ≠ 0 := by
          rw [TauCeti.qPochhammer_ne_zero_iff]
          exact fun j hjk ↦ TauCeti.qPochhammer_ne_zero_iff.mp hc_qU j (by omega)
        have hU_step : (q₀ ^ (U + 1))⁻¹ * q₀ ^ (k + 1) = (q₀ ^ U)⁻¹ * q₀ ^ k := by
          rw [pow_succ q₀ U, pow_succ' q₀ k]; field_simp [hq0, pow_ne_zero U hq0]
        rw [hW_step, hq_step, TauCeti.qPochhammer_succ_left c q₀ k]
        calc
          _ = TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ (k + 1) *
                ((1 - (q₀ ^ (W' + 1))⁻¹) * TauCeti.qPochhammer ((q₀ ^ W')⁻¹) q₀ k) /
                (TauCeti.qPochhammer q₀ q₀ k * (1 - q₀ ^ (k + 1)) *
                  ((1 - c) * TauCeti.qPochhammer (c * q₀) q₀ k)) * q₀ ^ (k + 1) -
              ((q₀ ^ (U + 1))⁻¹ * q₀ ^ (k + 1)) * (1 - (q₀ ^ (W' + 1))⁻¹) / (1 - c) *
                (TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ k *
                  TauCeti.qPochhammer ((q₀ ^ W')⁻¹) q₀ k /
                  (TauCeti.qPochhammer q₀ q₀ k * TauCeti.qPochhammer (c * q₀) q₀ k)) := by
              field_simp [hq1 k, hqk_ne, hc1, hck_ne]
          _ = _ := by rw [hU_step]; ring
      have hfirst :
          1 + (∑ k ∈ Finset.range (U + 1), term U (W' + 1) c (k + 1)) =
            TauCeti.qPochhammer (c * q₀ ^ (W' + 1)) q₀ U *
              q₀ ^ (-((U : ℤ) * ((W' + 1 : ℕ) : ℤ))) / TauCeti.qPochhammer c q₀ U := by
        have hdrop :
            (∑ k ∈ Finset.range (U + 1), term U (W' + 1) c (k + 1)) =
            ∑ k ∈ Finset.range U, term U (W' + 1) c (k + 1) := by
          rw [Finset.sum_range_succ]; dsimp [term]
          rw [QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0 (by omega : U < U + 1)]; simp
        have htermU0 : term U (W' + 1) c 0 = 1 := by simp [term]
        rw [hdrop, ← ih (W' + 1) hc_U]
        dsimp [S]; rw [Finset.sum_range_succ' _ U, htermU0, add_comm]
      rw [hsplit_sum, add_comm _ 1, ← add_sub_assoc, hfirst, ih W' hc_qU,
        show c * q₀ * q₀ ^ W' = c * q₀ ^ (W' + 1) by rw [mul_assoc, ← pow_succ']]
      have hqU_ne : q₀ ^ U ≠ 0 := pow_ne_zero U hq0
      have hqW_ne : q₀ ^ (W' + 1) ≠ 0 := pow_ne_zero (W' + 1) hq0
      have hz1 : q₀ ^ (-((U : ℤ) * ((W' + 1 : ℕ) : ℤ))) =
          q₀ ^ (-(((U + 1 : ℕ) : ℤ) * ((W' + 1 : ℕ) : ℤ))) * q₀ ^ (W' + 1) := by
        rw [← zpow_natCast q₀ (W' + 1), ← zpow_add₀ hq0]; congr 1; push_cast; ring
      have hzW : q₀ ^ (-((U : ℤ) * (W' : ℤ))) =
          q₀ ^ (-(((U + 1 : ℕ) : ℤ) * ((W' + 1 : ℕ) : ℤ))) * q₀ ^ (U + W' + 1) := by
        rw [← zpow_natCast q₀ (U + W' + 1), ← zpow_add₀ hq0]; congr 1; push_cast; ring
      have hq_simp : (q₀ ^ U)⁻¹ * (1 - (q₀ ^ (W' + 1))⁻¹) * q₀ ^ (U + W' + 1) =
          q₀ ^ (W' + 1) - 1 := by
        rw [Nat.add_assoc, pow_add q₀ U (W' + 1)]
        field_simp [hqU_ne, hqW_ne]
      apply mul_left_cancel₀ hc
      rw [mul_sub, mul_div_cancel₀ _ hc, TauCeti.qPochhammer_succ (c * q₀ ^ (W' + 1)) q₀ U]
      have ht1 : TauCeti.qPochhammer c q₀ (U + 1) *
          (TauCeti.qPochhammer (c * q₀ ^ (W' + 1)) q₀ U *
            q₀ ^ (-((U : ℤ) * ((W' + 1 : ℕ) : ℤ))) / TauCeti.qPochhammer c q₀ U) =
          TauCeti.qPochhammer (c * q₀ ^ (W' + 1)) q₀ U *
            q₀ ^ (-(((U + 1 : ℕ) : ℤ) * ((W' + 1 : ℕ) : ℤ))) *
            ((1 - c * q₀ ^ U) * q₀ ^ (W' + 1)) := by
        rw [TauCeti.qPochhammer_succ c q₀ U, mul_comm (TauCeti.qPochhammer c q₀ U), mul_assoc,
          mul_div_cancel₀ _ hc_U, hz1]; ring
      have ht2 : TauCeti.qPochhammer c q₀ (U + 1) *
          ((q₀ ^ U)⁻¹ * (1 - (q₀ ^ (W' + 1))⁻¹) / (1 - c) *
            (TauCeti.qPochhammer (c * q₀ ^ (W' + 1)) q₀ U *
              q₀ ^ (-((U : ℤ) * (W' : ℤ))) / TauCeti.qPochhammer (c * q₀) q₀ U)) =
          TauCeti.qPochhammer (c * q₀ ^ (W' + 1)) q₀ U *
            q₀ ^ (-(((U + 1 : ℕ) : ℤ) * ((W' + 1 : ℕ) : ℤ))) * (q₀ ^ (W' + 1) - 1) := by
        rw [hc_left, hzW, ← hq_simp]; field_simp [hc1, hc_qU]
      rw [ht1, ht2]; simp only [Nat.cast_add, Nat.cast_one]; ring

private lemma sum_step3_raw {K : Type*} [Field K] {q₀ : K}
    (hq0 : q₀ ≠ 0) (hq : ∀ k : ℕ, 1 - q₀ ^ (2 * k + 2) ≠ 0)
    (U V : ℕ) (hUV : 0 < U + V) :
    ∑ n ∈ Finset.range (min U V + 1),
      q₀ ^ ((n : ℤ) ^ 2 - ((U : ℤ) + (V : ℤ) - 1) * (n : ℤ)) /
        (TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) n *
          TauCeti.qPochhammer q₀ q₀ (U - n) *
          TauCeti.qPochhammer q₀ q₀ (V - n)) =
      q₀ ^ (-((U : ℤ) * (V : ℤ))) * (q₀ ^ U + q₀ ^ V) *
        TauCeti.qPochhammer (-q₀) q₀ (U + V - 1) /
        (TauCeti.qPochhammer q₀ q₀ U * TauCeti.qPochhammer q₀ q₀ V *
          TauCeti.qPochhammer (-q₀) q₀ U * TauCeti.qPochhammer (-q₀) q₀ V) := by
  have hq1 : ∀ k : ℕ, 1 - q₀ ^ (k + 1) ≠ 0 := one_sub_pow_succ_of_two_mul hq
  have hq_ne : ∀ m : ℕ, TauCeti.qPochhammer q₀ q₀ m ≠ 0 := qPochhammer_self_ne_zero_of_two_mul hq
  have hneg_ne : ∀ m : ℕ, TauCeti.qPochhammer (-q₀) q₀ m ≠ 0 :=
    qPochhammer_neg_self_ne_zero_of_two_mul hq
  let term : ℕ → ℕ → ℕ → K := fun A B n ↦
    TauCeti.qPochhammer ((q₀ ^ A)⁻¹) q₀ n * TauCeti.qPochhammer ((q₀ ^ B)⁻¹) q₀ n /
      (TauCeti.qPochhammer q₀ q₀ n * TauCeti.qPochhammer (-q₀) q₀ n) * q₀ ^ n
  let G : ℕ → ℕ → K := fun A B ↦ ∑ n ∈ Finset.range (A + 1), term A B n
  let G2 : ℕ → ℕ → K := fun A B ↦ ∑ n ∈ Finset.range (A + 1), term A B n * q₀ ^ n
  apply mul_left_cancel₀ (mul_ne_zero (hq_ne U) (hq_ne V))
  rw [Finset.mul_sum]
  have hterm : ∀ n ∈ Finset.range (min U V + 1),
      (TauCeti.qPochhammer q₀ q₀ U * TauCeti.qPochhammer q₀ q₀ V) *
        (q₀ ^ ((n : ℤ) ^ 2 - ((U : ℤ) + (V : ℤ) - 1) * (n : ℤ)) /
          (TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) n *
            TauCeti.qPochhammer q₀ q₀ (U - n) * TauCeti.qPochhammer q₀ q₀ (V - n))) =
      term U V n * q₀ ^ n := fun n hn ↦ by
    rw [Finset.mem_range] at hn
    have ⟨hnU, hnV⟩ : n ≤ U ∧ n ≤ V := by omega
    dsimp [term]
    rw [QCalculus.qPochhammer_inv_pow_eq hq0 hnU (hq_ne (U - n)),
      QCalculus.qPochhammer_inv_pow_eq hq0 hnV (hq_ne (V - n)),
      QCalculus.qPochhammer_sq_sq q₀ q₀ n]
    have hneg_cancel : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hqpow :
        q₀ ^ Nat.choose n 2 * (q₀ ^ (U * n))⁻¹ * (q₀ ^ Nat.choose n 2 * (q₀ ^ (V * n))⁻¹) *
          (q₀ ^ n * q₀ ^ n) =
        q₀ ^ ((n : ℤ) ^ 2 - ((U : ℤ) + (V : ℤ) - 1) * (n : ℤ)) := by
      rw [← zpow_natCast q₀ (Nat.choose n 2), ← zpow_natCast q₀ (U * n), ← zpow_neg,
        ← zpow_natCast q₀ (V * n), ← zpow_neg, ← zpow_natCast q₀ n,
        ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1; have hn2 := two_mul_choose_two_add n; zify at hn2 ⊢; linear_combination hn2
    have hqUn_ne : q₀ ^ (U * n) ≠ 0 := pow_ne_zero _ hq0
    have hqVn_ne : q₀ ^ (V * n) ≠ 0 := pow_ne_zero _ hq0
    calc
      _ = ((-1 : K) ^ n * (-1 : K) ^ n) *
            (q₀ ^ Nat.choose n 2 * (q₀ ^ (U * n))⁻¹ * (q₀ ^ Nat.choose n 2 * (q₀ ^ (V * n))⁻¹) *
              (q₀ ^ n * q₀ ^ n)) *
            (TauCeti.qPochhammer q₀ q₀ U * TauCeti.qPochhammer q₀ q₀ V) /
            (TauCeti.qPochhammer q₀ q₀ n * TauCeti.qPochhammer (-q₀) q₀ n *
              TauCeti.qPochhammer q₀ q₀ (U - n) * TauCeti.qPochhammer q₀ q₀ (V - n)) := by
            rw [hneg_cancel, hqpow]; ring
      _ = _ := by
            field_simp [hq_ne n, hneg_ne n, hq_ne (U - n), hq_ne (V - n), hqUn_ne, hqVn_ne]
  rw [Finset.sum_congr rfl hterm]
  have hwiden : (∑ n ∈ Finset.range (min U V + 1), term U V n * q₀ ^ n) = G2 U V := by
    refine Finset.sum_subset (fun n hn ↦ by rw [Finset.mem_range] at hn ⊢; omega) ?_
    intro n hn hnot; rw [Finset.mem_range] at hn hnot; dsimp [term]
    rw [QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0 (by omega : V < n)]; simp
  rw [hwiden]
  rcases eq_or_ne V 0 with rfl | hV0
  · obtain ⟨U', rfl⟩ : ∃ U', U = U' + 1 := ⟨U - 1, by omega⟩
    dsimp [G2]; rw [Finset.sum_range_succ']
    have hzero : (∑ k ∈ Finset.range (U' + 1), term (U' + 1) 0 (k + 1) * q₀ ^ (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [term, TauCeti.qPochhammer_one_left_succ]
    rw [hzero, zero_add]; simp only [term, TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero,
      mul_zero, neg_zero, zpow_zero, TauCeti.qPochhammer_succ (-q₀) q₀ U']
    have h1 : 1 - -q₀ * q₀ ^ U' = q₀ ^ (U' + 1) + 1 := by rw [pow_succ']; ring
    have h1_ne : q₀ ^ (U' + 1) + 1 ≠ 0 := by
      rw [add_comm]; exact one_add_pow_succ_of_two_mul hq U'
    rw [h1]; field_simp [hq_ne (U' + 1), hneg_ne U', h1_ne]
  · obtain ⟨V', rfl⟩ : ∃ V', V = V' + 1 := ⟨V - 1, by omega⟩
    have hqV1_ne : q₀ ^ (V' + 1) ≠ 0 := pow_ne_zero (V' + 1) hq0
    have hcancel : q₀ ^ (V' + 1) * (q₀ ^ (V' + 1))⁻¹ = 1 := mul_inv_cancel₀ hqV1_ne
    have hsplit : G2 U (V' + 1) =
        q₀ ^ (V' + 1) * G U (V' + 1) - q₀ ^ (V' + 1) * (1 - (q₀ ^ (V' + 1))⁻¹) * G U V' := by
      dsimp [G2, G]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hV_step :
          (1 - (q₀ ^ (V' + 1))⁻¹) * TauCeti.qPochhammer ((q₀ ^ V')⁻¹) q₀ n =
            (1 - (q₀ ^ (V' + 1))⁻¹ * q₀ ^ n) *
              TauCeti.qPochhammer ((q₀ ^ (V' + 1))⁻¹) q₀ n := by
        have h1 := TauCeti.qPochhammer_succ_left ((q₀ ^ (V' + 1))⁻¹) q₀ n
        have h2 := TauCeti.qPochhammer_succ ((q₀ ^ (V' + 1))⁻¹) q₀ n
        rw [show (q₀ ^ (V' + 1))⁻¹ * q₀ = (q₀ ^ V')⁻¹ by
          rw [pow_succ]; field_simp [hq0, pow_ne_zero V' hq0]] at h1
        rw [← h1, h2, mul_comm]
      dsimp [term]
      have hnum_eq :
          q₀ ^ (V' + 1) * (TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ n *
              TauCeti.qPochhammer ((q₀ ^ (V' + 1))⁻¹) q₀ n * q₀ ^ n) -
            q₀ ^ (V' + 1) * (1 - (q₀ ^ (V' + 1))⁻¹) *
              (TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ n *
                TauCeti.qPochhammer ((q₀ ^ V')⁻¹) q₀ n * q₀ ^ n) =
          TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ n *
            TauCeti.qPochhammer ((q₀ ^ (V' + 1))⁻¹) q₀ n * q₀ ^ n * q₀ ^ n := by
        have h1 : q₀ ^ (V' + 1) * (TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ n *
              TauCeti.qPochhammer ((q₀ ^ (V' + 1))⁻¹) q₀ n * q₀ ^ n) -
            q₀ ^ (V' + 1) * (1 - (q₀ ^ (V' + 1))⁻¹) *
              (TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ n *
                TauCeti.qPochhammer ((q₀ ^ V')⁻¹) q₀ n * q₀ ^ n) =
            TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ n * (q₀ ^ (V' + 1) * q₀ ^ n *
              (TauCeti.qPochhammer ((q₀ ^ (V' + 1))⁻¹) q₀ n -
                (1 - (q₀ ^ (V' + 1))⁻¹) * TauCeti.qPochhammer ((q₀ ^ V')⁻¹) q₀ n)) := by ring
        rw [h1, hV_step,
          show TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ n * (q₀ ^ (V' + 1) * q₀ ^ n *
              (TauCeti.qPochhammer ((q₀ ^ (V' + 1))⁻¹) q₀ n -
                (1 - (q₀ ^ (V' + 1))⁻¹ * q₀ ^ n) *
                  TauCeti.qPochhammer ((q₀ ^ (V' + 1))⁻¹) q₀ n)) =
            TauCeti.qPochhammer ((q₀ ^ U)⁻¹) q₀ n * ((q₀ ^ (V' + 1) * (q₀ ^ (V' + 1))⁻¹) *
              (TauCeti.qPochhammer ((q₀ ^ (V' + 1))⁻¹) q₀ n * (q₀ ^ n * q₀ ^ n))) by ring,
          hcancel, one_mul]; ring
      simp only [div_eq_mul_inv]
      linear_combination -(TauCeti.qPochhammer q₀ q₀ n * TauCeti.qPochhammer (-q₀) q₀ n)⁻¹ *
        hnum_eq
    have hG1 : G U (V' + 1) =
        TauCeti.qPochhammer (-q₀ * q₀ ^ (V' + 1)) q₀ U *
          q₀ ^ (-((U : ℤ) * ((V' + 1 : ℕ) : ℤ))) / TauCeti.qPochhammer (-q₀) q₀ U :=
      sum_qCV_general hq0 hq1 U (V' + 1) (hneg_ne U)
    have hG0 : G U V' =
        TauCeti.qPochhammer (-q₀ * q₀ ^ V') q₀ U *
          q₀ ^ (-((U : ℤ) * (V' : ℤ))) / TauCeti.qPochhammer (-q₀) q₀ U :=
      sum_qCV_general hq0 hq1 U V' (hneg_ne U)
    rw [hsplit, hG1, hG0]
    have hnegV_succ : TauCeti.qPochhammer (-q₀) q₀ (V' + 1) =
        TauCeti.qPochhammer (-q₀) q₀ V' * (1 + q₀ ^ (V' + 1)) := by
      rw [TauCeti.qPochhammer_succ, neg_mul, ← pow_succ']; ring
    have hcomb1 :
        TauCeti.qPochhammer (-q₀ * q₀ ^ (V' + 1)) q₀ U / TauCeti.qPochhammer (-q₀) q₀ U =
          TauCeti.qPochhammer (-q₀) q₀ (U + V') * (1 + q₀ ^ (U + V' + 1)) /
            (TauCeti.qPochhammer (-q₀) q₀ U * TauCeti.qPochhammer (-q₀) q₀ (V' + 1)) := by
      rw [div_eq_div_iff (hneg_ne U) (mul_ne_zero (hneg_ne U) (hneg_ne (V' + 1)))]
      have ha := TauCeti.qPochhammer_add (-q₀) q₀ (V' + 1) U
      rw [show V' + 1 + U = (U + V') + 1 by omega,
        TauCeti.qPochhammer_succ (-q₀) q₀ (U + V'), neg_mul, ← pow_succ'] at ha
      linear_combination -TauCeti.qPochhammer (-q₀) q₀ U * ha
    have hcomb2 :
        TauCeti.qPochhammer (-q₀ * q₀ ^ V') q₀ U / TauCeti.qPochhammer (-q₀) q₀ U =
          TauCeti.qPochhammer (-q₀) q₀ (U + V') * (1 + q₀ ^ (V' + 1)) /
            (TauCeti.qPochhammer (-q₀) q₀ U * TauCeti.qPochhammer (-q₀) q₀ (V' + 1)) := by
      rw [div_eq_div_iff (hneg_ne U) (mul_ne_zero (hneg_ne U) (hneg_ne (V' + 1))), hnegV_succ]
      have ha := TauCeti.qPochhammer_add (-q₀) q₀ V' U
      rw [show V' + U = U + V' by omega] at ha
      linear_combination -(TauCeti.qPochhammer (-q₀) q₀ U * (1 + q₀ ^ (V' + 1))) * ha
    have hz_rel : q₀ ^ (-((U : ℤ) * (V' : ℤ))) =
        q₀ ^ (-((U : ℤ) * ((V' + 1 : ℕ) : ℤ))) * q₀ ^ U := by
      rw [← zpow_natCast q₀ U, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    have hbr :
        q₀ ^ (V' + 1) * (1 + q₀ ^ (U + V' + 1)) -
          q₀ ^ (V' + 1) * (1 - (q₀ ^ (V' + 1))⁻¹) * q₀ ^ U * (1 + q₀ ^ (V' + 1)) =
        q₀ ^ U + q₀ ^ (V' + 1) := by
      rw [Nat.add_assoc, pow_add q₀ U (V' + 1), mul_sub (q₀ ^ (V' + 1)) 1, mul_one, hcancel]; ring
    rw [mul_div_right_comm _ (q₀ ^ _), mul_div_right_comm _ (q₀ ^ _),
      hcomb1, hcomb2, hz_rel, show U + (V' + 1) - 1 = U + V' by omega]
    calc
      _ = q₀ ^ (-((U : ℤ) * ((V' + 1 : ℕ) : ℤ))) *
            (q₀ ^ (V' + 1) * (1 + q₀ ^ (U + V' + 1)) -
              q₀ ^ (V' + 1) * (1 - (q₀ ^ (V' + 1))⁻¹) * q₀ ^ U * (1 + q₀ ^ (V' + 1))) *
            TauCeti.qPochhammer (-q₀) q₀ (U + V') /
            (TauCeti.qPochhammer (-q₀) q₀ U * TauCeti.qPochhammer (-q₀) q₀ (V' + 1)) := by
            field_simp [hneg_ne U, hneg_ne (V' + 1)]
      _ = _ := by rw [hbr]; field_simp [hq_ne U, hq_ne (V' + 1), hneg_ne U, hneg_ne (V' + 1)]

private lemma sum_step3_qBinom {K : Type*} [Field K] {q₀ : K}
    (hq0 : q₀ ≠ 0) (hq : ∀ k : ℕ, 1 - q₀ ^ (2 * k + 2) ≠ 0)
    (N U : ℕ) (hU : U ≤ N + 1) :
    ∑ n ∈ Finset.range (min U (N + 1 - U) + 1),
      q₀ ^ ((n : ℤ) ^ 2 - ((U : ℤ) + ((N + 1 - U : ℕ) : ℤ) - 1) * (n : ℤ)) /
        (TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) n *
          TauCeti.qPochhammer q₀ q₀ (U - n) *
          TauCeti.qPochhammer q₀ q₀ (N + 1 - U - n)) =
      (1 / TauCeti.qPochhammer q₀ q₀ (N + 1)) *
        (q₀ ^ ((U : ℤ) * (1 - ((N + 1 - U : ℕ) : ℤ))) * QAnalogue.qBinom (q₀ ^ 2) N U +
          if U = 0 then 0 else
            q₀ ^ (-(((U : ℤ) - 1) * ((N + 1 - U : ℕ) : ℤ))) *
              QAnalogue.qBinom (q₀ ^ 2) N (U - 1)) := by
  let V : ℕ := N + 1 - U
  have hUV : U + V = N + 1 := by dsimp [V]; omega
  have hq_sq : ∀ k : ℕ, 1 - (q₀ ^ 2) ^ (k + 1) ≠ 0 := fun k ↦ by
    rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]; exact hq k
  rw [sum_step3_raw hq0 hq U V (by omega), show U + V - 1 = N by omega]
  have hqN_ne : TauCeti.qPochhammer q₀ q₀ N ≠ 0 := qPochhammer_self_ne_zero_of_two_mul hq N
  have hsqU_ne : TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) U ≠ 0 := qPochhammer_sq_ne_zero hq_sq U
  have hsqV_ne : TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) V ≠ 0 := qPochhammer_sq_ne_zero hq_sq V
  have h1N1_ne : 1 - q₀ ^ (N + 1) ≠ 0 := one_sub_pow_succ_of_two_mul hq N
  let D : K := TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) U * TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) V
  have hden_eq : TauCeti.qPochhammer q₀ q₀ U * TauCeti.qPochhammer q₀ q₀ V *
      TauCeti.qPochhammer (-q₀) q₀ U * TauCeti.qPochhammer (-q₀) q₀ V = D := by
    dsimp [D]; rw [QCalculus.qPochhammer_sq_sq q₀ q₀ U, QCalculus.qPochhammer_sq_sq q₀ q₀ V]; ring
  have hsplit_pow : (1 - q₀ ^ (N + 1)) * (q₀ ^ U + q₀ ^ V) =
      q₀ ^ U * (1 - (q₀ ^ 2) ^ V) + q₀ ^ V * (1 - (q₀ ^ 2) ^ U) := by
    rw [← pow_mul q₀ 2 V, ← pow_mul q₀ 2 U, ← hUV, pow_add q₀ U V,
      show q₀ ^ (2 * V) = q₀ ^ V * q₀ ^ V by rw [show 2 * V = V + V by omega, pow_add],
      show q₀ ^ (2 * U) = q₀ ^ U * q₀ ^ U by rw [show 2 * U = U + U by omega, pow_add]]; ring
  have hp1 : q₀ ^ (-((U : ℤ) * (V : ℤ))) * (q₀ ^ U * (1 - (q₀ ^ 2) ^ V)) *
      TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) N / D =
      q₀ ^ ((U : ℤ) * (1 - (V : ℤ))) * QAnalogue.qBinom (q₀ ^ 2) N U := by
    rcases eq_or_ne U (N + 1) with rfl | hUN
    · have hV0 : V = 0 := by dsimp [V]; omega
      rw [hV0, QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_succ_self N)]; simp
    · have hV_succ : V = (N - U) + 1 := by dsimp [V]; omega
      have hsqNU_ne : TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) (N - U) ≠ 0 :=
        qPochhammer_sq_ne_zero hq_sq (N - U)
      dsimp [D]
      rw [hV_succ, TauCeti.qPochhammer_succ (q₀ ^ 2) (q₀ ^ 2) (N - U), ← pow_succ' (q₀ ^ 2),
        QCalculus.qBinom_eq_qPochhammer_div (by omega) hsqU_ne hsqNU_ne]
      have hz : q₀ ^ (-((U : ℤ) * (((N - U + 1 : ℕ) : ℤ)))) * q₀ ^ U =
          q₀ ^ ((U : ℤ) * (1 - ((N - U + 1 : ℕ) : ℤ))) := by
        rw [← zpow_natCast q₀ U, ← zpow_add₀ hq0]; congr 1; ring
      rw [← hz]; field_simp [hsqU_ne, hsqNU_ne, hq_sq (N - U)]
  have hp2 : q₀ ^ (-((U : ℤ) * (V : ℤ))) * (q₀ ^ V * (1 - (q₀ ^ 2) ^ U)) *
      TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) N / D =
      if U = 0 then 0 else
        q₀ ^ (-(((U : ℤ) - 1) * (V : ℤ))) * QAnalogue.qBinom (q₀ ^ 2) N (U - 1) := by
    rcases eq_or_ne U 0 with rfl | hU0
    · simp
    · rw [ite_eq_right hU0]
      obtain ⟨U', rfl⟩ : ∃ U', U = U' + 1 := ⟨U - 1, by omega⟩
      have hNU' : N - U' = V := by dsimp [V]; omega
      have hsqU'_ne : TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) U' ≠ 0 :=
        qPochhammer_sq_ne_zero hq_sq U'
      have hexp : -(((U' : ℤ) + 1 - 1) * (V : ℤ)) = -((U' : ℤ) * (V : ℤ)) := by ring
      dsimp [D]
      rw [TauCeti.qPochhammer_succ (q₀ ^ 2) (q₀ ^ 2) U',
        ← pow_succ' (q₀ ^ 2), QCalculus.qBinom_eq_qPochhammer_div (by omega) hsqU'_ne
          (hNU'.symm ▸ hsqV_ne), hNU', hexp]
      have hz : q₀ ^ (-(((U' + 1 : ℕ) : ℤ) * (V : ℤ))) * q₀ ^ V =
          q₀ ^ (-((U' : ℤ) * (V : ℤ))) := by
        rw [← zpow_natCast q₀ V, ← zpow_add₀ hq0]; congr 1; push_cast; ring
      rw [← hz]; field_simp [hsqU'_ne, hsqV_ne, hq_sq U']; exact mul_comm _ _
  have hD_ne : D ≠ 0 := mul_ne_zero hsqU_ne hsqV_ne
  rw [hden_eq, TauCeti.qPochhammer_succ q₀ q₀ N, ← pow_succ' q₀ N, ← hp1, ← hp2]
  field_simp [hqN_ne, h1N1_ne, hD_ne]
  rw [QCalculus.qPochhammer_sq_sq q₀ q₀ N, ← hsplit_pow]; ring

private lemma auxSeriesTCore_zero {K : Type*} [Field K] (z₁ z₂ q ε : K) :
    auxSeriesTCore 0 z₁ z₂ q ε = 1 := by
  rw [auxSeriesTCore_def, sum_auxTupleFinset_eq_sum_UVn 0 (auxTerm z₁ z₂ q ε)]
  simp [auxTerm_def, auxExponent_def]

private lemma auxSeriesTCore_succ {K : Type*} [Field K] (N : ℕ) {z₁ z₂ q ε : K}
    (hε : ε ^ 2 = 1) (hq0 : q ≠ 0) (hz2 : z₂ ≠ 0)
    (hq : ∀ k : ℕ, 1 - q ^ (2 * k + 2) ≠ 0) :
    auxSeriesTCore (N + 1) z₁ z₂ q ε =
      (ε * z₁ + ε ^ (N + 1) * z₂) * z₂ ^ N * (ε * q) ^ Nat.choose (N + 1) 2 *
        TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q ^ (1 - (N : ℤ))) (q ^ 2) N /
        TauCeti.qPochhammer (ε * q) (ε * q) (N + 1) := by
  let q₀ : K := ε * q
  have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
  have hq₀0 : q₀ ≠ 0 := mul_ne_zero hε0 hq0
  have hq₀_sq : q₀ ^ 2 = q ^ 2 := by dsimp [q₀]; rw [mul_pow, hε, one_mul]
  have hq₀_2k : ∀ k : ℕ, 1 - q₀ ^ (2 * k + 2) ≠ 0 := fun k ↦ by
    dsimp [q₀]
    rw [mul_pow, show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul ε 2 (k + 1), hε, one_pow, one_mul]
    exact hq k
  rw [auxSeriesTCore_def, sum_auxTupleFinset_eq_sum_UVn (N + 1) (auxTerm z₁ z₂ q ε)]
  let C : ℕ → K := fun U ↦
    ε ^ (N + 1 + U * (N + 1 - U)) * z₁ ^ U * z₂ ^ (N + 1 - U) *
      (q₀ ^ Nat.choose (N + 1) 2 / TauCeti.qPochhammer q₀ q₀ (N + 1))
  have hU_term : ∀ U ∈ Finset.range (N + 1 + 1),
      (∑ n ∈ Finset.range (min U (N + 1 - U) + 1),
        ∑ N₁ ∈ Finset.range (U - n + 1),
          ∑ N₂ ∈ Finset.range (N + 1 - U - n + 1),
            auxTerm z₁ z₂ q ε N₁ N₂ n (U - n - N₁) (N + 1 - U - n - N₂)) =
      C U * (q₀ ^ ((U : ℤ) * (1 - ((N + 1 - U : ℕ) : ℤ))) * QAnalogue.qBinom (q ^ 2) N U +
        if U = 0 then 0 else
          q₀ ^ (-(((U : ℤ) - 1) * ((N + 1 - U : ℕ) : ℤ))) *
            QAnalogue.qBinom (q ^ 2) N (U - 1)) := fun U hU ↦ by
    have hU_le : U ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hU)
    let V : ℕ := N + 1 - U
    have hUV : U + V = N + 1 := by dsimp [V]; omega
    have hn_term : ∀ n ∈ Finset.range (min U V + 1),
        (∑ N₁ ∈ Finset.range (U - n + 1),
          ∑ N₂ ∈ Finset.range (V - n + 1),
            auxTerm z₁ z₂ q ε N₁ N₂ n (U - n - N₁) (V - n - N₂)) =
        ε ^ (N + 1 + U * V) * z₁ ^ U * z₂ ^ V * q₀ ^ Nat.choose (N + 1) 2 *
          (q₀ ^ ((n : ℤ) ^ 2 - ((U : ℤ) + (V : ℤ) - 1) * (n : ℤ)) /
            (TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) n *
              TauCeti.qPochhammer q₀ q₀ (U - n) * TauCeti.qPochhammer q₀ q₀ (V - n))) :=
      fun n hn ↦ by
        rw [Finset.mem_range] at hn
        have ⟨hnU, hnV⟩ : n ≤ U ∧ n ≤ V := by omega
        have hfactor_inner :
            (∑ N₁ ∈ Finset.range (U - n + 1), ∑ N₂ ∈ Finset.range (V - n + 1),
              auxTerm z₁ z₂ q ε N₁ N₂ n (U - n - N₁) (V - n - N₂)) =
            (ε ^ (U - n) * ε ^ (V - n) * z₁ ^ U * z₂ ^ V * q ^ (U * V) /
              TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) n) *
              (∑ N₁ ∈ Finset.range (U - n + 1),
                q₀ ^ (N₁ ^ 2 + (U - n - N₁) ^ 2 - N₁) /
                  (TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) N₁ *
                    TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) (U - n - N₁))) *
              (∑ N₂ ∈ Finset.range (V - n + 1),
                q₀ ^ (N₂ ^ 2 + (V - n - N₂) ^ 2 - N₂) /
                  (TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) N₂ *
                    TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) (V - n - N₂))) := by
          rw [Finset.mul_sum (a := ε ^ (U - n) * ε ^ (V - n) * z₁ ^ U * z₂ ^ V * q ^ (U * V) /
              TauCeti.qPochhammer (q₀ ^ 2) (q₀ ^ 2) n), Finset.sum_mul]
          refine Finset.sum_congr rfl fun N₁ h1 ↦ ?_
          have h1_le : N₁ ≤ U - n := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun N₂ h2 ↦ ?_
          have h2_le : N₂ ≤ V - n := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
          rw [auxTerm_def, show N₁ + n + (U - n - N₁) = U by omega,
            show N₂ + n + (V - n - N₂) = V by omega,
            auxExponent_eq hnU hnV h1_le h2_le, pow_add ε N₁ N₂,
            pow_add q (U * V + _), pow_add q (U * V), hq₀_sq]
          have hs1 := sign_pow_quad_eq hε (q := q) h1_le
          have hs2 := sign_pow_quad_eq hε (q := q) h2_le
          dsimp [q₀]
          have hnum : ε ^ N₁ * ε ^ N₂ * z₁ ^ U * z₂ ^ V *
              (q ^ (U * V) * q ^ (N₁ ^ 2 + (U - n - N₁) ^ 2 - N₁) *
                q ^ (N₂ ^ 2 + (V - n - N₂) ^ 2 - N₂)) =
              ε ^ (U - n) * ε ^ (V - n) * z₁ ^ U * z₂ ^ V * q ^ (U * V) *
                (ε * q) ^ (N₁ ^ 2 + (U - n - N₁) ^ 2 - N₁) *
                (ε * q) ^ (N₂ ^ 2 + (V - n - N₂) ^ 2 - N₂) := by
            calc
              ε ^ N₁ * ε ^ N₂ * z₁ ^ U * z₂ ^ V *
                  (q ^ (U * V) * q ^ (N₁ ^ 2 + (U - n - N₁) ^ 2 - N₁) *
                    q ^ (N₂ ^ 2 + (V - n - N₂) ^ 2 - N₂))
                = (ε ^ N₁ * q ^ (N₁ ^ 2 + (U - n - N₁) ^ 2 - N₁)) *
                    (ε ^ N₂ * q ^ (N₂ ^ 2 + (V - n - N₂) ^ 2 - N₂)) *
                    (z₁ ^ U * z₂ ^ V * q ^ (U * V)) := by ring
              _ = _ := by rw [hs1, hs2]; ring
          rw [hnum]; ring
        rw [hfactor_inner, sum_step2 hq₀_2k (U - n), sum_step2 hq₀_2k (V - n)]
        have hε_comb : ε ^ (U - n) * ε ^ (V - n) * q ^ (U * V) =
            ε ^ (N + 1 + U * V) * q₀ ^ (U * V) := by
          have hq_eq : q = ε * q₀ := by dsimp [q₀]; rw [← mul_assoc, ← sq, hε, one_mul]
          rw [hq_eq, mul_pow, show ε ^ (U - n) * ε ^ (V - n) * (ε ^ (U * V) * q₀ ^ (U * V)) =
            ε ^ (U - n + (V - n) + U * V) * q₀ ^ (U * V) by rw [pow_add, pow_add]; ring]
          congr 1
          have h_exp : (U - n) + (V - n) + U * V + 2 * n = N + 1 + U * V := by omega
          calc
            ε ^ (U - n + (V - n) + U * V)
              = ε ^ (U - n + (V - n) + U * V) * (ε ^ 2) ^ n := by rw [hε, one_pow, mul_one]
            _ = ε ^ (N + 1 + U * V) := by rw [← pow_mul, ← pow_add, h_exp]
        have hq₀_exp :
            q₀ ^ (U * V) * q₀ ^ Nat.choose (U - n) 2 * q₀ ^ Nat.choose (V - n) 2 =
              q₀ ^ Nat.choose (N + 1) 2 *
                q₀ ^ ((n : ℤ) ^ 2 - ((U : ℤ) + (V : ℤ) - 1) * (n : ℤ)) := by
          rw [← zpow_natCast q₀ (U * V), ← zpow_natCast q₀ (Nat.choose (U - n) 2),
            ← zpow_natCast q₀ (Nat.choose (V - n) 2), ← zpow_natCast q₀ (Nat.choose (N + 1) 2),
            ← zpow_add₀ hq₀0, ← zpow_add₀ hq₀0, ← zpow_add₀ hq₀0]
          congr 1
          have h1 := two_mul_choose_two_add (U - n); have h2 := two_mul_choose_two_add (V - n)
          have h3 := two_mul_choose_two_add (N + 1)
          zify [hnU, hnV, hUV] at h1 h2 h3 ⊢; nlinarith
        have hqUV_ne : q₀ ^ (U * V) ≠ 0 := pow_ne_zero _ hq₀0
        have hprod :
            (ε ^ (U - n) * ε ^ (V - n) * q ^ (U * V)) *
              (q₀ ^ Nat.choose (U - n) 2 * q₀ ^ Nat.choose (V - n) 2) =
            ε ^ (N + 1 + U * V) * q₀ ^ Nat.choose (N + 1) 2 *
              q₀ ^ ((n : ℤ) ^ 2 - ((U : ℤ) + (V : ℤ) - 1) * (n : ℤ)) := by
          apply mul_left_cancel₀ hqUV_ne
          calc
            _ = (ε ^ (U - n) * ε ^ (V - n) * q ^ (U * V)) *
                  (q₀ ^ (U * V) * q₀ ^ Nat.choose (U - n) 2 * q₀ ^ Nat.choose (V - n) 2) := by ring
            _ = _ := by rw [hε_comb, hq₀_exp]; ring
        rw [div_mul_div_comm, div_mul_div_comm,
          show (ε ^ (U - n) * ε ^ (V - n) * z₁ ^ U * z₂ ^ V * q ^ (U * V) *
              q₀ ^ Nat.choose (U - n) 2 * q₀ ^ Nat.choose (V - n) 2) =
            ((ε ^ (U - n) * ε ^ (V - n) * q ^ (U * V)) *
              (q₀ ^ Nat.choose (U - n) 2 * q₀ ^ Nat.choose (V - n) 2)) * (z₁ ^ U * z₂ ^ V) by ring,
          hprod]; simp only [div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl hn_term, ← Finset.mul_sum, sum_step3_qBinom hq₀0 hq₀_2k N U hU_le,
      hq₀_sq]
    dsimp [C, V]; ring
  rw [Finset.sum_congr rfl hU_term]
  have hsplit_U :
      (∑ U ∈ Finset.range (N + 1 + 1),
        C U * (q₀ ^ ((U : ℤ) * (1 - ((N + 1 - U : ℕ) : ℤ))) * QAnalogue.qBinom (q ^ 2) N U +
          if U = 0 then 0 else
            q₀ ^ (-(((U : ℤ) - 1) * ((N + 1 - U : ℕ) : ℤ))) *
              QAnalogue.qBinom (q ^ 2) N (U - 1))) =
      ∑ U ∈ Finset.range (N + 1),
        (C U * (q₀ ^ ((U : ℤ) * (1 - ((N + 1 - U : ℕ) : ℤ))) * QAnalogue.qBinom (q ^ 2) N U) +
          C (U + 1) * (q₀ ^ (-((((U + 1 : ℕ) : ℤ) - 1) * ((N - U : ℕ) : ℤ))) *
            QAnalogue.qBinom (q ^ 2) N U)) := by
    simp_rw [mul_add]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_succ_self N)]; simp
    · rw [Finset.sum_range_succ']; simp
  have hε_inv : ∀ k : ℕ, (ε ^ k)⁻¹ = ε ^ k := fun k ↦
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul, hε, one_pow])
  rw [hsplit_U,
    show -ε * z₁ * z₂⁻¹ * q ^ (1 - (N : ℤ)) = -(ε * z₁ * z₂⁻¹) * q ^ (1 - (N : ℤ)) by ring,
    ← qBinom_zpow_sum N (ε * z₁ * z₂⁻¹) q hq0, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hUN : U ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hU)
  have h1V : (1 - ((N + 1 - U : ℕ) : ℤ)) = -((N - U : ℕ) : ℤ) := by
    zify [hUN, show U ≤ N + 1 by omega]; ring
  have hq₀B : q₀ ^ (-((U : ℤ) * ((N - U : ℕ) : ℤ))) =
      ε ^ (U * (N - U)) * q ^ (-((U : ℤ) * ((N - U : ℕ) : ℤ))) := by
    rw [show -((U : ℤ) * ((N - U : ℕ) : ℤ)) = -((U * (N - U) : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, show q₀ = ε * q from rfl, mul_pow, mul_inv,
      ← zpow_natCast q (U * (N - U)), ← zpow_neg, hε_inv, Nat.cast_mul]
  have hq₀A : q₀ ^ ((U : ℤ) * (1 - ((N + 1 - U : ℕ) : ℤ))) =
      ε ^ (U * (N - U)) * q ^ (-((U : ℤ) * ((N - U : ℕ) : ℤ))) := by
    rw [h1V, mul_neg]; exact hq₀B
  have hεA : ε ^ (N + 1 + U * (N + 1 - U)) * ε ^ (U * (N - U)) = ε ^ (N + 1) * ε ^ U := by
    rw [← pow_add, show N + 1 + U * (N + 1 - U) + U * (N - U) =
        (N + 1 + U) + 2 * (U * (N - U)) by zify [hUN, show U ≤ N + 1 by omega]; ring,
      pow_add, pow_mul, hε, one_pow, mul_one, pow_add]
  have hεB : ε ^ (N + 1 + (U + 1) * (N - U)) * ε ^ (U * (N - U)) = ε * ε ^ U := by
    rw [← pow_add, show N + 1 + (U + 1) * (N - U) + U * (N - U) =
        (1 + U) + 2 * (N - U + U * (N - U)) by zify [hUN]; ring,
      pow_add, pow_mul, hε, one_pow, mul_one, pow_add, pow_one]
  have hz2_cancel : z₂ ^ N * (z₂⁻¹) ^ U = z₂ ^ (N - U) := by
    conv_lhs => rw [show N = (N - U) + U by omega, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz2, one_pow, mul_one]
  have hzA : z₁ ^ U * z₂ ^ (N + 1 - U) = z₂ * z₂ ^ N * (z₁ * z₂⁻¹) ^ U := by
    rw [show N + 1 - U = 1 + (N - U) by omega, pow_add, pow_one, mul_pow, ← hz2_cancel]; ring
  have hzB : z₁ ^ (U + 1) * z₂ ^ (N - U) = z₁ * z₂ ^ N * (z₁ * z₂⁻¹) ^ U := by
    rw [pow_succ', mul_pow, ← hz2_cancel]; ring
  dsimp [C]
  rw [Nat.add_sub_add_right N 1 U, add_sub_cancel_right (U : ℤ) 1, hq₀A, hq₀B,
    mul_assoc (ε ^ (N + 1 + U * (N + 1 - U))), mul_assoc (ε ^ (N + 1 + (U + 1) * (N - U))),
    hzA, hzB]
  calc
    _ = ((ε ^ (N + 1 + U * (N + 1 - U)) * ε ^ (U * (N - U))) * z₂ +
          (ε ^ (N + 1 + (U + 1) * (N - U)) * ε ^ (U * (N - U))) * z₁) *
          z₂ ^ N * q₀ ^ Nat.choose (N + 1) 2 *
          (QAnalogue.qBinom (q ^ 2) N U * (z₁ * z₂⁻¹) ^ U *
            q ^ (-((U : ℤ) * ((N - U : ℕ) : ℤ)))) /
          TauCeti.qPochhammer q₀ q₀ (N + 1) := by ring
    _ = _ := by
          rw [hεA, hεB, mul_assoc ε z₁ z₂⁻¹, mul_pow ε (z₁ * z₂⁻¹)]; dsimp [q₀]; ring

private lemma auxSeriesTCore_two_mul {K : Type*} [Field K] (M : ℕ) {z₁ z₂ q ε : K}
    (hε : ε ^ 2 = 1) (hq0 : q ≠ 0) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0)
    (hq : ∀ k : ℕ, 1 - q ^ (2 * k + 2) ≠ 0) :
    auxSeriesTCore (2 * M) z₁ z₂ q ε =
      z₁ ^ M * z₂ ^ M * q ^ (M ^ 2) *
        TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹) (q ^ 2) M *
        TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂) (q ^ 2) M /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer (ε * q) (q ^ 2) M) := by
  cases M with
  | zero => simp [auxSeriesTCore_zero]
  | succ m =>
    have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
    have ht : -ε * z₁ * z₂⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hε0) hz1) (inv_ne_zero hz2)
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      auxSeriesTCore_succ (2 * m + 1) hε hq0 hz2 hq, qPochhammer_shift_odd m ht hq0]
    have hinv : (-ε * z₁ * z₂⁻¹)⁻¹ * q ^ 2 = -ε * z₁⁻¹ * z₂ * q ^ 2 := by
      field_simp [hε0, hz1, hz2]; linear_combination hε
    have hp1 : (ε * z₁ + ε ^ ((2 * m + 1) + 1) * z₂) *
        TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q ^ 2) (q ^ 2) m =
        z₂ * TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹) (q ^ 2) (m + 1) := by
      rw [show (2 * m + 1) + 1 = 2 * (m + 1) by omega, pow_mul, hε, one_pow,
        TauCeti.qPochhammer_succ_left (-ε * z₁ * z₂⁻¹) (q ^ 2) m,
        show ε * z₁ + 1 * z₂ = z₂ * (1 - -ε * z₁ * z₂⁻¹) by field_simp [hz2]; ring, mul_assoc]
    have hp2 : (1 - -ε * z₁ * z₂⁻¹) *
        TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂ * q ^ 2) (q ^ 2) m =
        ε * z₁ * z₂⁻¹ * TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂) (q ^ 2) (m + 1) := by
      rw [TauCeti.qPochhammer_succ_left (-ε * z₁⁻¹ * z₂) (q ^ 2) m,
        show 1 - -ε * z₁ * z₂⁻¹ = ε * z₁ * z₂⁻¹ * (1 - -ε * z₁⁻¹ * z₂) by
          field_simp [hε0, hz1, hz2]; linear_combination -z₂ * hε, mul_assoc]
    have hsign_q : (ε * q) ^ Nat.choose ((2 * m + 1) + 1) 2 *
        ((-1 : K) ^ m * (-ε * z₁ * z₂⁻¹) ^ m) * (ε * z₁ * z₂⁻¹) =
        z₁ ^ (m + 1) * (z₂⁻¹) ^ (m + 1) * q ^ Nat.choose ((2 * m + 1) + 1) 2 := by
      have hnegε : (-1 : K) ^ m * (-ε * z₁ * z₂⁻¹) ^ m = ε ^ m * (z₁ ^ m * (z₂⁻¹) ^ m) := by
        rw [← mul_pow, show (-1 : K) * (-ε * z₁ * z₂⁻¹) = ε * (z₁ * z₂⁻¹) by ring,
          mul_pow, mul_pow]
      have hε_pow : ε ^ Nat.choose ((2 * m + 1) + 1) 2 * ε ^ m * ε = 1 := by
        have hc := two_mul_choose_two_add ((2 * m + 1) + 1)
        have hexp : Nat.choose ((2 * m + 1) + 1) 2 + m + 1 = 2 * ((m + 1) * (m + 1)) := by nlinarith
        rw [← pow_add, ← pow_succ, hexp, pow_mul, hε, one_pow]
      rw [hnegε, mul_pow ε q,
        show ε ^ Nat.choose ((2 * m + 1) + 1) 2 * q ^ Nat.choose ((2 * m + 1) + 1) 2 *
            (ε ^ m * (z₁ ^ m * (z₂⁻¹) ^ m)) * (ε * z₁ * z₂⁻¹) =
          (ε ^ Nat.choose ((2 * m + 1) + 1) 2 * ε ^ m * ε) *
            (z₁ * z₁ ^ m) * (z₂⁻¹ * (z₂⁻¹) ^ m) * q ^ Nat.choose ((2 * m + 1) + 1) 2 by ring,
        hε_pow, one_mul, ← pow_succ' z₁ m, ← pow_succ' (z₂⁻¹) m]
    have hz_pow : z₂ * (z₁ ^ (m + 1) * (z₂⁻¹) ^ (m + 1)) * z₂ ^ (2 * m + 1) =
        z₁ ^ (m + 1) * z₂ ^ (m + 1) := by
      rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add z₂ m (m + 1),
        show z₂ * (z₁ ^ (m + 1) * (z₂⁻¹) ^ (m + 1)) * (z₂ ^ m * z₂ ^ (m + 1)) =
          z₁ ^ (m + 1) * (z₂ * z₂ ^ m) * (z₂ ^ (m + 1) * (z₂⁻¹) ^ (m + 1)) by ring,
        ← pow_succ' z₂ m, ← mul_pow z₂ (z₂⁻¹) (m + 1), mul_inv_cancel₀ hz2, one_pow, mul_one]
    have hden_two : TauCeti.qPochhammer (ε * q) (ε * q) ((2 * m + 1) + 1) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (m + 1) *
          TauCeti.qPochhammer (ε * q) (q ^ 2) (m + 1) := by
      have hsq : (ε * q) ^ 2 = q ^ 2 := by rw [mul_pow, hε, one_mul]
      rw [show (2 * m + 1) + 1 = 2 * (m + 1) by omega,
        QCalculus.qPochhammer_two_mul (ε * q) (ε * q) (m + 1), ← sq (ε * q), hsq, mul_comm]
    rw [hinv, hden_two]; congr 1
    calc
      _ = ((ε * z₁ + ε ^ ((2 * m + 1) + 1) * z₂) *
              TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q ^ 2) (q ^ 2) m) *
            ((1 - -ε * z₁ * z₂⁻¹) * TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂ * q ^ 2) (q ^ 2) m) *
            z₂ ^ (2 * m + 1) *
            ((ε * q) ^ Nat.choose ((2 * m + 1) + 1) 2 * ((-1 : K) ^ m * (-ε * z₁ * z₂⁻¹) ^ m)) *
            ((q ^ 2) ^ Nat.choose (m + 1) 2)⁻¹ := by ring
      _ = (z₂ * (z₁ ^ (m + 1) * (z₂⁻¹) ^ (m + 1)) * z₂ ^ (2 * m + 1)) *
            (q ^ Nat.choose ((2 * m + 1) + 1) 2 * ((q ^ 2) ^ Nat.choose (m + 1) 2)⁻¹) *
            TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹) (q ^ 2) (m + 1) *
            TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂) (q ^ 2) (m + 1) := by
            rw [hp1, hp2,
              show z₂ * TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹) (q ^ 2) (m + 1) *
                  (ε * z₁ * z₂⁻¹ * TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂) (q ^ 2) (m + 1)) *
                  z₂ ^ (2 * m + 1) *
                  ((ε * q) ^ Nat.choose ((2 * m + 1) + 1) 2 *
                    ((-1 : K) ^ m * (-ε * z₁ * z₂⁻¹) ^ m)) *
                  ((q ^ 2) ^ Nat.choose (m + 1) 2)⁻¹ =
                z₂ * ((ε * q) ^ Nat.choose ((2 * m + 1) + 1) 2 *
                    ((-1 : K) ^ m * (-ε * z₁ * z₂⁻¹) ^ m) * (ε * z₁ * z₂⁻¹)) *
                  z₂ ^ (2 * m + 1) * ((q ^ 2) ^ Nat.choose (m + 1) 2)⁻¹ *
                  TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹) (q ^ 2) (m + 1) *
                  TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂) (q ^ 2) (m + 1) by ring, hsign_q]; ring
      _ = _ := by rw [hz_pow, pow_choose_two_even_succ m hq0]

private lemma auxSeriesTCore_two_mul_add_one {K : Type*} [Field K] (M : ℕ) {z₁ z₂ q ε : K}
    (hε : ε ^ 2 = 1) (hq0 : q ≠ 0) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0)
    (hq : ∀ k : ℕ, 1 - q ^ (2 * k + 2) ≠ 0) :
    auxSeriesTCore (2 * M + 1) z₁ z₂ q ε =
      ε * ((z₁ + z₂) * z₁ ^ M * z₂ ^ M * q ^ (M * (M + 1)) *
        TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q) (q ^ 2) M *
        TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂ * q) (q ^ 2) M /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
          TauCeti.qPochhammer (ε * q) (q ^ 2) (M + 1))) := by
  have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
  have ht : -ε * z₁ * z₂⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hε0) hz1) (inv_ne_zero hz2)
  rw [auxSeriesTCore_succ (2 * M) hε hq0 hz2 hq, qPochhammer_shift_even M ht hq0]
  have hinv : (-ε * z₁ * z₂⁻¹)⁻¹ * q = -ε * z₁⁻¹ * z₂ * q := by
    field_simp [hε0, hz1, hz2]; linear_combination hε
  have hsign1 : ε * z₁ + ε ^ (2 * M + 1) * z₂ = ε * (z₁ + z₂) := by
    rw [pow_add, pow_mul, hε, one_pow, one_mul, pow_one]; ring
  have hsign2 :
      (ε * q) ^ Nat.choose (2 * M + 1) 2 * ((-1 : K) ^ M * (-ε * z₁ * z₂⁻¹ * q) ^ M) =
        z₁ ^ M * (z₂⁻¹) ^ M * q ^ M * q ^ Nat.choose (2 * M + 1) 2 := by
    have hnegε : (-1 : K) ^ M * (-ε * z₁ * z₂⁻¹ * q) ^ M =
        ε ^ M * (z₁ ^ M * (z₂⁻¹) ^ M * q ^ M) := by
      rw [← mul_pow, show (-1 : K) * (-ε * z₁ * z₂⁻¹ * q) = ε * (z₁ * z₂⁻¹ * q) by ring,
        mul_pow, mul_pow, mul_pow]
    have hε_pow : ε ^ Nat.choose (2 * M + 1) 2 * ε ^ M = 1 := by
      have hc := two_mul_choose_two_add (2 * M + 1)
      have hexp : Nat.choose (2 * M + 1) 2 + M = 2 * (M * (M + 1)) := by nlinarith
      rw [← pow_add, hexp, pow_mul, hε, one_pow]
    rw [hnegε, mul_pow ε q,
      show ε ^ Nat.choose (2 * M + 1) 2 * q ^ Nat.choose (2 * M + 1) 2 *
          (ε ^ M * (z₁ ^ M * (z₂⁻¹) ^ M * q ^ M)) =
        (ε ^ Nat.choose (2 * M + 1) 2 * ε ^ M) *
          (z₁ ^ M * (z₂⁻¹) ^ M * q ^ M * q ^ Nat.choose (2 * M + 1) 2) by ring, hε_pow, one_mul]
  have hz_pow : z₂ ^ (2 * M) * (z₁ ^ M * (z₂⁻¹) ^ M) = z₁ ^ M * z₂ ^ M := by
    rw [show 2 * M = M + M by omega, pow_add z₂ M M,
      show z₂ ^ M * z₂ ^ M * (z₁ ^ M * (z₂⁻¹) ^ M) =
        z₁ ^ M * z₂ ^ M * (z₂ ^ M * (z₂⁻¹) ^ M) by ring,
      ← mul_pow z₂ (z₂⁻¹) M, mul_inv_cancel₀ hz2, one_pow, mul_one]
  have hden_odd :
      TauCeti.qPochhammer (ε * q) (ε * q) (2 * M + 1) =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer (ε * q) (q ^ 2) (M + 1) := by
    have hsq : (ε * q) ^ 2 = q ^ 2 := by rw [mul_pow, hε, one_mul]
    clear hsign1 hsign2 hz_pow
    induction M with
    | zero => simp [TauCeti.qPochhammer_one]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
        TauCeti.qPochhammer_succ (ε * q) (ε * q) ((2 * k + 1) + 1),
        TauCeti.qPochhammer_succ (ε * q) (ε * q) (2 * k + 1), ih,
        TauCeti.qPochhammer_succ (q ^ 2) (q ^ 2) k,
        TauCeti.qPochhammer_succ (ε * q) (q ^ 2) (k + 1),
        ← hsq, ← pow_mul, ← pow_mul]
      have h1 : ε * q * (ε * q) ^ (2 * k + 1) = (ε * q) ^ 2 * (ε * q) ^ (2 * k) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have h2 : ε * q * (ε * q) ^ (2 * k + 1 + 1) = ε * q * (ε * q) ^ (2 * (k + 1)) := rfl
      rw [h1, h2]; ring
  rw [hinv, hden_odd, mul_div_assoc']; congr 1
  simp only [← mul_assoc]
  rw [hsign1,
    show ε * (z₁ + z₂) * z₂ ^ (2 * M) * (ε * q) ^ Nat.choose (2 * M + 1) 2 * (-1 : K) ^ M *
        (-ε * z₁ * z₂⁻¹ * q) ^ M =
      ε * (z₁ + z₂) * z₂ ^ (2 * M) *
        ((ε * q) ^ Nat.choose (2 * M + 1) 2 * ((-1 : K) ^ M * (-ε * z₁ * z₂⁻¹ * q) ^ M)) by ring,
    hsign2,
    show ε * (z₁ + z₂) * z₂ ^ (2 * M) *
        (z₁ ^ M * (z₂⁻¹) ^ M * q ^ M * q ^ Nat.choose (2 * M + 1) 2) *
        ((q ^ 2) ^ Nat.choose (M + 1) 2)⁻¹ *
        TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂ * q) (q ^ 2) M *
        TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q) (q ^ 2) M =
      ε * ((z₁ + z₂) * (z₂ ^ (2 * M) * (z₁ ^ M * (z₂⁻¹) ^ M)) *
        (q ^ Nat.choose (2 * M + 1) 2 * (q ^ M * ((q ^ 2) ^ Nat.choose (M + 1) 2)⁻¹)) *
        TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q) (q ^ 2) M *
        TauCeti.qPochhammer (-ε * z₁⁻¹ * z₂ * q) (q ^ 2) M) by ring,
    hz_pow, pow_choose_two_odd_mul M hq0]
  ring

private lemma auxSeriesTCore_eq {K : Type*} [Field K] (M : ℕ) (z₁ : K) {z₂ q ε : K}
    (hε : ε ^ 2 = 1) (hq0 : q ≠ 0) (hz2 : z₂ ≠ 0) (hq1 : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (hden : 1 + ε * z₁ * z₂⁻¹ * q ^ M ≠ 0) :
    auxSeriesTCore M z₁ z₂ q ε =
      (ε * z₁ + ε ^ M * z₂) * z₂ ^ ((M : ℤ) - 1) * (ε * q) ^ Nat.choose M 2 *
        TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q ^ (2 - (M : ℤ))) (q ^ 2) M /
        ((1 + ε * z₁ * z₂⁻¹ * q ^ M) * TauCeti.qPochhammer (ε * q) (ε * q) M) := by
  have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
  cases M with
  | zero =>
    rw [auxSeriesTCore_zero]
    have h1 : (ε * z₁ + z₂) * z₂⁻¹ = 1 + ε * z₁ * z₂⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hz2, add_comm]
    simp only [pow_zero, mul_one] at hden
    simp [h1, hden]
  | succ N =>
    have hq2 : ∀ k : ℕ, 1 - q ^ (2 * k + 2) ≠ 0 := fun k ↦ hq1 (2 * k + 1)
    rw [auxSeriesTCore_succ N hε hq0 hz2 hq2]
    have hlast :
        TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q ^ (2 - ((N + 1 : ℕ) : ℤ))) (q ^ 2) (N + 1) =
          TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q ^ (1 - (N : ℤ))) (q ^ 2) N *
            (1 + ε * z₁ * z₂⁻¹ * q ^ (N + 1)) := by
      rw [show 2 - ((N + 1 : ℕ) : ℤ) = 1 - (N : ℤ) by push_cast; ring, TauCeti.qPochhammer_succ]
      congr 1
      have hq_cancel : q ^ (1 - (N : ℤ)) * (q ^ 2) ^ N = q ^ (N + 1) := by
        rw [← zpow_natCast (q ^ 2) N, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0,
          ← zpow_natCast q (N + 1)]
        congr 1; push_cast; ring
      rw [show 1 - -ε * z₁ * z₂⁻¹ * q ^ (1 - (N : ℤ)) * (q ^ 2) ^ N =
        1 + ε * z₁ * z₂⁻¹ * (q ^ (1 - (N : ℤ)) * (q ^ 2) ^ N) by ring, hq_cancel]
    have hz2_pow : z₂ ^ (((N + 1 : ℕ) : ℤ) - 1) = z₂ ^ N := by
      rw [show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by push_cast; ring, zpow_natCast]
    rw [hlast, hz2_pow,
      show (ε * z₁ + ε ^ (N + 1) * z₂) * z₂ ^ N * (ε * q) ^ Nat.choose (N + 1) 2 *
          (TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q ^ (1 - (N : ℤ))) (q ^ 2) N *
            (1 + ε * z₁ * z₂⁻¹ * q ^ (N + 1))) =
        ((ε * z₁ + ε ^ (N + 1) * z₂) * z₂ ^ N * (ε * q) ^ Nat.choose (N + 1) 2 *
          TauCeti.qPochhammer (-ε * z₁ * z₂⁻¹ * q ^ (1 - (N : ℤ))) (q ^ 2) N) *
          (1 + ε * z₁ * z₂⁻¹ * q ^ (N + 1)) by ring,
      mul_comm (1 + ε * z₁ * z₂⁻¹ * q ^ (N + 1)) (TauCeti.qPochhammer (ε * q) (ε * q) (N + 1)),
      mul_div_mul_right _ _ hden]

/-- Closed-form product evaluation of $T_M$ over an arbitrary field. -/
theorem auxSeriesT_eq {K : Type*} [Field K] (M : ℕ) (z₁ : K) {z₂ q : K}
    (hq0 : q ≠ 0) (hz2 : z₂ ≠ 0) (hq1 : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (hden : 1 + z₁ * z₂⁻¹ * q ^ M ≠ 0) :
    auxSeriesT M z₁ z₂ q =
      (z₁ + z₂) * z₂ ^ ((M : ℤ) - 1) * q ^ Nat.choose M 2 *
        TauCeti.qPochhammer (-z₁ * z₂⁻¹ * q ^ (2 - (M : ℤ))) (q ^ 2) M /
        ((1 + z₁ * z₂⁻¹ * q ^ M) * TauCeti.qPochhammer q q M) := by
  rw [auxSeriesT_eq_core,
    auxSeriesTCore_eq M z₁ (one_pow 2) hq0 hz2 hq1 (by simpa [one_mul] using hden)]
  simp only [one_mul, one_pow, neg_mul]

/-- Closed-form product evaluation of $\widetilde{T}_M$ over an arbitrary field. -/
theorem auxSeriesTTilde_eq {K : Type*} [Field K] (M : ℕ) (z₁ : K) {z₂ q : K}
    (hq0 : q ≠ 0) (hz2 : z₂ ≠ 0) (hq1 : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0)
    (hden : 1 - z₁ * z₂⁻¹ * q ^ M ≠ 0) :
    auxSeriesTTilde M z₁ z₂ q =
      -((z₁ - (-1 : K) ^ M * z₂) * z₂ ^ ((M : ℤ) - 1) * (-q) ^ Nat.choose M 2 *
        TauCeti.qPochhammer (z₁ * z₂⁻¹ * q ^ (2 - (M : ℤ))) (q ^ 2) M /
        ((1 - z₁ * z₂⁻¹ * q ^ M) * TauCeti.qPochhammer (-q) (-q) M)) := by
  have hden' : 1 + (-1 : K) * z₁ * z₂⁻¹ * q ^ M ≠ 0 := by convert hden using 1; ring
  rw [auxSeriesTTilde_eq_core,
    auxSeriesTCore_eq M z₁ (by norm_num : (-1 : K) ^ 2 = 1) hq0 hz2 hq1 hden']
  simp only [neg_mul, one_mul, neg_neg, sub_eq_add_neg]; ring

/-- Even-index specialization $T_{2M}$ over an arbitrary field. -/
theorem auxSeriesT_two_mul {K : Type*} [Field K] (M : ℕ) {z₁ z₂ q : K}
    (hq0 : q ≠ 0) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0) (hq1 : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) :
    auxSeriesT (2 * M) z₁ z₂ q =
      z₁ ^ M * z₂ ^ M * q ^ (M ^ 2) *
        TauCeti.qPochhammer (-z₁ * z₂⁻¹) (q ^ 2) M *
        TauCeti.qPochhammer (-z₁⁻¹ * z₂) (q ^ 2) M /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer q (q ^ 2) M) := by
  rw [auxSeriesT_eq_core,
    auxSeriesTCore_two_mul M (one_pow 2) hq0 hz1 hz2 (fun k ↦ hq1 (2 * k + 1))]
  simp only [neg_mul, one_mul]

/-- Odd-index specialization $T_{2M+1}$ over an arbitrary field. -/
theorem auxSeriesT_two_mul_add_one {K : Type*} [Field K] (M : ℕ) {z₁ z₂ q : K}
    (hq0 : q ≠ 0) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0) (hq1 : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) :
    auxSeriesT (2 * M + 1) z₁ z₂ q =
      (z₁ + z₂) * z₁ ^ M * z₂ ^ M * q ^ (M * (M + 1)) *
        TauCeti.qPochhammer (-z₁ * z₂⁻¹ * q) (q ^ 2) M *
        TauCeti.qPochhammer (-z₁⁻¹ * z₂ * q) (q ^ 2) M /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer q (q ^ 2) (M + 1)) := by
  rw [auxSeriesT_eq_core,
    auxSeriesTCore_two_mul_add_one M (one_pow 2) hq0 hz1 hz2 (fun k ↦ hq1 (2 * k + 1))]
  simp only [neg_mul, one_mul]

/-- Even-index specialization $\widetilde{T}_{2M}$ over an arbitrary field. -/
theorem auxSeriesTTilde_two_mul {K : Type*} [Field K] (M : ℕ) {z₁ z₂ q : K}
    (hq0 : q ≠ 0) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0) (hq1 : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) :
    auxSeriesTTilde (2 * M) z₁ z₂ q =
      z₁ ^ M * z₂ ^ M * q ^ (M ^ 2) *
        TauCeti.qPochhammer (z₁ * z₂⁻¹) (q ^ 2) M *
        TauCeti.qPochhammer (z₁⁻¹ * z₂) (q ^ 2) M /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer (-q) (q ^ 2) M) := by
  rw [auxSeriesTTilde_eq_core,
    auxSeriesTCore_two_mul M (by norm_num : (-1 : K) ^ 2 = 1) hq0 hz1 hz2
      (fun k ↦ hq1 (2 * k + 1))]
  simp only [neg_mul, one_mul, neg_neg]

/-- Odd-index specialization $\widetilde{T}_{2M+1}$ over an arbitrary field. -/
theorem auxSeriesTTilde_two_mul_add_one {K : Type*} [Field K] (M : ℕ) {z₁ z₂ q : K}
    (hq0 : q ≠ 0) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0) (hq1 : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) :
    auxSeriesTTilde (2 * M + 1) z₁ z₂ q =
      -((z₁ + z₂) * z₁ ^ M * z₂ ^ M * q ^ (M * (M + 1)) *
        TauCeti.qPochhammer (z₁ * z₂⁻¹ * q) (q ^ 2) M *
        TauCeti.qPochhammer (z₁⁻¹ * z₂ * q) (q ^ 2) M /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer (-q) (q ^ 2) (M + 1))) := by
  rw [auxSeriesTTilde_eq_core,
    auxSeriesTCore_two_mul_add_one M (by norm_num : (-1 : K) ^ 2 = 1) hq0 hz1 hz2
      (fun k ↦ hq1 (2 * k + 1))]
  simp only [neg_mul, one_mul, neg_neg]

/-- Complex unit-disk specialization of `auxSeriesT_eq` for $0 < \lVert q \rVert < 1$. -/
theorem auxSeriesT_eq_complex (M : ℕ) (z₁ : ℂ) {z₂ q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz2 : z₂ ≠ 0) (hden : 1 + z₁ * z₂⁻¹ * q ^ M ≠ 0) :
    auxSeriesT M z₁ z₂ q = (z₁ + z₂) * z₂ ^ ((M : ℤ) - 1) * q ^ Nat.choose M 2 *
      TauCeti.qPochhammer (-z₁ * z₂⁻¹ * q ^ (2 - (M : ℤ))) (q ^ 2) M /
      ((1 + z₁ * z₂⁻¹ * q ^ M) * TauCeti.qPochhammer q q M) :=
  auxSeriesT_eq M z₁ hq0 hz2 (one_sub_pow_succ_ne_zero_of_norm_lt_one hq) hden

/-- Complex unit-disk specialization of `auxSeriesTTilde_eq` for $0 < \lVert q \rVert < 1$. -/
theorem auxSeriesTTilde_eq_complex (M : ℕ) (z₁ : ℂ) {z₂ q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz2 : z₂ ≠ 0) (hden : 1 - z₁ * z₂⁻¹ * q ^ M ≠ 0) :
    auxSeriesTTilde M z₁ z₂ q =
      -((z₁ - (-1 : ℂ) ^ M * z₂) * z₂ ^ ((M : ℤ) - 1) * (-q) ^ Nat.choose M 2 *
        TauCeti.qPochhammer (z₁ * z₂⁻¹ * q ^ (2 - (M : ℤ))) (q ^ 2) M /
        ((1 - z₁ * z₂⁻¹ * q ^ M) * TauCeti.qPochhammer (-q) (-q) M)) :=
  auxSeriesTTilde_eq M z₁ hq0 hz2 (one_sub_pow_succ_ne_zero_of_norm_lt_one hq) hden

/-- Complex unit-disk specialization of `auxSeriesT_two_mul` for $0 < \lVert q \rVert < 1$. -/
theorem auxSeriesT_two_mul_complex (M : ℕ) {z₁ z₂ q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0) :
    auxSeriesT (2 * M) z₁ z₂ q = z₁ ^ M * z₂ ^ M * q ^ (M ^ 2) *
      TauCeti.qPochhammer (-z₁ * z₂⁻¹) (q ^ 2) M * TauCeti.qPochhammer (-z₁⁻¹ * z₂) (q ^ 2) M /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer q (q ^ 2) M) :=
  auxSeriesT_two_mul M hq0 hz1 hz2 (one_sub_pow_succ_ne_zero_of_norm_lt_one hq)

/-- Complex unit-disk specialization of `auxSeriesT_two_mul_add_one` for
$0 < \lVert q \rVert < 1$. -/
theorem auxSeriesT_two_mul_add_one_complex (M : ℕ) {z₁ z₂ q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0) :
    auxSeriesT (2 * M + 1) z₁ z₂ q = (z₁ + z₂) * z₁ ^ M * z₂ ^ M * q ^ (M * (M + 1)) *
      TauCeti.qPochhammer (-z₁ * z₂⁻¹ * q) (q ^ 2) M *
      TauCeti.qPochhammer (-z₁⁻¹ * z₂ * q) (q ^ 2) M /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer q (q ^ 2) (M + 1)) :=
  auxSeriesT_two_mul_add_one M hq0 hz1 hz2 (one_sub_pow_succ_ne_zero_of_norm_lt_one hq)

/-- Complex unit-disk specialization of `auxSeriesTTilde_two_mul` for $0 < \lVert q \rVert < 1$. -/
theorem auxSeriesTTilde_two_mul_complex (M : ℕ) {z₁ z₂ q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0) :
    auxSeriesTTilde (2 * M) z₁ z₂ q = z₁ ^ M * z₂ ^ M * q ^ (M ^ 2) *
      TauCeti.qPochhammer (z₁ * z₂⁻¹) (q ^ 2) M * TauCeti.qPochhammer (z₁⁻¹ * z₂) (q ^ 2) M /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer (-q) (q ^ 2) M) :=
  auxSeriesTTilde_two_mul M hq0 hz1 hz2 (one_sub_pow_succ_ne_zero_of_norm_lt_one hq)

/-- Complex unit-disk specialization of `auxSeriesTTilde_two_mul_add_one` for
$0 < \lVert q \rVert < 1$. -/
theorem auxSeriesTTilde_two_mul_add_one_complex (M : ℕ) {z₁ z₂ q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz1 : z₁ ≠ 0) (hz2 : z₂ ≠ 0) :
    auxSeriesTTilde (2 * M + 1) z₁ z₂ q = -((z₁ + z₂) * z₁ ^ M * z₂ ^ M * q ^ (M * (M + 1)) *
      TauCeti.qPochhammer (z₁ * z₂⁻¹ * q) (q ^ 2) M *
      TauCeti.qPochhammer (z₁⁻¹ * z₂ * q) (q ^ 2) M /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M * TauCeti.qPochhammer (-q) (q ^ 2) (M + 1))) :=
  auxSeriesTTilde_two_mul_add_one M hq0 hz1 hz2 (one_sub_pow_succ_ne_zero_of_norm_lt_one hq)

end SeriesTMain

end Papers.arxiv_2403_03464
