module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Pernice, Oscar Sprumont, Mary
   Wootters, "List-Decoding Capacity Implies Capacity on the q-ary Symmetric Channel",
   arXiv:2410.20020 (v1), https://arxiv.org/abs/2410.20020. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2410_20020.Capacity
public import Papers.arxiv_2410_20020.SharpTransition
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Main Results: List-Decoding Capacity Implies Capacity on the $q$-ary Symmetric Channel

This module formalizes Section 5 and the main theorems from Section 1.1 of Francisco Pernice,
Oscar Sprumont, and Mary Wootters, *List-Decoding Capacity Implies Capacity on the q-ary Symmetric
Channel* (`arXiv:2410.20020v1`). Combining the randomized ball-list decoder baseline with the
maximum-likelihood optimality inequality (Fact 6) and the sharp threshold transition (Theorem 14),
we establish:
* the intermediate maximum-likelihood decoding success lower bound
  $g(p - n^{-1/4}) \ge 1 / (2 L)$ for any linear $(p, L)$-list-decodable code;
* the general quantitative maximum-likelihood decoding lower bound at noise rate
  $p - n^{-1/4} - \delta$ whenever $d_{\min}(C) \ge 4 q$;
* the logarithmic noise-backoff theorem showing that a linear $(p, L)$-list-decodable code with
  $d_{\min}(C) \ge \frac{q^3}{(1 - p)^2} \ln^4(n L)$ achieves decoding success probability at
  least $1 - 2 / n$ at noise rate $p' = p - 7 / \ln n$;
* the main capacity bridge theorem: any sequence of linear codes $\{C_n \subseteq \mathbb{F}_q^n\}$
  achieving list-decoding capacity at noise fraction $p$ with
  $d_{\min}(C_n) = \omega(q^3 / (1 - p)^2)$ achieves capacity on the $q$-ary symmetric channel;
* concrete non-degenerate intended-domain witnesses over $\mathbb{F}_2^8$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20020.decodingSuccessProb_sub_pow_quarter_ge`: intermediate lower bound
  $\Pr_{z \sim p - n^{-1/4}}[D^*(c + z) = c] \ge \frac{1}{2 L}$ for any linear
  $(p, L)$-list-decodable code $C \subseteq \mathbb{F}_q^n$.
* `Papers.arxiv_2410_20020.listDecodable_mlDecoder_success_ge`: quantitative decoding success
  bound $\Pr_{z \sim p - n^{-1/4} - \delta}[D^*(c + z) = c] \ge
  1 - 2 L \exp\!\left(-\frac{1 - p}{4} \frac{\sqrt{d_{\min}(C)}}{q^{3/2}} \delta\right)$
  for linear $(p, L)$-list-decodable codes with $d_{\min}(C) \ge 4 q$.
* `Papers.arxiv_2410_20020.listDecodable_mlDecoder_success_sub_seven_div_log`,
  `Papers.arxiv_2410_20020.admitsReliableCommQSC_of_isListDecodable_ln_pow_four`: reliable
  communication on $\mathrm{qSC}_{p - 7 / \ln n}$ under
  $d_{\min}(C) \ge \frac{q^3}{(1 - p)^2} \ln^4(n L)$ (for all $p \in (0, 1)$ in Theorem 2, and
  for fixed `mlDecoder` when $p - n^{-1/4} \le (q - 1) / q$).
* `Papers.arxiv_2410_20020.not_achievesListDecodingCapacity_of_gt_threshold`,
  `Papers.arxiv_2410_20020.zyablovPinskerCodeFamily_achievesListDecodingCapacity`,
  `Papers.arxiv_2410_20020.repetitionCode_achievesListDecodingCapacity`: impossibility of
  achieving list-decoding capacity for $p \in ((q - 1) / q, 1)$ via the Hamming-ball volume
  converse, and unconditional realization of `AchievesListDecodingCapacity` via Zyablov–Pinsker
  linear codes and repetition codes.
* `Papers.arxiv_2410_20020.achievesQSCCapacity_of_achievesListDecodingCapacity`: list-decoding
  capacity achievement implies $q$-ary symmetric channel capacity achievement for all
  $p \in (0, 1)$ whenever $d_{\min}(C_n) = \omega(q^3 / (1 - p)^2)$.
* `Papers.arxiv_2410_20020.exists_linearCode_achievesListDecodingCapacity_and_minDist`:
  intended-domain existence of linear code sequences simultaneously achieving list-decoding
  capacity, $d_{\min}(C_n) / (q^3 / (1 - p)^2) \to \infty$, and $\mathrm{qSC}_p$ capacity for all
  $p \in (0, (q - 1) / q]$ (via the Zyablov–Pinsker theorem and repetition codes).
* `Papers.arxiv_2410_20020.exists_counterexample_literal_thm15_of_gt_threshold`: counterexample
  showing that literal Theorem 15 fails when $p - n^{-1/4} - \delta > (q - 1) / q$.
* `Papers.arxiv_2410_20020.exists_intended_domain_witness_fin_eight_zmod_two`: concrete
  non-vacuity witness on the binary repetition code $C \subseteq \mathbb{F}_2^8$.

## Source correspondence

* Section 1.1, Theorem 1 (`\label{capacitybridge}`, `intro3.tex:29-32`, `main.tex:646-656`)
  $\leftrightarrow$ `achievesQSCCapacity_of_achievesListDecodingCapacity`,
  `not_achievesListDecodingCapacity_of_gt_threshold`,
  `zyablovPinskerCodeFamily_achievesListDecodingCapacity`,
  `repetitionCode_achievesListDecodingCapacity`,
  `exists_linearCode_achievesListDecodingCapacity_and_minDist`.
* Section 1.1, Theorem 2 (`\label{mainresult}`, `intro3.tex:37-39`, `main.tex:614`)
  $\leftrightarrow$ `listDecodable_mlDecoder_success_sub_seven_div_log`,
  `admitsReliableCommQSC_of_isListDecodable_ln_pow_four`.
* Section 5, Theorem 15 (`\label{mainresultformal}`, `main.tex:616-639`) $\leftrightarrow$
  `listDecodable_mlDecoder_success_ge`,
  `exists_counterexample_literal_thm15_of_gt_threshold`.
* Section 5, Equation (19) (`\label{bdg}`, `main.tex:624-634`) $\leftrightarrow$
  `decodingSuccessProb_sub_pow_quarter_ge`.

## Formalization notes

See `Papers/arxiv_2410_20020/README.md` (`## Formalization Notes`) on the crossover regime
$p - n^{-1/4} \le (q - 1) / q$ inherited from Fact 6 in Theorem 15
(`listDecodable_mlDecoder_success_ge`) and the fixed-`mlDecoder` specialization
`listDecodable_mlDecoder_success_sub_seven_div_log`. Theorem 2
(`admitsReliableCommQSC_of_isListDecodable_ln_pow_four`) holds over the full stated interval
$p \in (0, 1)$, using `mlDecoder` for $p \le (q - 1) / q$ and the maximum-Hamming-distance
decoder for $p > (q - 1) / q$.
-/

@[expose] public section

namespace Papers.arxiv_2410_20020

open Finset Filter Real
open scoped BigOperators Topology

variable {F : Type*}

/-! ### Section 5: Equation (19) and Theorem 15 -/

private theorem exp_neg_one_le_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

private theorem one_sub_exp_neg_two_sqrt_ge_half {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-2 * √(n : ℝ)) := by
  have h_sqrt : (1 : ℝ) ≤ √(n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have h_exp_le : Real.exp (-2 * √(n : ℝ)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith [exp_neg_one_le_half]

/-- For any linear $(p, L)$-list-decodable code $C \subseteq \mathbb{F}_q^n$ of blocklength
$n \ge 1$ with $n^{-1/4} \le p$ and $p - n^{-1/4} \le (q - 1) / q$, the maximum-likelihood
decoding success probability at noise rate $p - n^{-1/4}$ is at least $1 / (2 L)$. -/
theorem decodingSuccessProb_sub_pow_quarter_ge {n L : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (hn : 1 ≤ n)
    {p : ℝ} (hp0 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ p)
    (hpq : p - (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))
    (hL : IsListDecodable p L (C : Set (Fin n → F))) :
    1 / (2 * (L : ℝ)) ≤ decodingSuccessProb C (p - (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  classical
  let p₁ : ℝ := p - (n : ℝ) ^ (-(1 / 4 : ℝ))
  have h_quarter_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp_nonneg : 0 ≤ p := h_quarter_nonneg.trans hp0
  have hp₁0 : 0 ≤ p₁ := sub_nonneg.mpr hp0
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hp₁1 : p₁ ≤ 1 := hpq.trans ((div_le_one hq_pos).mpr (by linarith))
  have hp₁_icc : p₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₁0, hp₁1⟩
  have hL_pos : 1 ≤ L := hL.pos_of_nonempty ⟨0, C.zero_mem⟩ hp_nonneg
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  let CF : Finset (Fin n → F) := Finset.univ.filter (· ∈ (C : Set (Fin n → F)))
  let B : (Fin n → F) → Finset (Fin n → F) := fun m ↦
    @Finset.filter (Fin n → F)
      (fun c' : Fin n → F ↦ c' ∈ (C : Set (Fin n → F)) ∧ (hammingDist m c' : ℝ) ≤ p * n)
      (Classical.decPred _) Finset.univ
  let W : (Fin n → F) → (Fin n → F) → ℝ := fun m c' ↦
    if (B m).Nonempty then
      if c' ∈ B m then 1 / ((B m).card : ℝ) else 0
    else
      if c' = 0 then 1 else 0
  have hW_all_nonneg : ∀ m c', 0 ≤ W m c' := by
    intro m c'
    dsimp [W]
    split_ifs <;> positivity
  have hW_nonneg : ∀ m, ∀ c' ∈ C, 0 ≤ W m c' := fun m c' _ ↦ hW_all_nonneg m c'
  have hB_sub : ∀ m, B m ⊆ CF := by
    intro m c' hc'
    have hc'B : c' ∈ (C : Set (Fin n → F)) ∧ (hammingDist m c' : ℝ) ≤ p * n := by
      simpa [B, @Finset.mem_filter _ _ (Classical.decPred _)] using hc'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'B.1⟩
  have hW_sum : ∀ m, ∑ c' ∈ CF, W m c' ≤ 1 := by
    intro m
    dsimp [W]
    split_ifs with hne
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hB_sub m), Finset.sum_const,
        nsmul_eq_mul]
      have hcard_ne : ((B m).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      rw [mul_one_div_cancel hcard_ne]
    · rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
  have h_opt :=
    min_randomized_success_le_symmetricMLDecoder C (isSymmetricMLDecoder_mlDecoder C)
      W hW_nonneg hW_sum hp₁0 hpq
  have h_codeword_bound : ∀ c ∈ C,
      1 / (2 * (L : ℝ)) ≤ ∑ z : Fin n → F, qaryNoisyWeight p₁ z * W (c + z) c := by
    intro c hc
    let S : Set (Fin n → F) := {z : Fin n → F | (hammingNorm z : ℝ) ≤ p * n}
    have h_pt : ∀ z : Fin n → F,
        (if z ∈ S then qaryNoisyWeight p₁ z else 0) * (1 / (L : ℝ)) ≤
          qaryNoisyWeight p₁ z * W (c + z) c := by
      intro z
      by_cases hz : z ∈ S
      · simp only [hz, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (qaryNoisyWeight_nonneg hp₁_icc z)
        have h_dist : hammingDist (c + z) c = hammingNorm z := by
          rw [← card_wordSupport_sub_eq_hammingDist, add_sub_cancel_left,
            card_wordSupport_eq_hammingNorm]
        have hc_in_B : c ∈ B (c + z) := by
          dsimp [B]
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          refine ⟨Finset.mem_univ c, hc, ?_⟩
          rw [h_dist]
          exact hz
        have hB_ne : (B (c + z)).Nonempty := ⟨c, hc_in_B⟩
        have hB_le_L : ((B (c + z)).card : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (isListDecodable_iff.mp hL) (c + z)
        have hB_pos : (0 : ℝ) < ((B (c + z)).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)
        dsimp [W]
        simp only [hB_ne, hc_in_B, ↓reduceIte]
        exact one_div_le_one_div_of_le hB_pos hB_le_L
      · simp only [hz, ↓reduceIte, zero_mul]
        exact mul_nonneg (qaryNoisyWeight_nonneg hp₁_icc z) (hW_all_nonneg (c + z) c)
    have h_sum_ge :
        qaryProb p₁ S * (1 / (L : ℝ)) ≤
          ∑ z : Fin n → F, qaryNoisyWeight p₁ z * W (c + z) c := by
      rw [qaryProb_def, Finset.sum_mul]
      exact Finset.sum_le_sum fun z _ ↦ h_pt z
    have h_hoeff := qaryProb_hammingNorm_le_sub_pow_quarter (F := F) (n := n) hp₁_icc
    have h_half := one_sub_exp_neg_two_sqrt_ge_half hn
    have h_prob_half : (1 / 2 : ℝ) ≤ qaryProb p₁ S := h_half.trans h_hoeff
    calc
      1 / (2 * (L : ℝ)) = (1 / 2 : ℝ) * (1 / (L : ℝ)) := by ring
      _ ≤ qaryProb p₁ S * (1 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right h_prob_half (by positivity)
      _ ≤ ∑ z : Fin n → F, qaryNoisyWeight p₁ z * W (c + z) c := h_sum_ge
  have h_inf_ge :
      1 / (2 * (L : ℝ)) ≤
        CF.inf' ⟨0, by simp [CF]⟩
          (fun c ↦ ∑ z : Fin n → F, qaryNoisyWeight p₁ z * W (c + z) c) := by
    refine Finset.le_inf' ⟨0, by simp [CF]⟩ _ fun c hc ↦ ?_
    exact h_codeword_bound c (Finset.mem_filter.mp hc).2
  exact h_inf_ge.trans h_opt

private theorem one_le_length_of_four_mul_card_le_hammingMinDist {n : ℕ} [Fintype F]
    [DecidableEq F] [Nontrivial F] {C : Set (Fin n → F)}
    (hd : 4 * Fintype.card F ≤ C.hammingMinDist) :
    1 ≤ n := by
  have h_card : C.hammingMinDist ≤ n := by
    simpa using Set.hammingMinDist_le_card (C := C)
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- Quantitative maximum-likelihood decoding success probability lower bound for a linear
$(p, L)$-list-decodable code $C \subseteq \mathbb{F}_q^n$ with minimum distance
$d_{\min}(C) \ge 4 q$: for any $\delta > 0$ with $0 \le p - n^{-1/4} - \delta$ and
$p - n^{-1/4} \le (q - 1) / q$, and for every codeword $c \in C$,
$\Pr_{z \sim p - n^{-1/4} - \delta}[D^*(c + z) = c] \ge
  1 - 2 L \exp\!\left(-\frac{1 - p}{4} \frac{\sqrt{d_{\min}(C)}}{q^{3/2}} \delta\right)$. -/
theorem listDecodable_mlDecoder_success_ge {n L : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F))
    (hd : 4 * Fintype.card F ≤ (C : Set (Fin n → F)).hammingMinDist)
    {p δ : ℝ} (hδ : 0 < δ)
    (hp0 : 0 ≤ p - (n : ℝ) ^ (-(1 / 4 : ℝ)) - δ)
    (hpq : p - (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))
    (hL : IsListDecodable p L (C : Set (Fin n → F)))
    {c : Fin n → F} (hc : c ∈ C) :
    1 - 2 * (L : ℝ) *
      Real.exp (-(1 - p) / 4 *
        (√((C : Set (Fin n → F)).hammingMinDist : ℝ) /
          (Fintype.card F : ℝ) ^ (3 / 2 : ℝ)) * δ) ≤
      qaryProb (p - (n : ℝ) ^ (-(1 / 4 : ℝ)) - δ) {z | mlDecoder C (c + z) = c} := by
  have hn : 1 ≤ n := one_le_length_of_four_mul_card_le_hammingMinDist hd
  let p₁ : ℝ := p - (n : ℝ) ^ (-(1 / 4 : ℝ))
  let p₀ : ℝ := p₁ - δ
  have hp₀₁ : p₀ ≤ p₁ := by dsimp [p₀]; linarith
  have hp_quarter : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ p := by linarith
  have h_quarter_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hp_nonneg : 0 ≤ p := h_quarter_nonneg.trans hp_quarter
  have hL_pos : 1 ≤ L := hL.pos_of_nonempty ⟨0, C.zero_mem⟩ hp_nonneg
  have h2L_pos : (0 : ℝ) < 2 * (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    linarith
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hp₁1 : p₁ ≤ 1 := hpq.trans ((div_le_one hq_pos).mpr (by linarith))
  have h_g1_ge : 1 / (2 * (L : ℝ)) ≤ decodingSuccessProb C p₁ :=
    decodingSuccessProb_sub_pow_quarter_ge C hn hp_quarter hpq hL
  have h_sharp := decodingSuccessProb_sharp_transition C hd hp0 hp₀₁ hp₁1
  have h1_sub_g0_nonneg : 0 ≤ 1 - decodingSuccessProb C p₀ :=
    sub_nonneg.mpr (decodingSuccessProb_le_one C ⟨hp0, hp₀₁.trans hp₁1⟩)
  let α : ℝ :=
    √((C : Set (Fin n → F)).hammingMinDist : ℝ) / (Fintype.card F : ℝ) ^ (3 / 2 : ℝ)
  have hα_nonneg : 0 ≤ α := by
    dsimp [α]
    positivity
  have h_p₁_le_p : p₁ ≤ p := by dsimp [p₁]; linarith
  have h_exp_mono :
      Real.exp (-(1 - p₁) / 4 * α * (p₁ - p₀)) ≤
        Real.exp (-(1 - p) / 4 * α * δ) := by
    refine Real.exp_le_exp.mpr ?_
    have h_diff : p₁ - p₀ = δ := by dsimp [p₀]; ring
    rw [h_diff]
    have h_αδ_nonneg : 0 ≤ α * δ := mul_nonneg hα_nonneg hδ.le
    have h_coef : -(1 - p₁) / 4 ≤ -(1 - p) / 4 := by linarith
    calc
      -(1 - p₁) / 4 * α * δ = (-(1 - p₁) / 4) * (α * δ) := by ring
      _ ≤ (-(1 - p) / 4) * (α * δ) := mul_le_mul_of_nonneg_right h_coef h_αδ_nonneg
      _ = -(1 - p) / 4 * α * δ := by ring
  have h_prod_le :
      (1 / (2 * (L : ℝ))) * (1 - decodingSuccessProb C p₀) ≤
        Real.exp (-(1 - p) / 4 * α * δ) :=
    (mul_le_mul_of_nonneg_right h_g1_ge h1_sub_g0_nonneg).trans (h_sharp.trans h_exp_mono)
  have h_one_sub_le :
      1 - decodingSuccessProb C p₀ ≤
        2 * (L : ℝ) * Real.exp (-(1 - p) / 4 * α * δ) := by
    have h_mul := mul_le_mul_of_nonneg_left h_prod_le h2L_pos.le
    have h_cancel :
        2 * (L : ℝ) * ((1 / (2 * (L : ℝ))) * (1 - decodingSuccessProb C p₀)) =
          1 - decodingSuccessProb C p₀ := by
      rw [← mul_assoc, mul_one_div_cancel h2L_pos.ne', one_mul]
    rwa [h_cancel] at h_mul
  rw [qaryProb_mlDecoder_add_comm_eq C p₀ hc]
  linarith

/-! ### Section 5 & Section 1.1: Theorem 2 (Logarithmic Backoff and Reliable Communication) -/

private theorem three_div_two_le_log_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (3 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  rw [Real.le_log_iff_exp_le hn_pos]
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by
    linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
  have h2 : ((7 / 8 : ℝ) ^ 12 : ℝ) ≤ (Real.exp (-1 / 8)) ^ 12 :=
    pow_le_pow_left₀ (by norm_num) h1 12
  have h3 : (Real.exp (-1 / 8)) ^ 12 = Real.exp (-3 / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [h3] at h2
  have h_fifth : (1 / 5 : ℝ) ≤ Real.exp (-3 / 2) :=
    (by norm_num : (1 / 5 : ℝ) ≤ (7 / 8 : ℝ) ^ 12).trans h2
  have h_mul :=
    mul_le_mul_of_nonneg_right h_fifth (by positivity : (0 : ℝ) ≤ 5 * Real.exp (3 / 2))
  have h_cancel : Real.exp (-3 / 2) * (5 * Real.exp (3 / 2)) = 5 := by
    calc
      Real.exp (-3 / 2) * (5 * Real.exp (3 / 2)) =
          5 * (Real.exp (-3 / 2) * Real.exp (3 / 2)) := by ring
      _ = 5 * Real.exp 0 := by rw [← Real.exp_add]; ring_nf
      _ = 5 := by simp
  have h4 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private theorem rpow_neg_quarter_le_three_div_log {n : ℕ} (hn : 5 ≤ n) :
    (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 3 / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    linarith [three_div_two_le_log_of_five_le hn]
  let x : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hn_pos _
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h_log_x_div2 : Real.log (x / 2) ≤ x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (half_pos hx_pos)
  have h_log_div : Real.log (x / 2) = Real.log x - Real.log 2 :=
    Real.log_div hx_pos.ne' two_ne_zero
  have h_log_x_le : Real.log x ≤ (3 / 4 : ℝ) * x := by
    linarith
  have h_log_rpow : Real.log x = (1 / 4 : ℝ) * Real.log (n : ℝ) :=
    Real.log_rpow hn_pos (1 / 4 : ℝ)
  have h_log_n_le : Real.log (n : ℝ) ≤ 3 * x := by
    linarith
  rw [Real.rpow_neg hn_pos.le, ← one_div]
  change 1 / x ≤ 3 / Real.log (n : ℝ)
  rw [div_le_div_iff₀ hx_pos hlog_pos]
  linarith

/-- Specialization of Theorem 2 / Theorem 15 to the maximum-likelihood decoder $D^*$: if
$C \subseteq \mathbb{F}_q^n$ is a linear $(p, L)$-list-decodable code with $n \ge 5$,
$7 / \ln n \le p < 1$, $p - n^{-1/4} \le (q - 1) / q$, and minimum distance
$d_{\min}(C) \ge \frac{q^3}{(1 - p)^2} \ln^4(n L)$, then at noise rate $p' = p - 7 / \ln n$
the decoder $D^*$ succeeds with probability at least $1 - 2 / n$ on every codeword $c \in C$. -/
theorem listDecodable_mlDecoder_success_sub_seven_div_log {n L : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (hn : 5 ≤ n)
    {p : ℝ} (hp0 : 7 / Real.log (n : ℝ) ≤ p) (hp1 : p < 1)
    (hpq : p - (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))
    (hL : IsListDecodable p L (C : Set (Fin n → F)))
    (hd : (Fintype.card F : ℝ) ^ 3 / (1 - p) ^ 2 *
        (Real.log ((n : ℝ) * (L : ℝ))) ^ 4 ≤
      ((C : Set (Fin n → F)).hammingMinDist : ℝ))
    {c : Fin n → F} (hc : c ∈ C) :
    1 - 2 / (n : ℝ) ≤
      qaryProb (p - 7 / Real.log (n : ℝ)) {z | mlDecoder C (c + z) = c} := by
  have hlog_ge : (3 / 2 : ℝ) ≤ Real.log (n : ℝ) := three_div_two_le_log_of_five_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hp_nonneg : 0 ≤ p := (div_nonneg (by norm_num) hlog_pos.le).trans hp0
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_le_one : 1 - p ≤ 1 := by linarith
  have h1p_sq_le_one : (1 - p) ^ 2 ≤ 1 := by
    nlinarith
  have hL_pos : 1 ≤ L := hL.pos_of_nonempty ⟨0, C.zero_mem⟩ hp_nonneg
  have hL_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn_le_nL : (n : ℝ) ≤ (n : ℝ) * (L : ℝ) := le_mul_of_one_le_right hn_pos.le hL_real
  have hlog_nL_ge : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) * (L : ℝ)) :=
    Real.log_le_log hn_pos hn_le_nL
  have hlog_nL_ge_32 : (3 / 2 : ℝ) ≤ Real.log ((n : ℝ) * (L : ℝ)) :=
    hlog_ge.trans hlog_nL_ge
  have hlog_nL_pos : 0 < Real.log ((n : ℝ) * (L : ℝ)) := by linarith
  let q : ℝ := (Fintype.card F : ℝ)
  let d : ℝ := ((C : Set (Fin n → F)).hammingMinDist : ℝ)
  have hq_ge_two : (2 : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq_pos : 0 < q := by linarith
  have h_log4_ge_one : (1 : ℝ) ≤ (Real.log ((n : ℝ) * (L : ℝ))) ^ 4 := by
    have h32 : ((3 / 2 : ℝ) ^ 4 : ℝ) ≤ (Real.log ((n : ℝ) * (L : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hlog_nL_ge_32 4
    linarith [show ((3 / 2 : ℝ) ^ 4 : ℝ) = 81 / 16 by norm_num]
  have h_q3_div_ge : 4 * q ≤ q ^ 3 / (1 - p) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1p_pos)]
    have h1 : 4 * q * (1 - p) ^ 2 ≤ 4 * q * 1 :=
      mul_le_mul_of_nonneg_left h1p_sq_le_one (by positivity)
    have h2 : 4 * q * 1 ≤ q ^ 3 := by
      calc
        4 * q * 1 = q * (2 : ℝ) ^ 2 := by ring
        _ ≤ q * q ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq_ge_two 2) hq_pos.le
        _ = q ^ 3 := by ring
    exact h1.trans h2
  have hd_ge_4q_real : 4 * q ≤ d := by
    refine (h_q3_div_ge.trans ?_).trans hd
    exact le_mul_of_one_le_right (by positivity) h_log4_ge_one
  have hd4q : 4 * Fintype.card F ≤ (C : Set (Fin n → F)).hammingMinDist := by
    dsimp [q, d] at hd_ge_4q_real
    exact_mod_cast hd_ge_4q_real
  have hd_pos : 0 < d := by linarith
  have h_sqrt_d_pos : 0 < √d := Real.sqrt_pos.mpr hd_pos
  have h_q_rpow_sq : (q ^ (3 / 2 : ℝ)) ^ 2 = q ^ 3 := by
    rw [← Real.rpow_natCast (q ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hq_pos.le]
    norm_num
  have h_sq_le_d :
      (q ^ (3 / 2 : ℝ) / (1 - p) * (Real.log ((n : ℝ) * (L : ℝ))) ^ 2) ^ 2 ≤ d := by
    refine le_trans (le_of_eq ?_) hd
    rw [mul_pow, div_pow, h_q_rpow_sq, ← pow_mul]
  have h_sqrt_d_ge :
      q ^ (3 / 2 : ℝ) / (1 - p) * (Real.log ((n : ℝ) * (L : ℝ))) ^ 2 ≤ √d := by
    have h_nonneg :
        0 ≤ q ^ (3 / 2 : ℝ) / (1 - p) * (Real.log ((n : ℝ) * (L : ℝ))) ^ 2 := by
      positivity
    simpa [Real.sqrt_sq h_nonneg] using Real.sqrt_le_sqrt h_sq_le_d
  let δ : ℝ :=
    4 * q ^ (3 / 2 : ℝ) / ((1 - p) * √d) * Real.log ((n : ℝ) * (L : ℝ))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ_le_four_div_log_nL : δ ≤ 4 / Real.log ((n : ℝ) * (L : ℝ)) := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos h1p_pos h_sqrt_d_pos) hlog_nL_pos]
    have h_mul :=
      mul_le_mul_of_nonneg_left h_sqrt_d_ge (by positivity : (0 : ℝ) ≤ 4 * (1 - p))
    have h_lhs :
        4 * (1 - p) * (q ^ (3 / 2 : ℝ) / (1 - p) * (Real.log ((n : ℝ) * (L : ℝ))) ^ 2) =
          4 * q ^ (3 / 2 : ℝ) * Real.log ((n : ℝ) * (L : ℝ)) *
            Real.log ((n : ℝ) * (L : ℝ)) := by
      field_simp [h1p_pos.ne']
    linarith
  have hδ_le_four_div_log_n : δ ≤ 4 / Real.log (n : ℝ) :=
    hδ_le_four_div_log_nL.trans
      (div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_nL_ge)
  have h_quarter_le : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 3 / Real.log (n : ℝ) :=
    rpow_neg_quarter_le_three_div_log hn
  let p' : ℝ := p - 7 / Real.log (n : ℝ)
  let p₀ : ℝ := p - (n : ℝ) ^ (-(1 / 4 : ℝ)) - δ
  have hp'_nonneg : 0 ≤ p' := sub_nonneg.mpr hp0
  have hp'_le_p₀ : p' ≤ p₀ := by
    dsimp [p', p₀]
    have : 3 / Real.log (n : ℝ) + 4 / Real.log (n : ℝ) = 7 / Real.log (n : ℝ) := by ring
    linarith
  have hp₀_nonneg : 0 ≤ p₀ := hp'_nonneg.trans hp'_le_p₀
  have h_thm15 := listDecodable_mlDecoder_success_ge C hd4q hδ_pos hp₀_nonneg hpq hL hc
  have h_exp_eq :
      -(1 - p) / 4 * (√d / q ^ (3 / 2 : ℝ)) * δ = -Real.log ((n : ℝ) * (L : ℝ)) := by
    dsimp [δ]
    have hq_rpow_ne : q ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    field_simp [h1p_pos.ne', h_sqrt_d_pos.ne', hq_rpow_ne]
  have h_term_eq :
      1 - 2 * (L : ℝ) *
        Real.exp (-(1 - p) / 4 * (√d / q ^ (3 / 2 : ℝ)) * δ) = 1 - 2 / (n : ℝ) := by
    rw [h_exp_eq, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) * (L : ℝ))]
    have hL_ne : (L : ℝ) ≠ 0 := by linarith
    field_simp [hn_pos.ne', hL_ne]
  rw [h_term_eq] at h_thm15
  have hp₀_le_one : p₀ ≤ 1 := by
    dsimp [p₀]
    have : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    linarith
  have h_anti :=
    antitoneOn_decodingSuccessProb C ⟨hp'_nonneg, hp'_le_p₀.trans hp₀_le_one⟩
      ⟨hp₀_nonneg, hp₀_le_one⟩ hp'_le_p₀
  rw [qaryProb_mlDecoder_add_comm_eq C p₀ hc] at h_thm15
  rw [qaryProb_mlDecoder_add_comm_eq C p' hc]
  exact h_thm15.trans h_anti

private theorem card_le_two_mul_of_isListDecodable_of_gt_threshold
    {n L : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ (C : Set (Fin n → F)))]
    {p : ℝ} (hpq : ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) < p)
    (hn : 1 / (2 * (p - ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) ^ 2) ≤ (n : ℝ))
    (hL : IsListDecodable p L (C : Set (Fin n → F))) :
    ((Finset.univ.filter (· ∈ (C : Set (Fin n → F)))).card : ℝ) ≤ 2 * (L : ℝ) := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq1 : (1 : ℝ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hq1_ne : q - 1 ≠ 0 := by linarith
  let pu : ℝ := (q - 1) / q
  let η : ℝ := p - pu
  have hη : 0 < η := sub_pos.mpr hpq
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hpu : pu ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hq0.le, (div_le_one hq0).mpr (by linarith)⟩
  have h_wt (z : Fin n → F) : qaryNoisyWeight pu z = (q ^ n)⁻¹ := by
    have hc (a : F) : qaryCoordWeight pu a = q⁻¹ := by
      by_cases ha : a = 0
      · rw [ha, qaryCoordWeight_zero]; dsimp [pu]; field_simp [hq0.ne']; ring
      · rw [qaryCoordWeight_of_ne_zero pu ha]; dsimp [pu, q] at hq1_ne ⊢
        field_simp [hq0.ne', hq1_ne]
    simp [qaryNoisyWeight_def, hc]
  let B0 : Finset (Fin n → F) := Finset.univ.filter fun z : Fin n → F ↦ (hammingNorm z : ℝ) ≤ p * n
  have h_compl : qaryProb pu {z : Fin n → F | (hammingNorm z : ℝ) ≤ p * n} +
      qaryProb pu {z : Fin n → F | pu * n + η * n < (hammingNorm z : ℝ)} = 1 := by
    rw [qaryProb_def, qaryProb_def, ← Finset.sum_add_distrib,
      ← sum_qaryNoisyWeight_eq_one (F := F) (n := n) pu]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [show pu * n + η * n = p * n by dsimp [pu, η]; ring]
    by_cases hz : (hammingNorm z : ℝ) ≤ p * n
    · simp only [Set.mem_ofPred_eq, hz, ↓reduceIte, not_lt.mpr hz, add_zero]
    · simp only [Set.mem_ofPred_eq, hz, ↓reduceIte, lt_of_not_ge hz, zero_add]
  have h_tail := qaryProb_hammingNorm_gt_le (F := F) (n := n) hpu (t := η * n) (by positivity)
  have h_exp_le : Real.exp (-2 * (η * n) ^ 2 / n) ≤ 1 / 2 := by
    have h1 : 1 ≤ n * (2 * η ^ 2) := (div_le_iff₀ (by positivity)).mp hn
    have h_eq : -2 * (η * n) ^ 2 / n = -(n * (2 * η ^ 2)) := by field_simp [hn0.ne']
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_one_le_half
  have hB0_ge : q ^ n / 2 ≤ (B0.card : ℝ) := by
    have h_eq : qaryProb pu {z : Fin n → F | (hammingNorm z : ℝ) ≤ p * n} =
        (B0.card : ℝ) * (q ^ n)⁻¹ := by
      rw [qaryProb_def]; simp_rw [Set.mem_ofPred_eq, h_wt, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]; rfl
    have h_mul := mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ (B0.card : ℝ) * (q ^ n)⁻¹ by linarith) (pow_nonneg hq0.le n)
    rwa [mul_assoc, inv_mul_cancel₀ (pow_pos hq0 n).ne', mul_one, one_div_mul_eq_div] at h_mul
  let CF : Finset (Fin n → F) := Finset.univ.filter (· ∈ (C : Set (Fin n → F)))
  have hS_eq : (∑ c ∈ CF, ∑ w : Fin n → F,
      if (hammingDist w c : ℝ) ≤ p * n then (1 : ℕ) else 0) = CF.card * B0.card := by
    have h_in (c : Fin n → F) :
        (∑ w : Fin n → F, if (hammingDist w c : ℝ) ≤ p * n then (1 : ℕ) else 0) = B0.card := by
      simp_rw [← card_wordSupport_sub_eq_hammingDist, card_wordSupport_eq_hammingNorm]
      refine (Fintype.sum_equiv (Equiv.subRight c) _
        (fun z : Fin n → F ↦ if (hammingNorm z : ℝ) ≤ p * n then (1 : ℕ) else 0)
        fun _ ↦ rfl).trans (by rw [Finset.sum_boole, Nat.cast_id])
    simp [h_in]
  have hS_le : (∑ c ∈ CF, ∑ w : Fin n → F,
      if (hammingDist w c : ℝ) ≤ p * n then (1 : ℕ) else 0) ≤ Fintype.card F ^ n * L := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul])
    rw [Finset.sum_boole, Nat.cast_id]
    have h_eq : CF.filter (fun c ↦ (hammingDist w c : ℝ) ≤ p * n) =
        @Finset.filter (Fin n → F) (fun c ↦ c ∈ (C : Set (Fin n → F)) ∧
          (hammingDist w c : ℝ) ≤ p * n) (Classical.decPred _) Finset.univ := by
      ext c; simp [CF]
    exact h_eq ▸ (isListDecodable_iff.mp hL) w
  have h_real : (CF.card : ℝ) * (B0.card : ℝ) ≤ q ^ n * (L : ℝ) := by
    dsimp [q]; exact_mod_cast hS_eq ▸ hS_le
  exact le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left hB0_ge (Nat.cast_nonneg CF.card)]) (pow_pos hq0 n)

private theorem qaryProb_hammingDist_le_le_exp {n : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    {p' : ℝ} (hpq : ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) < p') (hp1 : p' < 1)
    {c c' : Fin n → F} (hne : c ≠ c') :
    qaryProb p' {z : Fin n → F | hammingDist (c + z) c ≤ hammingDist (c + z) c'} ≤
      Real.exp (-(√(p' / ((Fintype.card F : ℝ) - 1)) - √(1 - p')) ^ 2 *
        (hammingDist c c' : ℝ)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq_ge2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq2
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hp'_pos : 0 < p' := lt_of_le_of_lt (div_nonneg (by linarith) hq0.le) hpq
  have hp'_icc : p' ∈ Set.Icc (0 : ℝ) 1 := ⟨hp'_pos.le, hp1.le⟩
  let u : ℝ := 1 - p'; let v : ℝ := p' / (q - 1)
  have hu0 : 0 < u := sub_pos.mpr hp1
  have hv0 : 0 < v := div_pos hp'_pos hq1
  have huv : u < v := by
    have hqp : q - 1 < p' * q := (div_lt_iff₀ hq0).mp hpq
    rw [← sub_pos, show v - u = (p' * q - (q - 1)) / (q - 1) by
      dsimp [u, v]; field_simp [hq1.ne']; ring]
    exact div_pos (by linarith) hq1
  let t : ℝ := √(v / u)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (div_pos hv0 hu0)
  have ht1 : 1 ≤ t := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hu0).mpr huv.le)
  have hu_t : u * t = √(u * v) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ u * t), mul_pow,
      Real.sq_sqrt (div_pos hv0 hu0).le]; congr 1; field_simp [hu0.ne']
  have hv_t : v * t⁻¹ = √(u * v) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ v * t⁻¹), mul_pow, inv_pow,
      Real.sq_sqrt (div_pos hv0 hu0).le]; congr 1; field_simp [hu0.ne', hv0.ne']
  let g : Fin n → F → ℝ := fun i a ↦
    if c i = c' i then 1 else if a = 0 then t else if a = c' i - c i then t⁻¹ else 1
  have hg_nn (i : Fin n) (a : F) : 0 ≤ g i a := by dsimp [g]; split_ifs <;> positivity
  have h_coord (i : Fin n) :
      ∑ a : F, qaryCoordWeight p' a * g i a = if c i = c' i then 1 else 1 - (√v - √u) ^ 2 := by
    by_cases hci : c i = c' i
    · simp [hci, g, sum_qaryCoordWeight_eq_one]
    · simp only [hci, ↓reduceIte]
      let d : F := c' i - c i
      have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hci)
      have hd_mem : d ∈ Finset.univ.erase (0 : F) := Finset.mem_erase.mpr ⟨hd0, Finset.mem_univ d⟩
      rw [← Finset.add_sum_erase (Finset.univ : Finset F) _ (Finset.mem_univ (0 : F)),
        ← Finset.add_sum_erase ((Finset.univ : Finset F).erase 0) _ hd_mem]
      have h0 : qaryCoordWeight p' (0 : F) * g i (0 : F) = √(u * v) := by
        simpa [g, hci, qaryCoordWeight_zero] using hu_t
      have hd_t : qaryCoordWeight p' d * g i d = √(u * v) := by
        simpa [g, hci, hd0, d, qaryCoordWeight_of_ne_zero p' hd0, v, q] using hv_t
      have h_rest :
          ∑ a ∈ (Finset.univ.erase (0 : F)).erase d, qaryCoordWeight p' a * g i a = 1 - u - v := by
        have h_eq : ∑ a ∈ (Finset.univ.erase (0 : F)).erase d, qaryCoordWeight p' a * g i a =
            (((Finset.univ.erase (0 : F)).erase d).card : ℝ) * v := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun a ha ↦ ?_
          have had : a ≠ d := Finset.ne_of_mem_erase ha
          have ha0 : a ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
          rw [qaryCoordWeight_of_ne_zero p' ha0]; dsimp [g, v, q]; simp [hci, ha0, had, d]
        have h_card : (((Finset.univ.erase (0 : F)).erase d).card : ℝ) = q - 2 := by
          rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, show Fintype.card F - 1 - 1 = Fintype.card F - 2 by omega,
            Nat.cast_sub hq2]; norm_num [q]
        rw [h_eq, h_card]; dsimp [u, v]; field_simp [hq1.ne']; ring
      have hmul : √v * √u = √(u * v) := by rw [mul_comm, ← Real.sqrt_mul hu0.le v]
      have h_sq : (√v - √u) ^ 2 = v - 2 * √(u * v) + u := by
        rw [sub_sq, Real.sq_sqrt hv0.le, Real.sq_sqrt hu0.le]; linarith
      rw [h0, hd_t, h_rest, h_sq]; ring
  have h_base_nn : 0 ≤ 1 - (√v - √u) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h_nn : 0 ≤ ∑ a : F, qaryCoordWeight p' a * g i a :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (qaryCoordWeight_nonneg hp'_icc a) (hg_nn i a)
    simpa [h_coord i, hi] using h_nn
  have h_prod_ge (z : Fin n → F) (hz : hammingDist (c + z) c ≤ hammingDist (c + z) c') :
      1 ≤ ∏ i : Fin n, g i (z i) := by
    let S := Finset.univ.filter fun i ↦ c i ≠ c' i
    let S₁ := S.filter fun i ↦ z i = 0; let S₂ := S.filter fun i ↦ z i = c' i - c i
    let A₁ := Finset.univ.filter fun i ↦ (c + z) i ≠ c i
    let A₂ := Finset.univ.filter fun i ↦ (c + z) i ≠ c' i
    have h_sdiff : A₁ \ S = A₂ \ S := by
      ext i; simp only [A₁, A₂, S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, not_not, Pi.add_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [← h2], h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by rwa [← h2] at h1, h2⟩⟩
    have h_i1 : A₁ ∩ S = S \ S₁ := by
      ext i; simp only [A₁, S, S₁, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, Pi.add_apply, ne_eq, add_eq_left]; tauto
    have h_i2 : A₂ ∩ S = S \ S₂ := by
      ext i; simp only [A₂, S, S₂, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, Pi.add_apply, ne_eq, eq_sub_iff_add_eq'.symm]; tauto
    have h_c1 := card_inter_add_card_sdiff A₁ S; have h_c2 := card_inter_add_card_sdiff A₂ S
    have h_s1 := card_sdiff_add_card_eq_card (filter_subset (fun i ↦ z i = 0) S)
    have h_s2 := card_sdiff_add_card_eq_card (filter_subset (fun i ↦ z i = c' i - c i) S)
    change A₁.card ≤ A₂.card at hz
    have hS21 : S₂.card ≤ S₁.card := by
      change (S \ S₁).card + S₁.card = S.card at h_s1
      change (S \ S₂).card + S₂.card = S.card at h_s2
      rw [h_i1] at h_c1; rw [h_i2, ← h_sdiff] at h_c2; omega
    have h_fac (i : Fin n) :
        g i (z i) = (if i ∈ S₁ then t else 1) * (if i ∈ S₂ then t⁻¹ else 1) := by
      dsimp [g, S₁, S₂, S]
      by_cases hci : c i = c' i
      · simp [hci]
      · have hd0 : c' i - c i ≠ 0 := sub_ne_zero.mpr (Ne.symm hci)
        by_cases hz0 : z i = 0
        · simp [hci, hz0, hd0.symm]
        · by_cases hzd : z i = c' i - c i <;> simp [hci, hz0, hzd, hd0]
    simp_rw [h_fac, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
    rw [show S₁.card = S₂.card + (S₁.card - S₂.card) by omega, pow_add, mul_right_comm,
      ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
    exact one_le_pow₀ ht1
  have h_prob_le : qaryProb p' {z | hammingDist (c + z) c ≤ hammingDist (c + z) c'} ≤
      ∑ z : Fin n → F, qaryNoisyWeight p' z * ∏ i : Fin n, g i (z i) := by
    rw [qaryProb_def]; refine sum_le_sum fun z _ ↦ ?_
    by_cases hz : hammingDist (c + z) c ≤ hammingDist (c + z) c'
    · simpa [hz] using le_mul_of_one_le_right (qaryNoisyWeight_nonneg hp'_icc z) (h_prod_ge z hz)
    · simpa [hz] using mul_nonneg (qaryNoisyWeight_nonneg hp'_icc z)
        (prod_nonneg fun i _ ↦ hg_nn i (z i))
  have h_sum_eq : (∑ z : Fin n → F, qaryNoisyWeight p' z * ∏ i : Fin n, g i (z i)) =
      (1 - (√v - √u) ^ 2) ^ hammingDist c c' := by
    have h_mul (z : Fin n → F) : qaryNoisyWeight p' z * ∏ i : Fin n, g i (z i) =
        ∏ i : Fin n, (qaryCoordWeight p' (z i) * g i (z i)) := by
      rw [qaryNoisyWeight_def, prod_mul_distrib]
    simp_rw [h_mul, ← Fintype.prod_sum (f := fun i a ↦ qaryCoordWeight p' a * g i a), h_coord,
      prod_ite, prod_const_one, one_mul, prod_const]; rfl
  calc
    qaryProb p' {z | hammingDist (c + z) c ≤ hammingDist (c + z) c'}
      ≤ (1 - (√v - √u) ^ 2) ^ hammingDist c c' := h_prob_le.trans_eq h_sum_eq
    _ ≤ (Real.exp (-(√v - √u) ^ 2)) ^ hammingDist c c' :=
        pow_le_pow_left₀ h_base_nn (by linarith [Real.add_one_le_exp (-(√v - √u) ^ 2)]) _
    _ = Real.exp (-(√v - √u) ^ 2 * (hammingDist c c' : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Theorem 2: if a family of linear codes $\{C_n \subseteq \mathbb{F}_q^n\}$ is eventually
$(p, L_n)$-list-decodable with $0 < p < 1$ and
$d_{\min}(C_n) \ge \frac{q^3}{(1 - p)^2} \ln^4(n L_n)$, then $\{C_n\}$ admits reliable
communication over the $q$-ary symmetric channel with noise parameter $p_n = p - 7 / \ln n$. -/
theorem admitsReliableCommQSC_of_isListDecodable_ln_pow_four
    [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {C : ∀ n, Submodule F (Fin n → F)} {L : ℕ → ℕ}
    (hL : ∀ᶠ n : ℕ in Filter.atTop, IsListDecodable p (L n) (C n : Set (Fin n → F)))
    (hd : ∀ᶠ n : ℕ in Filter.atTop,
      (Fintype.card F : ℝ) ^ 3 / (1 - p) ^ 2 *
        (Real.log ((n : ℝ) * (L n : ℝ))) ^ 4 ≤
      ((C n : Set (Fin n → F)).hammingMinDist : ℝ)) :
    AdmitsReliableCommQSC (fun n ↦ p - 7 / Real.log (n : ℝ))
      (fun n ↦ (C n : Set (Fin n → F))) := by
  have h_log_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_seven_div_zero : Tendsto (fun n : ℕ ↦ 7 / Real.log (n : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (7 : ℝ))).div_atTop h_log_atTop
  have h_ev_five : ∀ᶠ n : ℕ in atTop, 5 ≤ n := eventually_ge_atTop 5
  have h_eps : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  by_cases hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)
  · refine ⟨fun n ↦ mlDecoder (C n), fun n ↦ 2 / (n : ℝ), h_eps, ?_⟩
    filter_upwards [h_ev_five, h_seven_div_zero.eventually (ge_mem_nhds hp0), hL, hd] with
      n hn5 hp_log hLn hdn
    refine ⟨fun m ↦ mlDecoder_mem (C n) m, fun c hc ↦ ?_⟩
    have hpq_sub : p - (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) := by
      linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 4 : ℝ))]
    exact listDecodable_mlDecoder_success_sub_seven_div_log (C n) hn5 hp_log hp1 hpq_sub hLn hdn hc
  · classical
    let q : ℝ := (Fintype.card F : ℝ)
    have hq2 : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast Nat.succ_le_of_lt Fintype.one_lt_card
    have hq0 : 0 < q := by linarith
    have hq1 : 0 < q - 1 := by linarith
    let pu : ℝ := (q - 1) / q; let η : ℝ := p - pu
    have hη : 0 < η := sub_pos.mpr (not_le.mp hpq)
    let r₀ : ℝ := (η / 4) ^ 2
    let CF : ∀ n, Finset (Fin n → F) := fun n ↦ Finset.univ.filter (· ∈ (C n : Set (Fin n → F)))
    let D : ∀ n, (Fin n → F) → (Fin n → F) := fun n m ↦
      (Finset.exists_max_image (CF n) (fun c ↦ hammingDist m c) ⟨0, by simp [CF]⟩).choose
    refine ⟨D, fun n ↦ 2 / (n : ℝ), h_eps, ?_⟩
    filter_upwards [h_ev_five, h_seven_div_zero.eventually (ge_mem_nhds (half_pos hη)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / (2 * η ^ 2))),
      h_log_atTop.eventually (eventually_ge_atTop (1 / (r₀ * (q ^ 3 / (1 - p) ^ 2)))), hL, hd]
      with n hn5 hp_eta hn_card hlog_r0 hLn hdn
    have hD_spec := fun m ↦
      (Finset.exists_max_image (CF n) (fun c ↦ hammingDist m c) ⟨0, by simp [CF]⟩).choose_spec
    refine ⟨fun m ↦ (Finset.mem_filter.mp (hD_spec m).1).2, fun c hc ↦ ?_⟩
    have hlog_ge : (3 / 2 : ℝ) ≤ Real.log (n : ℝ) := three_div_two_le_log_of_five_le hn5
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let p' : ℝ := p - 7 / Real.log (n : ℝ)
    have hp'_gt : pu < p' := by dsimp [p', η] at *; linarith
    have hp'_lt : p' < 1 := by
      have : 0 < 7 / Real.log (n : ℝ) := div_pos (by norm_num) hlog_pos
      dsimp [p']; linarith
    have hp'_pos : 0 < p' := (div_pos (by linarith) hq0).trans hp'_gt
    let u : ℝ := 1 - p'; let v : ℝ := p' / (q - 1)
    have hu0 : 0 < u := sub_pos.mpr hp'_lt
    have hv0 : 0 < v := div_pos hp'_pos hq1
    have hr₀_le : r₀ ≤ (√v - √u) ^ 2 := by
      have hv1 : √v < 1 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact (div_lt_one hq1).mpr (by linarith))
      have hu1 : √u < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by dsimp [u]; norm_num; linarith)
      have hv_sub_u : η / 2 ≤ v - u := by
        have h_eq : v - u = (q / (q - 1)) * (p' - pu) := by
          dsimp [v, u, pu]; field_simp [hq0.ne', hq1.ne']; ring
        have h_ge1 : 1 ≤ q / (q - 1) := (one_le_div hq1).mpr (by linarith)
        have h_df : η / 2 ≤ p' - pu := by dsimp [p', η] at *; linarith
        rw [h_eq]; nlinarith
      have h_mul : (√v - √u) * (√v + √u) = v - u := by
        nlinarith [Real.sq_sqrt hv0.le, Real.sq_sqrt hu0.le]
      have h_sp : 0 < √v + √u := add_pos (Real.sqrt_pos.mpr hv0) (Real.sqrt_pos.mpr hu0)
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [hη] : η / 4 ≤ √v - √u) 2
    have hCF_le : ((CF n).card : ℝ) ≤ 2 * (L n : ℝ) :=
      card_le_two_mul_of_isListDecodable_of_gt_threshold (C n) (not_le.mp hpq) hn_card hLn
    have hL_pos : 1 ≤ L n := hLn.pos_of_nonempty ⟨0, (C n).zero_mem⟩ hp0.le
    have hL_ne : (L n : ℝ) ≠ 0 := by positivity
    have h_log_le_r0d : Real.log ((n : ℝ) * (L n : ℝ)) ≤
        r₀ * ((C n : Set (Fin n → F)).hammingMinDist : ℝ) := by
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      have hlog_nL : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) * (L n : ℝ)) :=
        Real.log_le_log hn_pos (le_mul_of_one_le_right hn_pos.le (by exact_mod_cast hL_pos))
      have h_sq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have h_cube : Real.log (n : ℝ) ≤ (Real.log ((n : ℝ) * (L n : ℝ))) ^ 3 :=
        (by nlinarith : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3).trans
          (pow_le_pow_left₀ hlog_pos.le hlog_nL 3)
      have h_one : 1 ≤ r₀ * (q ^ 3 / (1 - p) ^ 2) * Real.log (n : ℝ) := by
        have := (div_le_iff₀ (by positivity : 0 < r₀ * (q ^ 3 / (1 - p) ^ 2))).mp hlog_r0
        linarith
      have h_nn : 0 ≤ Real.log ((n : ℝ) * (L n : ℝ)) := by linarith
      have h1 := mul_le_mul_of_nonneg_right h_one h_nn
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_cube (by positivity : 0 ≤ r₀ * (q ^ 3 / (1 - p) ^ 2))) h_nn
      have h3 := mul_le_mul_of_nonneg_left hdn (by positivity : 0 ≤ r₀)
      linarith
    have h_wt_nn (z : Fin n → F) : 0 ≤ qaryNoisyWeight p' z :=
      qaryNoisyWeight_nonneg ⟨hp'_pos.le, hp'_lt.le⟩ z
    have h_err_le : (∑ z : Fin n → F, if D n (c + z) ≠ c then qaryNoisyWeight p' z else 0) ≤
        ∑ c' ∈ (CF n).erase c,
          qaryProb p' {z : Fin n → F | hammingDist (c + z) c ≤ hammingDist (c + z) c'} := by
      simp_rw [qaryProb_def]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hzc : D n (c + z) = c
      · simp only [hzc, ne_eq, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact h_wt_nn z; exact le_rfl]
      · simp only [ne_eq, hzc, not_false_eq_true, ↓reduceIte]
        have h_max : hammingDist (c + z) c ≤ hammingDist (c + z) (D n (c + z)) :=
          (hD_spec (c + z)).2 c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
        simpa [h_max] using Finset.single_le_sum
          (f := fun c' ↦ if z ∈ {z | hammingDist (c + z) c ≤ hammingDist (c + z) c'} then
            qaryNoisyWeight p' z else 0)
          (fun _ _ ↦ by split_ifs <;> [exact h_wt_nn z; exact le_rfl])
          (Finset.mem_erase.mpr ⟨hzc, (hD_spec (c + z)).1⟩)
    have h_union : (∑ z : Fin n → F, if D n (c + z) ≠ c then qaryNoisyWeight p' z else 0) ≤
        2 / (n : ℝ) := by
      have h_pw (c' : Fin n → F) (hc' : c' ∈ (CF n).erase c) :
          qaryProb p' {z : Fin n → F | hammingDist (c + z) c ≤ hammingDist (c + z) c'} ≤
            Real.exp (-r₀ * ((C n : Set (Fin n → F)).hammingMinDist : ℝ)) := by
        have hne : c ≠ c' := (Finset.mem_erase.mp hc').1.symm
        have hc'C : c' ∈ C n := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc')).2
        have hd_le : ((C n : Set (Fin n → F)).hammingMinDist : ℝ) ≤ (hammingDist c c' : ℝ) := by
          exact_mod_cast Set.hammingMinDist_le hc hc'C hne
        exact (qaryProb_hammingDist_le_le_exp hp'_gt hp'_lt hne).trans
          (Real.exp_le_exp.mpr (by nlinarith))
      calc
        (∑ z : Fin n → F, if D n (c + z) ≠ c then qaryNoisyWeight p' z else 0)
          ≤ (CF n).card * Real.exp (-r₀ * ((C n : Set (Fin n → F)).hammingMinDist : ℝ)) :=
            (h_err_le.trans (Finset.sum_le_sum h_pw)).trans (by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le)
                (Real.exp_nonneg _))
        _ ≤ (2 * (L n : ℝ)) * Real.exp (-Real.log ((n : ℝ) * (L n : ℝ))) :=
            mul_le_mul hCF_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
              (by positivity)
        _ = 2 / (n : ℝ) := by
            rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) * (L n : ℝ))]
            field_simp [hn_pos.ne', hL_ne]
    have h_sum_one : qaryProb p' {z | D n (c + z) = c} +
        (∑ z : Fin n → F, if D n (c + z) ≠ c then qaryNoisyWeight p' z else 0) = 1 := by
      rw [qaryProb_def, ← Finset.sum_add_distrib, ← sum_qaryNoisyWeight_eq_one (F := F) (n := n) p']
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hzc : D n (c + z) = c <;>
        simp only [Set.mem_ofPred_eq, hzc, ↓reduceIte, ne_eq, not_true_eq_false,
          not_false_eq_true, add_zero, zero_add]
    linarith

/-! ### Section 5 & Section 1.1: Theorem 1 (List-Decoding Capacity Implies qSC Capacity) -/

private theorem two_mul_exp_neg_quarter_rpow_le {x : ℝ} (hx : 1 ≤ x) :
    2 * x * Real.exp (-(1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) ≤
      6400000 * x ^ (-(1 / 4 : ℝ)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let y : ℝ := x ^ (1 / 4 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hy4 : y ^ 4 = x := by
    dsimp [y]
    rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]
    norm_num
  let u : ℝ := (1 / 4 : ℝ) * y
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have h_u5_le : u / 5 ≤ Real.exp (u / 5) := by
    have := Real.add_one_le_exp (u / 5)
    linarith
  have h_pow5 : (u / 5) ^ 5 ≤ (Real.exp (u / 5)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) h_u5_le 5
  have h_exp5 : (Real.exp (u / 5)) ^ 5 = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h_exp5] at h_pow5
  have h_prod_le_one : (u / 5) ^ 5 * Real.exp (-u) ≤ 1 := by
    calc
      (u / 5) ^ 5 * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h_pow5 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_rpow_neg : x ^ (-(1 / 4 : ℝ)) = y⁻¹ := by
    dsimp [y]
    exact Real.rpow_neg hx_pos.le (1 / 4 : ℝ)
  have hu_eq : -(1 / 4 : ℝ) * y = -u := by dsimp [u]; ring
  change 2 * x * Real.exp (-(1 / 4 : ℝ) * y) ≤ 6400000 * x ^ (-(1 / 4 : ℝ))
  rw [h_rpow_neg, ← hy4, hu_eq, ← div_eq_mul_inv, le_div_iff₀ hy_pos]
  have h_id : 2 * y ^ 4 * Real.exp (-u) * y = 6400000 * ((u / 5) ^ 5 * Real.exp (-u)) := by
    dsimp [u]
    ring
  rw [h_id]
  linarith

/-- No sequence of linear codes over $\mathbb{F}_q$ can achieve list-decoding capacity at noise
fraction $p \in ((q - 1) / q, 1)$, recalled from
`InformationTheory.not_achievesListDecodingCapacity_of_gt_threshold`. -/
theorem not_achievesListDecodingCapacity_of_gt_threshold
    [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp1 : p < 1)
    (hpq : ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) < p)
    (C : ∀ n, Submodule F (Fin n → F)) :
    ¬ AchievesListDecodingCapacity p C :=
  InformationTheory.not_achievesListDecodingCapacity_of_gt_threshold hp1 hpq C

/-- For every finite field $F$ and $p \in (0, 1 - 1 / q)$, the canonical Zyablov–Pinsker linear
code family achieves list-decoding capacity (`InformationTheory.AchievesListDecodingCapacity`),
recalled from `InformationTheory.zyablovPinskerCodeFamily_achievesListDecodingCapacity`. -/
theorem zyablovPinskerCodeFamily_achievesListDecodingCapacity
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 < p) (hpq : p < 1 - 1 / (Fintype.card F : ℝ)) :
    AchievesListDecodingCapacity p (InformationTheory.zyablovPinskerCodeFamily F hp0 hpq) :=
  InformationTheory.zyablovPinskerCodeFamily_achievesListDecodingCapacity F hp0 hpq

/-- At the threshold $p = (q - 1) / q$, the repetition code family
`fun n ↦ TauCeti.repetitionCode F (Fin n)` achieves list-decoding capacity, recalled from
`InformationTheory.repetitionCode_achievesListDecodingCapacity`. -/
theorem repetitionCode_achievesListDecodingCapacity
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    AchievesListDecodingCapacity (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))
      (fun n ↦ TauCeti.repetitionCode F (Fin n)) :=
  InformationTheory.repetitionCode_achievesListDecodingCapacity F

/-- Theorem 1: if $p \in (0, 1)$ and $\{C_n \subseteq \mathbb{F}_q^n\}$ is a sequence of
linear codes achieving list-decoding capacity at noise fraction $p$ whose minimum distance
satisfies $d_{\min}(C_n) / (q^3 / (1 - p)^2) \to \infty$, then $\{C_n\}$ achieves capacity over the
$q$-ary symmetric channel $\mathrm{qSC}_p$. -/
theorem achievesQSCCapacity_of_achievesListDecodingCapacity
    [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {C : ∀ n, Submodule F (Fin n → F)}
    (hCap : AchievesListDecodingCapacity p C)
    (hd : Filter.Tendsto
      (fun n ↦ ((C n : Set (Fin n → F)).hammingMinDist : ℝ) /
        ((Fintype.card F : ℝ) ^ 3 / (1 - p) ^ 2))
      Filter.atTop Filter.atTop) :
    AchievesQSCCapacity p C := by
  by_cases hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)
  swap
  · exact False.elim
      (not_achievesListDecodingCapacity_of_gt_threshold hp1 (not_le.mp hpq) C hCap)
  refine ⟨by simp_rw [codeRate_eq_codingCodeRate]; exact hCap.1, ?_⟩
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_ge_two : (2 : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq_pos : 0 < q := by linarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_sq_le_one : (1 - p) ^ 2 ≤ 1 := by
    have : 1 - p ≤ 1 := by linarith
    nlinarith
  let M : ℕ → ℝ := fun n ↦
    ((C n : Set (Fin n → F)).hammingMinDist : ℝ) / (q ^ 3 / (1 - p) ^ 2)
  have hM_atTop : Tendsto M atTop atTop := hd
  let L : ℕ → ℕ := fun n ↦ max 1 ⌊M n⌋₊
  have hL_atTop : Tendsto L atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hM_atTop) (b : ℝ)
    refine ⟨N, fun n hn ↦ ?_⟩
    exact (Nat.le_floor (hN n hn)).trans (le_max_right 1 _)
  obtain ⟨ε₁, hε₁_lim, hε₁_ev⟩ := hCap.2 L hL_atTop
  let δ : ℕ → ℝ := fun n ↦ (M n) ^ (-(1 / 4 : ℝ))
  let η₁ : ℕ → ℝ := fun n ↦ ε₁ n + (n : ℝ) ^ (-(1 / 4 : ℝ)) + δ n
  let η₂ : ℕ → ℝ := fun n ↦ 2 * (L n : ℝ) * Real.exp (-(1 / 4 : ℝ) * (M n) ^ (1 / 4 : ℝ))
  let ε : ℕ → ℝ := fun n ↦ max (η₁ n) (η₂ n)
  have h_rpow_neg : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  have h_n_quarter_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    h_rpow_neg.comp tendsto_natCast_atTop_atTop
  have hδ_lim : Tendsto δ atTop (nhds 0) := h_rpow_neg.comp hM_atTop
  have hη₁_lim : Tendsto η₁ atTop (nhds 0) := by
    simpa [η₁] using (hε₁_lim.add h_n_quarter_lim).add hδ_lim
  have h_ev_M1 : ∀ᶠ n : ℕ in atTop, 1 ≤ M n :=
    hM_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  have hη₂_lim : Tendsto η₂ atTop (nhds 0) := by
    refine squeeze_zero' (f := η₂) (g := fun n ↦ 6400000 * δ n)
      (Eventually.of_forall fun n ↦ by dsimp [η₂]; positivity) ?_ ?_
    · filter_upwards [h_ev_M1] with n hnM1
      have hL_le_M : (L n : ℝ) ≤ M n := by
        have h_one_le_floor : 1 ≤ ⌊M n⌋₊ := Nat.le_floor (by simpa using hnM1)
        have hL_eq : L n = ⌊M n⌋₊ := max_eq_right h_one_le_floor
        rw [hL_eq]
        exact Nat.floor_le (zero_le_one.trans hnM1)
      have h_step :
          η₂ n ≤ 2 * M n * Real.exp (-(1 / 4 : ℝ) * (M n) ^ (1 / 4 : ℝ)) := by
        dsimp [η₂]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL_le_M (by norm_num)) (Real.exp_nonneg _)
      exact h_step.trans (two_mul_exp_neg_quarter_rpow_le hnM1)
    · simpa using hδ_lim.const_mul (6400000 : ℝ)
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    simpa [ε] using hη₁_lim.max hη₂_lim
  refine ⟨fun n ↦ mlDecoder (C n), ε, hε_lim, ?_⟩
  have h_ev_ε_le_p : ∀ᶠ n : ℕ in atTop, ε n ≤ p :=
    hε_lim.eventually (ge_mem_nhds hp0)
  filter_upwards [h_ev_M1, hε₁_ev, h_ev_ε_le_p] with n hnM1 hε₁n hεn_le_p
  rcases hε₁n with ⟨hε₁_nonneg, hL_dec⟩
  have hM_pos : 0 < M n := lt_of_lt_of_le zero_lt_one hnM1
  have hδ_pos : 0 < δ n := Real.rpow_pos_of_pos hM_pos _
  have h_quarter_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hη₁_nonneg : 0 ≤ η₁ n := by
    dsimp [η₁]
    linarith
  have hε_nonneg : 0 ≤ ε n := hη₁_nonneg.trans (le_max_left _ _)
  have hp_sub_ε_nonneg : 0 ≤ p - ε n := sub_nonneg.mpr hεn_le_p
  have hp_le_one : p ≤ 1 := hp1.le
  have hp_sub_ε_le_one : p - ε n ≤ 1 := by linarith
  refine ⟨hε_nonneg, ⟨hp_sub_ε_nonneg, hp_sub_ε_le_one⟩,
    fun m ↦ mlDecoder_mem (C n) m, fun c hc ↦ ?_⟩
  let d : ℝ := ((C n : Set (Fin n → F)).hammingMinDist : ℝ)
  have h_d_eq : d = M n * (q ^ 3 / (1 - p) ^ 2) := by
    dsimp [M, d]
    have h_denom_ne : q ^ 3 / (1 - p) ^ 2 ≠ 0 := by positivity
    exact (div_mul_cancel₀ _ h_denom_ne).symm
  have h_q3_div_ge : 4 * q ≤ q ^ 3 / (1 - p) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1p_pos)]
    have h1 : 4 * q * (1 - p) ^ 2 ≤ 4 * q * 1 :=
      mul_le_mul_of_nonneg_left h1p_sq_le_one (by positivity)
    have h2 : 4 * q * 1 ≤ q ^ 3 := by
      calc
        4 * q * 1 = q * (2 : ℝ) ^ 2 := by ring
        _ ≤ q * q ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq_ge_two 2) hq_pos.le
        _ = q ^ 3 := by ring
    exact h1.trans h2
  have hd_ge_4q_real : 4 * q ≤ d := by
    rw [h_d_eq]
    calc
      4 * q = 1 * (4 * q) := by ring
      _ ≤ M n * (q ^ 3 / (1 - p) ^ 2) :=
          mul_le_mul hnM1 h_q3_div_ge (by positivity) hM_pos.le
  have hd4q : 4 * Fintype.card F ≤ (C n : Set (Fin n → F)).hammingMinDist := by
    dsimp [q, d] at hd_ge_4q_real
    exact_mod_cast hd_ge_4q_real
  have hη₁_le_ε : η₁ n ≤ ε n := le_max_left _ _
  have hη₂_le_ε : η₂ n ≤ ε n := le_max_right _ _
  have hp₀_nonneg : 0 ≤ (p - ε₁ n) - (n : ℝ) ^ (-(1 / 4 : ℝ)) - δ n := by
    have : p - ε n ≤ (p - ε₁ n) - (n : ℝ) ^ (-(1 / 4 : ℝ)) - δ n := by
      dsimp [η₁] at hη₁_le_ε
      linarith
    exact hp_sub_ε_nonneg.trans this
  have hpq_sub :
      (p - ε₁ n) - (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) := by
    linarith
  have h_thm15 :=
    listDecodable_mlDecoder_success_ge (C n) hd4q hδ_pos hp₀_nonneg hpq_sub hL_dec hc
  have h_q_rpow_sq : (q ^ (3 / 2 : ℝ)) ^ 2 = q ^ 3 := by
    rw [← Real.rpow_natCast (q ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hq_pos.le]
    norm_num
  have h_M_sq :
      ((1 - p) * (√d / q ^ (3 / 2 : ℝ))) ^ 2 = M n := by
    have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
    rw [mul_pow, div_pow, Real.sq_sqrt hd_nonneg, h_q_rpow_sq]
    dsimp [M, d]
    have hq3_ne : q ^ 3 ≠ 0 := by positivity
    field_simp [h1p_pos.ne', hq3_ne]
  have h_sqrt_M :
      (1 - p) * (√d / q ^ (3 / 2 : ℝ)) = (M n) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← h_M_sq, Real.sqrt_sq (by positivity)]
  have h_prod_M_quarter :
      (1 - p) * (√d / q ^ (3 / 2 : ℝ)) * δ n = (M n) ^ (1 / 4 : ℝ) := by
    rw [h_sqrt_M]
    dsimp [δ]
    rw [← Real.rpow_add hM_pos]
    norm_num
  have h_exp_le :
      Real.exp (-(1 - (p - ε₁ n)) / 4 * (√d / q ^ (3 / 2 : ℝ)) * δ n) ≤
        Real.exp (-(1 / 4 : ℝ) * (M n) ^ (1 / 4 : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [← h_prod_M_quarter]
    have h_factor_nonneg : 0 ≤ (√d / q ^ (3 / 2 : ℝ)) * δ n := by positivity
    have h_coef : -(1 - (p - ε₁ n)) / 4 ≤ -(1 / 4 : ℝ) * (1 - p) := by linarith
    calc
      -(1 - (p - ε₁ n)) / 4 * (√d / q ^ (3 / 2 : ℝ)) * δ n
        = (-(1 - (p - ε₁ n)) / 4) * ((√d / q ^ (3 / 2 : ℝ)) * δ n) := by ring
      _ ≤ (-(1 / 4 : ℝ) * (1 - p)) * ((√d / q ^ (3 / 2 : ℝ)) * δ n) :=
          mul_le_mul_of_nonneg_right h_coef h_factor_nonneg
      _ = -(1 / 4 : ℝ) * ((1 - p) * (√d / q ^ (3 / 2 : ℝ)) * δ n) := by ring
  have h_lhs_le :
      1 - ε n ≤
        1 - 2 * (L n : ℝ) *
          Real.exp (-(1 - (p - ε₁ n)) / 4 * (√d / q ^ (3 / 2 : ℝ)) * δ n) := by
    have h_mul :
        2 * (L n : ℝ) *
            Real.exp (-(1 - (p - ε₁ n)) / 4 * (√d / q ^ (3 / 2 : ℝ)) * δ n) ≤
          η₂ n := by
      dsimp [η₂]
      exact mul_le_mul_of_nonneg_left h_exp_le (by positivity)
    linarith
  have h_p_sub_η₁_eq :
      (p - ε₁ n) - (n : ℝ) ^ (-(1 / 4 : ℝ)) - δ n = p - η₁ n := by
    dsimp [η₁]
    ring
  rw [h_p_sub_η₁_eq, qaryProb_mlDecoder_add_comm_eq (C n) (p - η₁ n) hc] at h_thm15
  have hp_sub_ε_le_η₁ : p - ε n ≤ p - η₁ n := by linarith
  have hp_sub_η₁_le_one : p - η₁ n ≤ 1 := by linarith
  have h_anti :=
    antitoneOn_decodingSuccessProb (C n)
      ⟨hp_sub_ε_nonneg, hp_sub_ε_le_one⟩
      ⟨hp₀_nonneg.trans_eq h_p_sub_η₁_eq, hp_sub_η₁_le_one⟩
      hp_sub_ε_le_η₁
  rw [qaryProb_mlDecoder_add_comm_eq (C n) (p - ε n) hc]
  exact (h_lhs_le.trans h_thm15).trans h_anti

/-- **Intended-domain joint non-vacuity and existence of capacity-achieving linear codes**:
for every finite field $F$ and every noise fraction $p \in (0, (q - 1) / q]$, there exists a
sequence of linear codes $C_n \le F^n$ that simultaneously achieves list-decoding capacity at $p$,
has minimum distance satisfying $d_{\min}(C_n) / (q^3 / (1 - p)^2) \to \infty$, and hence achieves
capacity over the $q$-ary symmetric channel $\mathrm{qSC}_p$ by Theorem 1.

For $p < (q - 1) / q$ this instantiates the Zyablov–Pinsker random linear code theorem
(`InformationTheory.exists_linearCode_seq_zyablovPinsker`); at the boundary $p = (q - 1) / q$
it is witnessed by the canonical repetition codes `TauCeti.repetitionCode F (Fin n)`. -/
theorem exists_linearCode_achievesListDecodingCapacity_and_minDist
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 < p)
    (hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :
    ∃ C : ∀ n, Submodule F (Fin n → F),
      AchievesListDecodingCapacity p C ∧
      Filter.Tendsto
        (fun n ↦ ((C n : Set (Fin n → F)).hammingMinDist : ℝ) /
          ((Fintype.card F : ℝ) ^ 3 / (1 - p) ^ 2))
        Filter.atTop Filter.atTop ∧
      AchievesQSCCapacity p C := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by positivity
  have h_thr_eq :
      1 - 1 / (Fintype.card F : ℝ) =
        ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) := by
    field_simp [hq0.ne']
  have hp1 : p < 1 := lt_of_le_of_lt hpq ((div_lt_one hq0).mpr (by linarith))
  have h_denom_pos : 0 < (Fintype.card F : ℝ) ^ 3 / (1 - p) ^ 2 := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  rcases lt_or_eq_of_le hpq with hpq_lt | hpq_eq
  · have hpq_lt' : p < 1 - 1 / (Fintype.card F : ℝ) := by rwa [h_thr_eq]
    let C : ∀ n, Submodule F (Fin n → F) := InformationTheory.zyablovPinskerCodeFamily F hp0 hpq_lt'
    obtain ⟨δ, hδ0, _, hdist, _⟩ :=
      (InformationTheory.exists_linearCode_seq_zyablovPinsker F hp0 hpq_lt').choose_spec
    have hCap : AchievesListDecodingCapacity p C :=
      zyablovPinskerCodeFamily_achievesListDecodingCapacity F hp0 hpq_lt'
    have hd :
        Filter.Tendsto
          (fun n ↦ ((C n : Set (Fin n → F)).hammingMinDist : ℝ) /
            ((Fintype.card F : ℝ) ^ 3 / (1 - p) ^ 2))
          Filter.atTop Filter.atTop := by
      have h_lin :
          Filter.Tendsto
            (fun n : ℕ ↦ (δ / ((Fintype.card F : ℝ) ^ 3 / (1 - p) ^ 2)) * (n : ℝ))
            Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (div_pos hδ0 h_denom_pos) tendsto_natCast_atTop_atTop
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h_lin
      filter_upwards [hdist] with n hn
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hn h_denom_pos.le
    exact ⟨C, hCap, hd, achievesQSCCapacity_of_achievesListDecodingCapacity hp0 hp1 hCap hd⟩
  · subst hpq_eq
    let C : ∀ n, Submodule F (Fin n → F) := fun n ↦ TauCeti.repetitionCode F (Fin n)
    have hCap :
        AchievesListDecodingCapacity (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) C :=
      repetitionCode_achievesListDecodingCapacity F
    have hd :
        Filter.Tendsto
          (fun n ↦ ((C n : Set (Fin n → F)).hammingMinDist : ℝ) /
            ((Fintype.card F : ℝ) ^ 3 /
              (1 - ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) ^ 2))
          Filter.atTop Filter.atTop := by
      have h_eq :
          (fun n ↦ ((C n : Set (Fin n → F)).hammingMinDist : ℝ) /
            ((Fintype.card F : ℝ) ^ 3 /
              (1 - ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) ^ 2)) =
            fun n : ℕ ↦ (1 / ((Fintype.card F : ℝ) ^ 3 /
              (1 - ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) ^ 2)) * (n : ℝ) := by
        ext n
        simp [C, TauCeti.hammingMinDist_repetitionCode, div_eq_inv_mul]
      rw [h_eq]
      exact Filter.Tendsto.const_mul_atTop (one_div_pos.mpr h_denom_pos)
        tendsto_natCast_atTop_atTop
    exact ⟨C, hCap, hd, achievesQSCCapacity_of_achievesListDecodingCapacity hp0 hp1 hCap hd⟩

/-- **Counterexample to literal Theorem 15 (`main.tex:616-621`) above $(q - 1) / q$**:
for $q = 2$, $n = 60^4$, the binary repetition code $C = \mathrm{rep}_{\mathbb{F}_2}(n)$,
$p = 9 / 10$, $\delta = 1 / 10$, and $L = 2$, all hypotheses of literal Theorem 15 hold except
$p - n^{-1/4} \le (q - 1) / q$ (here $p - n^{-1/4} - \delta = 47 / 60 > 1 / 2$), yet the
maximum-likelihood decoding success probability satisfies
$\Pr_{z \sim p - n^{-1/4} - \delta}[D^*(0 + z) = 0] <
1 - 2 L \exp\!\left(-\frac{1 - p}{4} \frac{\sqrt{d_{\min}(C)}}{q^{3/2}} \delta\right)$. -/
theorem exists_counterexample_literal_thm15_of_gt_threshold :
    ∃ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (p δ : ℝ) (L : ℕ),
      4 * Fintype.card (ZMod 2) ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist ∧
      0 < δ ∧
      0 ≤ p - (n : ℝ) ^ (-(1 / 4 : ℝ)) - δ ∧
      p < 1 ∧
      IsListDecodable p L (C : Set (Fin n → ZMod 2)) ∧
      ∃ c ∈ C,
        qaryProb (p - (n : ℝ) ^ (-(1 / 4 : ℝ)) - δ) {z | mlDecoder C (c + z) = c} <
          1 - 2 * (L : ℝ) *
            Real.exp (-(1 - p) / 4 *
              (√((C : Set (Fin n → ZMod 2)).hammingMinDist : ℝ) /
                (Fintype.card (ZMod 2) : ℝ) ^ (3 / 2 : ℝ)) * δ) := by
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = 60 ^ 4 := ⟨60 ^ 4, rfl⟩
  let C : Submodule (ZMod 2) (Fin n → ZMod 2) := TauCeti.repetitionCode (ZMod 2) (Fin n)
  have hn_pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hd_eq : (C : Set (Fin n → ZMod 2)).hammingMinDist = n := by simp [C]
  have hd4q : 4 * Fintype.card (ZMod 2) ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist := by
    rw [hd_eq, ZMod.card 2, hn_eq]; norm_num
  have h_n_cast : (n : ℝ) = (60 : ℝ) ^ (4 : ℕ) := by rw [hn_eq]; norm_num
  have h_n_rpow : (n : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 60 := by
    rw [h_n_cast, ← Real.rpow_natCast (60 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_sqrt_n : √(n : ℝ) = 3600 := by
    rw [show (n : ℝ) = 3600 ^ 2 by rw [h_n_cast]; norm_num, Real.sqrt_sq (by norm_num)]
  have h_list : IsListDecodable (9 / 10 : ℝ) 2 (C : Set (Fin n → ZMod 2)) := by
    rw [isListDecodable_iff]; intro w
    have hsub :
        ((@Finset.filter (Fin n → ZMod 2)
          (fun c ↦ c ∈ (C : Set (Fin n → ZMod 2)) ∧ (hammingDist w c : ℝ) ≤ (9 / 10 : ℝ) * n)
          (Classical.decPred _) Finset.univ : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) ⊆
          (C : Set (Fin n → ZMod 2)) := by
      intro c hc; simp only [Finset.mem_coe, @Finset.mem_filter _ _ (Classical.decPred _)] at hc
      exact hc.2.1
    have h_card_le :
        (@Finset.filter (Fin n → ZMod 2)
          (fun c ↦ c ∈ (C : Set (Fin n → ZMod 2)) ∧ (hammingDist w c : ℝ) ≤ (9 / 10 : ℝ) * n)
          (Classical.decPred _) Finset.univ).card ≤ Nat.card (C : Set (Fin n → ZMod 2)) := by
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_coe_finset, Set.ncard_def] at hle
    have h_rep_card : Nat.card (C : Set (Fin n → ZMod 2)) = 2 := by
      have h1 := TauCeti.natCard_repetitionCode (R := ZMod 2) (ι := Fin n)
      rwa [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card 2] at h1
    omega
  refine ⟨n, C, 9 / 10, 1 / 10, 2, hd4q, by norm_num, by rw [h_n_rpow]; norm_num, by norm_num,
    h_list, 0, C.zero_mem, ?_⟩
  rw [h_n_rpow, hd_eq, h_sqrt_n, ZMod.card 2, show (9 / 10 : ℝ) - 1 / 60 - 1 / 10 = 47 / 60 by
    norm_num]
  have h_rhs : (3 / 4 : ℝ) < 1 - 2 * (2 : ℝ) *
      Real.exp (-(1 - 9 / 10) / 4 * (3600 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (1 / 10)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2_rpow_lt : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < 3 ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith
    have h_exp_arg : -(1 - 9 / 10 : ℝ) / 4 * (3600 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (1 / 10) < -3 := by
      have h9 : (3 : ℝ) < 9 / (2 : ℝ) ^ (3 / 2 : ℝ) := (lt_div_iff₀ hpos).mpr (by linarith)
      linarith [show -(1 - 9 / 10 : ℝ) / 4 * (3600 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (1 / 10) =
        -(9 / (2 : ℝ) ^ (3 / 2 : ℝ)) by ring]
    have h_exp_lt : Real.exp (-3 : ℝ) < 1 / 16 := by
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos 3) (by norm_num)]
      have h_sum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h_sum; norm_num at h_sum
      have h_pow : ((8 : ℝ) / 3) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [← Real.exp_nat_mul] at h_pow; norm_num at h_pow; linarith
    linarith [Real.exp_lt_exp.mpr h_exp_arg]
  have h_zmod2_dich : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h_lhs : qaryProb (F := ZMod 2) (47 / 60) {z | mlDecoder C (0 + z) = 0} ≤ 1 / 2 := by
    let ones : Fin n → ZMod 2 := fun _ ↦ 1
    have h_ones_sum (z : Fin n → ZMod 2) : hammingNorm z + hammingNorm (z + ones) = n := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0)
          (Finset.univ.filter fun i : Fin n ↦ (z + ones) i ≠ 0) := by
        rw [Finset.disjoint_filter]; intro i _ h0 h1
        rcases h_zmod2_dich (z i) with h | h
        · exact h0 h
        · exact h1 (by dsimp [ones]; rw [h]; decide)
      have hunion : (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0) ∪
          (Finset.univ.filter fun i : Fin n ↦ (z + ones) i ≠ 0) = Finset.univ := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        by_cases hzi : z i = 0 <;> [right; left] <;> simp [ones, hzi]
      have hcard := card_union_of_disjoint hdisj
      rw [hunion, card_univ, Fintype.card_fin] at hcard; simpa [hammingNorm] using hcard.symm
    have h_sub_set : {z : Fin n → ZMod 2 | mlDecoder C (0 + z) = 0} ⊆
        {z : Fin n → ZMod 2 | (hammingNorm z : ℝ) ≤ (n : ℝ) / 2} := by
      intro z hz; simp only [Set.mem_ofPred_eq, zero_add] at hz ⊢
      have h1_mem : ones ∈ C := (TauCeti.mem_repetitionCode (R := ZMod 2) (ι := Fin n)).mpr ⟨1, rfl⟩
      have h_le : hammingNorm z ≤ hammingNorm (z - ones) :=
        hammingNorm_le_of_wordLe ((mlDecoder_eq_zero_iff (C := C) (z := z)).mp hz _ h1_mem)
      have hsub_eq : z - ones = z + ones := by
        ext i; have : ∀ a : ZMod 2, a - 1 = a + 1 := by decide
        exact this (z i)
      have h_nat : 2 * hammingNorm z ≤ n := by have := h_ones_sum z; rw [← hsub_eq] at this; omega
      linarith [show (2 : ℝ) * (hammingNorm z : ℝ) ≤ n by exact_mod_cast h_nat]
    have h_prob_mono : qaryProb (F := ZMod 2) (n := n) (47 / 60) {z | mlDecoder C (0 + z) = 0} ≤
        qaryProb (F := ZMod 2) (n := n) (47 / 60) {z | (hammingNorm z : ℝ) ≤ (n : ℝ) / 2} := by
      classical
      rw [qaryProb_def, qaryProb_def]; refine sum_le_sum fun z _ ↦ ?_
      by_cases hz : z ∈ {z : Fin n → ZMod 2 | mlDecoder C (0 + z) = 0}
      · simp only [hz, h_sub_set hz, ↓reduceIte, le_rfl]
      · simp only [hz, ↓reduceIte]
        split_ifs <;> [exact qaryNoisyWeight_nonneg (by norm_num) z; exact le_rfl]
    have h_flip : qaryProb (F := ZMod 2) (n := n) (47 / 60)
        {z | (hammingNorm z : ℝ) ≤ (n : ℝ) / 2} =
        qaryProb (F := ZMod 2) (n := n) (13 / 60) {z | (n : ℝ) / 2 ≤ (hammingNorm z : ℝ)} := by
      classical
      rw [qaryProb_def, qaryProb_def]
      refine Fintype.sum_equiv (Equiv.addRight ones) _ _ fun z ↦ ?_
      have h_wt : qaryNoisyWeight (F := ZMod 2) (47 / 60) z =
          qaryNoisyWeight (F := ZMod 2) (13 / 60) (z + ones) := by
        simp only [qaryNoisyWeight_def]; refine prod_congr rfl fun i _ ↦ ?_
        rcases h_zmod2_dich (z i) with h0 | h1
        · simp [qaryCoordWeight_def, ones, h0, ZMod.card 2]; norm_num
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [qaryCoordWeight_def, ones, h1, h11, ZMod.card 2]; norm_num
      have h_mem_iff : (hammingNorm z : ℝ) ≤ (n : ℝ) / 2 ↔
          (n : ℝ) / 2 ≤ (hammingNorm (z + ones) : ℝ) := by
        have : (hammingNorm z : ℝ) + (hammingNorm (z + ones) : ℝ) = n := by
          exact_mod_cast h_ones_sum z
        constructor <;> intro h <;> linarith
      simp only [Equiv.coe_addRight, Set.mem_ofPred_eq, h_mem_iff, h_wt]
      by_cases h : (n : ℝ) / 2 ≤ (hammingNorm (z + ones) : ℝ) <;> simp only [h, ↓reduceIte]
    have h_hoeff := qaryProb_hammingNorm_ge_le (F := ZMod 2) (n := n) (p := 13 / 60)
      (by norm_num) (t := (17 / 60 : ℝ) * n) (by positivity)
    have h_prob_eq : qaryProb (F := ZMod 2) (n := n) (13 / 60)
        {z | (n : ℝ) / 2 ≤ (hammingNorm z : ℝ)} =
        qaryProb (F := ZMod 2) (n := n) (13 / 60)
          {z | (13 / 60 : ℝ) * n + (17 / 60 : ℝ) * n ≤ (hammingNorm z : ℝ)} := by
      classical
      rw [qaryProb_def, qaryProb_def]; refine sum_congr rfl fun z _ ↦ ?_
      have hiff : (n : ℝ) / 2 ≤ (hammingNorm z : ℝ) ↔
          (13 / 60 : ℝ) * n + (17 / 60 : ℝ) * n ≤ (hammingNorm z : ℝ) := by
        constructor <;> intro h <;> linarith
      simp only [Set.mem_ofPred_eq, hiff]
    have h_exp_le : Real.exp (-2 * ((17 / 60 : ℝ) * n) ^ 2 / n) ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr (by rw [h_n_cast]; norm_num)).trans exp_neg_one_le_half
    exact ((h_prob_mono.trans_eq h_flip).trans_eq h_prob_eq).trans (h_hoeff.trans h_exp_le)
  norm_num only at h_rhs ⊢; linarith

/-! ### Section 5: Concrete Intended-Domain Non-Vacuity Witness over $\mathbb{F}_2^8$ -/

private def ones8 : Fin 8 → ZMod 2 := fun _ ↦ 1

private def repCode8 : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2) {ones8}

private theorem ones8_ne_zero : ones8 ≠ 0 := by
  intro h; have h0 : ones8 0 = (0 : Fin 8 → ZMod 2) 0 := congr_fun h 0; revert h0; decide

private theorem mem_repCode8_iff {c : Fin 8 → ZMod 2} :
    c ∈ repCode8 ↔ c = 0 ∨ c = ones8 := by
  rw [repCode8, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; fin_cases a
    · exact Or.inl (zero_smul (ZMod 2) ones8)
    · exact Or.inr (one_smul (ZMod 2) ones8)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul (ZMod 2) ones8⟩
    · exact ⟨1, one_smul (ZMod 2) ones8⟩

private theorem hammingDist_zero_ones8 :
    hammingDist (0 : Fin 8 → ZMod 2) ones8 = 8 := by decide

private theorem hammingMinDist_repCode8 :
    (repCode8 : Set (Fin 8 → ZMod 2)).hammingMinDist = 8 := by
  have h0 : (0 : Fin 8 → ZMod 2) ∈ (repCode8 : Set (Fin 8 → ZMod 2)) := repCode8.zero_mem
  have h1 : ones8 ∈ (repCode8 : Set (Fin 8 → ZMod 2)) := mem_repCode8_iff.mpr (Or.inr rfl)
  refine le_antisymm ((Set.hammingMinDist_le h0 h1 ones8_ne_zero.symm).trans_eq
    hammingDist_zero_ones8) ?_
  rw [Set.le_hammingMinDist_iff ⟨0, h0, ones8, h1, ones8_ne_zero.symm⟩]
  intro x hx y hy hxy
  rcases mem_repCode8_iff.mp hx with rfl | rfl <;>
    rcases mem_repCode8_iff.mp hy with rfl | rfl
  · exact False.elim (hxy rfl)
  · rw [hammingDist_zero_ones8]
  · rw [hammingDist_comm, hammingDist_zero_ones8]
  · exact False.elim (hxy rfl)

private theorem card_repCode8_finset :
    (@Finset.filter (Fin 8 → ZMod 2)
      (fun c : Fin 8 → ZMod 2 ↦ c ∈ (repCode8 : Set (Fin 8 → ZMod 2)))
      (Classical.decPred _) Finset.univ).card = 2 := by
  have h_eq : (@Finset.filter (Fin 8 → ZMod 2)
      (fun c : Fin 8 → ZMod 2 ↦ c ∈ (repCode8 : Set (Fin 8 → ZMod 2)))
      (Classical.decPred _) Finset.univ) = {0, ones8} := by
    ext c; rw [@Finset.mem_filter _ _ (Classical.decPred _)]; simp [mem_repCode8_iff]
  rw [h_eq, Finset.card_pair ones8_ne_zero.symm]

private theorem isListDecodable_repCode8_two (p : ℝ) :
    IsListDecodable p 2 (repCode8 : Set (Fin 8 → ZMod 2)) := by
  rw [isListDecodable_iff]; intro w
  refine le_trans (Finset.card_le_card fun c hc ↦ ?_) card_repCode8_finset.le
  rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hc ⊢
  exact ⟨Finset.mem_univ c, hc.2.1⟩

private theorem isListDecodable_repCode8_three_eighths :
    IsListDecodable (3 / 8 : ℝ) 1 (repCode8 : Set (Fin 8 → ZMod 2)) := by
  rw [isListDecodable_iff]; intro w
  change (@Finset.filter (Fin 8 → ZMod 2) (fun c ↦ c ∈ (repCode8 : Set (Fin 8 → ZMod 2)) ∧
    (hammingDist w c : ℝ) ≤ (3 / 8 : ℝ) * 8) (Classical.decPred _) Finset.univ).card ≤ 1
  rw [Finset.card_le_one_iff]; intro x y hx hy
  have hx' : x ∈ repCode8 ∧ (hammingDist w x : ℝ) ≤ (3 / 8 : ℝ) * 8 := by
    simpa [@Finset.mem_filter _ _ (Classical.decPred _)] using hx
  have hy' : y ∈ repCode8 ∧ (hammingDist w y : ℝ) ≤ (3 / 8 : ℝ) * 8 := by
    simpa [@Finset.mem_filter _ _ (Classical.decPred _)] using hy
  have h_tri : (hammingDist x y : ℝ) ≤ (hammingDist w x : ℝ) + (hammingDist w y : ℝ) := by
    exact_mod_cast (by rw [hammingDist_comm w x]; exact hammingDist_triangle x w y)
  by_contra hxy
  have h8 := Set.hammingMinDist_le hx'.1 hy'.1 hxy
  rw [hammingMinDist_repCode8] at h8
  linarith [hx'.2, hy'.2, (show (8 : ℝ) ≤ hammingDist x y by exact_mod_cast h8)]

/-- Concrete non-vacuity witness on the binary repetition code
$C = \mathrm{span}_{\mathbb{F}_2}\{(1, \dots, 1)\} \subseteq \mathbb{F}_2^8$:
$C \neq \bot$ has minimum distance $d_{\min}(C) = 8 = 4 q$, is $(3 / 8, 1)$-list-decodable and
$(9 / 10, 2)$-list-decodable, and jointly satisfies all hypotheses and conclusions of Equation (19)
(`decodingSuccessProb_sub_pow_quarter_ge`), Theorem 14 (`decodingSuccessProb_sharp_transition`),
and Theorem 15 (`listDecodable_mlDecoder_success_ge`). -/
theorem exists_intended_domain_witness_fin_eight_zmod_two :
    ∃ (C : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (p δ : ℝ) (L : ℕ),
      C ≠ ⊥ ∧
      (C : Set (Fin 8 → ZMod 2)).hammingMinDist = 8 ∧
      4 * Fintype.card (ZMod 2) ≤ (C : Set (Fin 8 → ZMod 2)).hammingMinDist ∧
      IsListDecodable (3 / 8 : ℝ) 1 (C : Set (Fin 8 → ZMod 2)) ∧
      IsListDecodable p L (C : Set (Fin 8 → ZMod 2)) ∧
      0 < δ ∧
      0 ≤ p - (8 : ℝ) ^ (-(1 / 4 : ℝ)) - δ ∧
      p - (8 : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((Fintype.card (ZMod 2) : ℝ) - 1) / (Fintype.card (ZMod 2) : ℝ) ∧
      1 / (2 * (L : ℝ)) ≤ decodingSuccessProb C (p - (8 : ℝ) ^ (-(1 / 4 : ℝ))) ∧
      ∀ c ∈ C,
        1 - 2 * (L : ℝ) *
          Real.exp (-(1 - p) / 4 *
            (√((C : Set (Fin 8 → ZMod 2)).hammingMinDist : ℝ) /
              (Fintype.card (ZMod 2) : ℝ) ^ (3 / 2 : ℝ)) * δ) ≤
          qaryProb (p - (8 : ℝ) ^ (-(1 / 4 : ℝ)) - δ) {z | mlDecoder C (c + z) = c} := by
  have h_gt : (3 / 2 : ℝ) < (8 : ℝ) ^ (1 / 4 : ℝ) := by
    have h2 := Real.rpow_lt_rpow (by norm_num) (by norm_num : ((3 / 2 : ℝ) ^ 4 : ℝ) < 8)
      (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (3 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  have h_lt : (8 : ℝ) ^ (1 / 4 : ℝ) < 2 := by
    have h2 := Real.rpow_lt_rpow (by norm_num) (by norm_num : (8 : ℝ) < (2 : ℝ) ^ 4)
      (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  have h_neg_lt : (8 : ℝ) ^ (-(1 / 4 : ℝ)) < 2 / 3 := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 3 / 2) h_gt]
  have h_neg_gt : (1 / 2 : ℝ) < (8 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]
    exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by norm_num) _) h_lt
  have h_ne_bot : repCode8 ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]; exact ⟨ones8, mem_repCode8_iff.mpr (Or.inr rfl), ones8_ne_zero⟩
  have hd4q : 4 * Fintype.card (ZMod 2) ≤ (repCode8 : Set (Fin 8 → ZMod 2)).hammingMinDist := by
    rw [hammingMinDist_repCode8, ZMod.card 2]
  have hδ : (0 : ℝ) < 1 / 100 := by norm_num
  have hp0 : 0 ≤ (9 / 10 : ℝ) - (8 : ℝ) ^ (-(1 / 4 : ℝ)) - 1 / 100 := by linarith
  have hpq : (9 / 10 : ℝ) - (8 : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ((Fintype.card (ZMod 2) : ℝ) - 1) / (Fintype.card (ZMod 2) : ℝ) := by
    rw [ZMod.card 2]; push_cast; linarith
  have hL9 : IsListDecodable (9 / 10 : ℝ) 2 (repCode8 : Set (Fin 8 → ZMod 2)) :=
    isListDecodable_repCode8_two (9 / 10 : ℝ)
  refine ⟨repCode8, 9 / 10, 1 / 100, 2, h_ne_bot, hammingMinDist_repCode8, hd4q,
    isListDecodable_repCode8_three_eighths, hL9, hδ, hp0, hpq,
    decodingSuccessProb_sub_pow_quarter_ge repCode8 (by decide) (by linarith) hpq hL9,
    fun c hc ↦ listDecodable_mlDecoder_success_ge repCode8 hd4q hδ hp0 hpq hL9 hc⟩

end Papers.arxiv_2410_20020
