module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Peter Just, Hanyun Yin,
   Krishna Narayanan, Ruihong Huang, Chao Tian, "OD-Stega: LLM-Based Relatively Secure
   Steganography via Optimized Distributions", arXiv:2410.04328 (v1),
   https://arxiv.org/abs/2410.04328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04328.Truncation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Autoregressive Sequence Divergences, Arithmetic Coding Intervals, and Prefix Prompting

Formalization of autoregressive sequence distributions and divergence chain rules, arithmetic
coding dyadic and cumulative token intervals, non-bijective subword tokenization mismatch,
prefix-prompted steganographic decoding, and the prefix-length failure-probability bound for
*OD-Stega: LLM-Based Relatively Secure Steganography via Optimized Distributions*
(`arXiv:2410.04328v1`).

## Main declarations

- **Autoregressive sequence distributions and chain rules**: `autoregressivePMF`,
  `autoregressivePMF_apply_toReal`, `support_autoregressivePMF_subset`,
  `pmfShannonEntropyReal_autoregressivePMF`, `discreteKLDivPMF_autoregressivePMF`,
  `isKLFeasible_autoregressivePMF`, `isKLFeasible_autoregressivePMF_klOptimalDist`,
  `sum_prefix_entropy_le_autoregressivePMF_klOptimalDist`,
  `pmfShannonEntropyReal_autoregressivePMF_le_klOptimalDist_of_indep`,
  `exists_autoregressivePMF_klOptimalDist_entropy_lt`, `autoregressivePMF_klOptimalDist_zero`,
  `autoregressivePMF_klOptimalDist_adaptiveDelta_zero`, `autoregressivePMF_tvOptimalDist_zero`,
  `tvDistL1_autoregressivePMF_le_sum`, `isTVFeasible_autoregressivePMF`,
  `isTVFeasible_autoregressivePMF_tvOptimalDist`.
- **Arithmetic coding dyadic and cumulative token intervals**: `dyadicLower`, `dyadicUpper`,
  `dyadicInterval`, `dyadicLower_nonneg`, `dyadicLower_lt_dyadicUpper`, `dyadicUpper_le_one`,
  `dyadicInterval_subset_Ico_zero_one`, `dyadicInterval_append_subset`,
  `disjoint_dyadicInterval_of_ne`, `dyadicInterval_example_10111`, `tokenInterval`,
  `disjoint_tokenInterval`, `eq_of_dyadicInterval_subset_tokenInterval`,
  `pmfShannonEntropyBase_two_uniform_fin_four`.
- **Tokenization mismatch, prefix prompting, and failure-probability bounds**:
  `exists_tokenizer_merge_mismatch`, `prefixPrompt_decode_eq`,
  `tokenError_prob_bound_imp_prefix_gt`, `tokenError_prob_bound_imp_list_length_gt`,
  `tokenError_simplified_iff`, `tokenError_prob_bound_of_prefix_ge`.

## Source correspondence

In `ARR2025May_July.tex` (`arXiv:2410.04328v1`):
- Section 2.1 (lines 150–160), Section 3.1/4.3/5.3 zero-budget baseline, and Section 6 (line 466):
  autoregressive sequence law (`autoregressivePMF`), entropy and KL chain rules
  (`pmfShannonEntropyReal_autoregressivePMF`, `discreteKLDivPMF_autoregressivePMF`), sequence
  KL/TV control (`isKLFeasible_autoregressivePMF_klOptimalDist`,
  `tvDistL1_autoregressivePMF_le_sum`), and history-dependent non-optimality
  (`exists_autoregressivePMF_klOptimalDist_entropy_lt`).
- Section 2.2 (`\label{sec:AC}`, lines 161–177), Figure 1, and Section 3
  introduction (line 179): dyadic bitstream intervals (`dyadicLower`, `dyadicUpper`,
  `dyadicInterval`, `dyadicInterval_example_10111`), cumulative token intervals (`tokenInterval`),
  and the 2-bit uniform 4-token benchmark (`pmfShannonEntropyBase_two_uniform_fin_four`).
- Section 4.1 (`\label{sec:token_err}`, lines 263–278), Figure 3, and
  Appendix L (`\label{sec:token}`, lines 969–979, `\label{eq:ignore_b_in_b+L}` at lines 972–975):
  subword merge mismatch (`exists_tokenizer_merge_mismatch`), $B$-bit prefix round-trip recovery
  (`prefixPrompt_decode_eq`), and high-probability prefix-length bounds
  (`tokenError_prob_bound_imp_prefix_gt`, `tokenError_prob_bound_imp_list_length_gt`,
  `tokenError_simplified_iff`, `tokenError_prob_bound_of_prefix_ge`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory Set

namespace Papers.arxiv_2410_04328

section AutoregressiveSequence

section General

variable {V : Type*}

/-- Autoregressive sequence distribution over `m` tokens induced by causal next-token kernels
`P_step : ∀ t : ℕ, (Fin t → V) → PMF V`. -/
def autoregressivePMF (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) : ∀ m : ℕ, PMF (Fin m → V)
  | 0 => PMF.pure Fin.elim0
  | m + 1 => (autoregressivePMF P_step m).bind fun xs ↦ (P_step m xs).map (Fin.snoc xs)

/-- Definitional unfolding of `autoregressivePMF`. -/
lemma autoregressivePMF_def (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) (m : ℕ) :
    autoregressivePMF P_step m =
      match m with
      | 0 => PMF.pure Fin.elim0
      | k + 1 => (autoregressivePMF P_step k).bind fun xs ↦ (P_step k xs).map (Fin.snoc xs) := by
  cases m <;> rfl

/-- At length `0`, `autoregressivePMF` is the point mass at the empty tuple `Fin.elim0`. -/
@[simp, grind =]
lemma autoregressivePMF_zero (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) :
    autoregressivePMF P_step 0 = PMF.pure Fin.elim0 := by rfl

/-- One-step autoregressive extension rule for `autoregressivePMF P_step (m + 1)`. -/
lemma autoregressivePMF_succ (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) (m : ℕ) :
    autoregressivePMF P_step (m + 1) =
      (autoregressivePMF P_step m).bind fun xs ↦ (P_step m xs).map (Fin.snoc xs) := by rfl

private lemma autoregressivePMF_succ_apply (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) (m : ℕ)
    (xs : Fin (m + 1) → V) :
    autoregressivePMF P_step (m + 1) xs =
      autoregressivePMF P_step m (Fin.init xs) * P_step m (Fin.init xs) (xs (Fin.last m)) := by
  rw [autoregressivePMF_succ, PMF.bind_apply, tsum_eq_single (Fin.init xs)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (xs (Fin.last m))]
    · rw [Fin.snoc_init_self]; simp
    · intro v hv
      have hne : xs ≠ Fin.snoc (Fin.init xs) v := fun heq ↦
        hv (by simpa using (congrFun heq (Fin.last m)).symm)
      simp [hne]
  · intro ys hys
    suffices (P_step m ys).map (Fin.snoc ys) xs = 0 by simp [this]
    rw [PMF.map_apply, tsum_eq_zero_iff]; intro v
    have hne : xs ≠ Fin.snoc ys v := fun heq ↦ hys (by simpa using (congrArg Fin.init heq).symm)
    simp [hne]

private lemma autoregressivePMF_succ_snoc_toReal (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) (m : ℕ)
    (h : Fin m → V) (v : V) :
    (autoregressivePMF P_step (m + 1) (Fin.snoc h v)).toReal =
      (autoregressivePMF P_step m h).toReal * (P_step m h v).toReal := by
  rw [autoregressivePMF_succ_apply, Fin.init_snoc, Fin.snoc_last, ENNReal.toReal_mul]

/-- Real-valued sequence probability factorization of `autoregressivePMF` as the product of
causal conditional token probabilities along prefixes. -/
theorem autoregressivePMF_apply_toReal (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) (m : ℕ)
    (xs : Fin m → V) :
    (autoregressivePMF P_step m xs).toReal =
      ∏ t : Fin m, (P_step t.1 (fun i : Fin t.1 ↦ xs (Fin.castLE t.2.le i)) (xs t)).toReal := by
  induction m with
  | zero => rw [Subsingleton.elim xs Fin.elim0]; simp
  | succ m ih =>
    rw [autoregressivePMF_succ_apply, ENNReal.toReal_mul, ih (Fin.init xs),
      Fin.prod_univ_castSucc]
    congr 1

/-- Tokenwise support inclusion across all causal prefixes propagates to sequence-level support
inclusion between `autoregressivePMF Q_step m` and `autoregressivePMF P_step m`. -/
theorem support_autoregressivePMF_subset {Q_step P_step : ∀ t : ℕ, (Fin t → V) → PMF V} {m : ℕ}
    (hsub : ∀ t < m, ∀ h : Fin t → V, (Q_step t h).support ⊆ (P_step t h).support) :
    (autoregressivePMF Q_step m).support ⊆ (autoregressivePMF P_step m).support := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro xs hxs
    rw [PMF.mem_support_iff, autoregressivePMF_succ_apply, mul_ne_zero_iff] at hxs ⊢
    exact ⟨(PMF.mem_support_iff _ _).1
        (ih (fun t ht h ↦ hsub t (Nat.lt_succ_of_lt ht) h) ((PMF.mem_support_iff _ _).2 hxs.1)),
      (PMF.mem_support_iff _ _).1
        (hsub m (Nat.lt_succ_self m) (Fin.init xs) ((PMF.mem_support_iff _ _).2 hxs.2))⟩

end General

section FiniteVocabulary

variable {V : Type*} [Fintype V]

private def snocProdEquiv (m : ℕ) : ((Fin m → V) × V) ≃ (Fin (m + 1) → V) where
  toFun p := Fin.snoc p.1 p.2
  invFun xs := (Fin.init xs, xs (Fin.last m))
  left_inv p := by simp
  right_inv xs := Fin.snoc_init_self xs

private lemma sum_snoc {m : ℕ} (f : (Fin (m + 1) → V) → ℝ) :
    (∑ xs : Fin (m + 1) → V, f xs) = ∑ h : Fin m → V, ∑ v : V, f (Fin.snoc h v) := by
  rw [← Equiv.sum_comp (snocProdEquiv m), Fintype.sum_prod_type]; simp [snocProdEquiv]

/-- **Chain rule for Shannon entropy of autoregressive sequence distributions**: sequence entropy
decomposes as the prefix-weighted sum of next-token conditional entropies. -/
theorem pmfShannonEntropyReal_autoregressivePMF (Q_step : ∀ t : ℕ, (Fin t → V) → PMF V) (m : ℕ) :
    InformationTheory.pmfShannonEntropyReal (autoregressivePMF Q_step m) =
      ∑ t : Fin m, ∑ h : Fin t.1 → V,
        (autoregressivePMF Q_step t.1 h).toReal *
          InformationTheory.pmfShannonEntropyReal (Q_step t.1 h) := by
  induction m with
  | zero => simp [pmfShannonEntropyReal_pure]
  | succ m ih =>
    rw [pmfShannonEntropyReal_def, sum_snoc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    simp_rw [autoregressivePMF_succ_snoc_toReal, Real.negMulLog_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, one_mul,
      ← pmfShannonEntropyReal_def]

/-- **Chain rule for discrete KL divergence of autoregressive sequence distributions**: under
tokenwise support inclusion, sequence KL divergence decomposes into the prefix-weighted sum of
conditional token KL divergences. -/
theorem discreteKLDivPMF_autoregressivePMF {Q_step P_step : ∀ t : ℕ, (Fin t → V) → PMF V} {m : ℕ}
    (hsub : ∀ t < m, ∀ h : Fin t → V, (Q_step t h).support ⊆ (P_step t h).support) :
    discreteKLDivPMF (autoregressivePMF Q_step m) (autoregressivePMF P_step m) =
      ∑ t : Fin m, ∑ h : Fin t.1 → V,
        (autoregressivePMF Q_step t.1 h).toReal *
          discreteKLDivPMF (Q_step t.1 h) (P_step t.1 h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub_m : ∀ t < m, ∀ h : Fin t → V, (Q_step t h).support ⊆ (P_step t h).support :=
      fun t ht h ↦ hsub t (Nat.lt_succ_of_lt ht) h
    have hsupp_seq := support_autoregressivePMF_subset hsub_m
    have hsub_last := hsub m (Nat.lt_succ_self m)
    rw [discreteKLDivPMF_eq_sum, sum_snoc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih hsub_m]
    have hpt : ∀ (h : Fin m → V) (v : V),
        (autoregressivePMF Q_step (m + 1) (Fin.snoc h v)).toReal *
          Real.log ((autoregressivePMF Q_step (m + 1) (Fin.snoc h v)).toReal /
            (autoregressivePMF P_step (m + 1) (Fin.snoc h v)).toReal) =
        (Q_step m h v).toReal * ((autoregressivePMF Q_step m h).toReal *
          Real.log ((autoregressivePMF Q_step m h).toReal /
            (autoregressivePMF P_step m h).toReal)) +
        (autoregressivePMF Q_step m h).toReal * ((Q_step m h v).toReal *
          Real.log ((Q_step m h v).toReal / (P_step m h v).toReal)) := fun h v ↦ by
      rw [autoregressivePMF_succ_snoc_toReal, autoregressivePMF_succ_snoc_toReal]
      by_cases hQh : autoregressivePMF Q_step m h = 0
      · simp [hQh]
      · by_cases hQv : Q_step m h v = 0
        · simp [hQv]
        · have hPh := (PMF.mem_support_iff _ _).1 (hsupp_seq ((PMF.mem_support_iff _ _).2 hQh))
          have hPv := (PMF.mem_support_iff _ _).1 (hsub_last h ((PMF.mem_support_iff _ _).2 hQv))
          have hq1 := ENNReal.toReal_pos hQh (PMF.apply_ne_top _ _)
          have hq2 := ENNReal.toReal_pos hQv (PMF.apply_ne_top _ _)
          have hp1 := ENNReal.toReal_pos hPh (PMF.apply_ne_top _ _)
          have hp2 := ENNReal.toReal_pos hPv (PMF.apply_ne_top _ _)
          rw [mul_div_mul_comm, Real.log_mul (div_pos hq1 hp1).ne' (div_pos hq2 hp2).ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      PMF.sum_toReal_eq_one, one_mul, ← discreteKLDivPMF_eq_sum]

/-- **Sequence KL budget control**: tokenwise KL feasibility with budgets `δ t` implies sequence
KL feasibility with cumulative budget `∑ t : Fin m, δ t`. -/
theorem isKLFeasible_autoregressivePMF {Q_step P_step : ∀ t : ℕ, (Fin t → V) → PMF V} {m : ℕ}
    {δ : Fin m → ℝ}
    (hfeas : ∀ t : Fin m, ∀ h : Fin t.1 → V, IsKLFeasible (P_step t.1 h) (δ t) (Q_step t.1 h)) :
    IsKLFeasible (autoregressivePMF P_step m) (∑ t : Fin m, δ t)
      (autoregressivePMF Q_step m) := by
  have hsub : ∀ t < m, ∀ h : Fin t → V, (Q_step t h).support ⊆ (P_step t h).support :=
    fun t ht h ↦ ((isKLFeasible_iff _ _ _).1 (hfeas ⟨t, ht⟩ h)).1
  rw [isKLFeasible_iff]; refine ⟨support_autoregressivePMF_subset hsub, ?_⟩
  rw [discreteKLDivPMF_autoregressivePMF hsub]; refine Finset.sum_le_sum fun t _ ↦ ?_
  calc ∑ h : Fin t.1 → V, (autoregressivePMF Q_step t.1 h).toReal *
        discreteKLDivPMF (Q_step t.1 h) (P_step t.1 h)
      ≤ ∑ h : Fin t.1 → V, (autoregressivePMF Q_step t.1 h).toReal * δ t :=
        Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
          (((isKLFeasible_iff _ _ _).1 (hfeas t h)).2) ENNReal.toReal_nonneg
    _ = δ t := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Causal token-by-token `klOptimalDist` optimization satisfies sequence `IsKLFeasible` with
cumulative budget `∑ t : Fin m, δ t.1`. -/
theorem isKLFeasible_autoregressivePMF_klOptimalDist (P_step : ∀ t : ℕ, (Fin t → V) → PMF V)
    {δ : ℕ → ℝ} {m : ℕ} (hδ : ∀ t < m, 0 ≤ δ t) :
    IsKLFeasible (autoregressivePMF P_step m) (∑ t : Fin m, δ t.1)
      (autoregressivePMF (fun t h ↦ klOptimalDist (P_step t h) (δ t)) m) :=
  isKLFeasible_autoregressivePMF fun t h ↦ isKLFeasible_klOptimalDist (P_step t.1 h) (hδ t.1 t.2)

/-- Under the prefix distribution induced by tokenwise `klOptimalDist`, sequence Shannon entropy
dominates the prefix-weighted sum of unadjusted conditional entropies. -/
theorem sum_prefix_entropy_le_autoregressivePMF_klOptimalDist
    (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) {δ : ℕ → ℝ} {m : ℕ} (hδ : ∀ t < m, 0 ≤ δ t) :
    (∑ t : Fin m, ∑ h : Fin t.1 → V,
      (autoregressivePMF (fun s pfx ↦ klOptimalDist (P_step s pfx) (δ s)) t.1 h).toReal *
        InformationTheory.pmfShannonEntropyReal (P_step t.1 h)) ≤
      InformationTheory.pmfShannonEntropyReal
        (autoregressivePMF (fun s pfx ↦ klOptimalDist (P_step s pfx) (δ s)) m) := by
  rw [pmfShannonEntropyReal_autoregressivePMF]
  exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
    (pmfShannonEntropyReal_le_klOptimalDist (P_step t.1 h) (hδ t.1 t.2)
      (isKLFeasible_self (P_step t.1 h) (hδ t.1 t.2))) ENNReal.toReal_nonneg

/-- For history-independent token distributions `fun t _ ↦ P t`, tokenwise `klOptimalDist`
increases total sequence Shannon entropy over `autoregressivePMF (fun t _ ↦ P t) m`. -/
theorem pmfShannonEntropyReal_autoregressivePMF_le_klOptimalDist_of_indep
    (P : ℕ → PMF V) {δ : ℕ → ℝ} {m : ℕ} (hδ : ∀ t < m, 0 ≤ δ t) :
    InformationTheory.pmfShannonEntropyReal (autoregressivePMF (fun t _ ↦ P t) m) ≤
      InformationTheory.pmfShannonEntropyReal
        (autoregressivePMF (fun t _ ↦ klOptimalDist (P t) (δ t)) m) := by
  rw [pmfShannonEntropyReal_autoregressivePMF, pmfShannonEntropyReal_autoregressivePMF]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one,
    one_mul, one_mul]
  exact pmfShannonEntropyReal_le_klOptimalDist (P t.1) (hδ t.1 t.2)
    (isKLFeasible_self (P t.1) (hδ t.1 t.2))

/-- **Myopic non-optimality of causal token-level optimization on history-dependent sequences**:
there exist a 2-step causal kernel `P_step` on `Fin 8` and nonnegative budgets `δ` such that
token-level `klOptimalDist` satisfies sequence KL feasibility yet yields strictly smaller 2-token
sequence Shannon entropy than `autoregressivePMF P_step 2`. -/
theorem exists_autoregressivePMF_klOptimalDist_entropy_lt :
    ∃ (P_step : ∀ t : ℕ, (Fin t → Fin 8) → PMF (Fin 8)) (δ : ℕ → ℝ),
      (∀ t < 2, 0 ≤ δ t) ∧
      IsKLFeasible (autoregressivePMF P_step 2) (∑ t : Fin 2, δ t.1)
        (autoregressivePMF (fun t h ↦ klOptimalDist (P_step t h) (δ t)) 2) ∧
      InformationTheory.pmfShannonEntropyReal
          (autoregressivePMF (fun t h ↦ klOptimalDist (P_step t h) (δ t)) 2) <
        InformationTheory.pmfShannonEntropyReal (autoregressivePMF P_step 2) := by
  let w : Fin 8 → ℝ := fun j ↦ if j = 0 then 7 / 8 else if j = 1 then 1 / 8 else 0
  have hw_nn : ∀ j : Fin 8, 0 ≤ w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hw_sum : ∑ j : Fin 8, ENNReal.ofReal (w j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hw_nn j,
      show ∑ j : Fin 8, w j = 1 by simp [Fin.sum_univ_eight, w]; norm_num, ENNReal.ofReal_one]
  let P₀ : PMF (Fin 8) := PMF.ofFintype (fun j ↦ ENNReal.ofReal (w j)) hw_sum
  let U₈ : PMF (Fin 8) := uniformOnSupport (softmax (fun _ : Fin 8 ↦ (0 : ℝ)))
  let P_step : ∀ t : ℕ, (Fin t → Fin 8) → PMF (Fin 8)
    | 0, _ => P₀ | 1, h => if h 0 = 0 then U₈ else PMF.pure 0 | _ + 2, _ => PMF.pure 0
  let δ : ℕ → ℝ := fun _ ↦ klMaxBudget P₀
  have hδ : ∀ t < 2, 0 ≤ δ t := fun _ _ ↦ klMaxBudget_nonneg P₀
  refine ⟨P_step, δ, hδ, isKLFeasible_autoregressivePMF_klOptimalDist P_step hδ, ?_⟩
  have hP0_supp : P₀.support = ({0, 1} : Set (Fin 8)) := by
    ext j; rw [PMF.mem_support_iff]; fin_cases j <;> simp [P₀, w]
  have hcard_P0 : supportCard P₀ = 2 := by
    rw [supportCard_def, hP0_supp, Set.ncard_pair (by decide)]
  have hHU8 : InformationTheory.pmfShannonEntropyReal U₈ = Real.log 8 := by
    rw [pmfShannonEntropyReal_uniformOnSupport,
      supportCard_eq_card_of_support_univ (support_softmax _), Fintype.card_fin]; norm_num
  have hopt_unif : ∀ R : PMF (Fin 8), uniformOnSupport R = R →
      klOptimalDist R (klMaxBudget P₀) = R := fun R hR ↦ by
    have hmax0 : klMaxBudget R = 0 := (klMaxBudget_eq_zero_iff R).2 hR.symm
    rw [klOptimalDist_eq_uniformOnSupport_of_ge R (hmax0.symm ▸ klMaxBudget_nonneg P₀), hR]
  have hU8_opt : klOptimalDist U₈ (klMaxBudget P₀) = U₈ := hopt_unif U₈
    (((pmfShannonEntropyReal_eq_log_supportCard_iff Set.Subset.rfl).1 (by
      rw [hHU8, supportCard_eq_card_of_support_univ (by simp [U₈]), Fintype.card_fin]
      norm_num)).symm)
  have hpure_opt : klOptimalDist (PMF.pure (0 : Fin 8)) (klMaxBudget P₀) = PMF.pure 0 :=
    hopt_unif _ (((pmfShannonEntropyReal_eq_log_supportCard_iff Set.Subset.rfl).1 (by
      rw [supportCard_def, PMF.support_pure, Set.ncard_singleton, pmfShannonEntropyReal_pure]
      simp)).symm)
  set Q_step : ∀ t : ℕ, (Fin t → Fin 8) → PMF (Fin 8) :=
    fun t h ↦ klOptimalDist (P_step t h) (δ t)
  have hQ0 : Q_step 0 Fin.elim0 = uniformOnSupport P₀ :=
    klOptimalDist_eq_uniformOnSupport_of_ge P₀ le_rfl
  have hQ1 : ∀ h : Fin 1 → Fin 8, Q_step 1 h = P_step 1 h := fun h ↦ by
    dsimp [Q_step, P_step, δ]; split_ifs; exacts [hU8_opt, hpure_opt]
  have hsum_step1 : ∀ R_step : ∀ t : ℕ, (Fin t → Fin 8) → PMF (Fin 8),
      (∀ h : Fin 1 → Fin 8, R_step 1 h = P_step 1 h) →
      (∑ h : Fin 1 → Fin 8, (autoregressivePMF R_step 1 h).toReal *
          InformationTheory.pmfShannonEntropyReal (R_step 1 h)) =
        (R_step 0 Fin.elim0 0).toReal * Real.log 8 := fun R_step hR1 ↦ by
    let h₀ : Fin 1 → Fin 8 := fun _ ↦ 0
    rw [Finset.sum_eq_single h₀]
    · rw [autoregressivePMF_succ_apply, Subsingleton.elim (Fin.init h₀) Fin.elim0,
        autoregressivePMF_zero, PMF.pure_apply_self, one_mul, hR1 h₀]; simp [P_step, h₀, hHU8]
    · intro h _ hne
      have hh0 : h 0 ≠ 0 := fun hz ↦ hne (funext fun i ↦ by rw [Subsingleton.elim i 0, hz])
      rw [hR1 h]; simp [P_step, hh0, pmfShannonEntropyReal_pure]
    · exact fun habs ↦ absurd (Finset.mem_univ h₀) habs
  have h0_ne : P₀ 0 ≠ 0 := by rw [← PMF.mem_support_iff, hP0_supp]; simp
  have hHQ : InformationTheory.pmfShannonEntropyReal (autoregressivePMF Q_step 2) =
      Real.log 2 + (1 / 2 : ℝ) * Real.log 8 := by
    rw [pmfShannonEntropyReal_autoregressivePMF, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [hsum_step1 Q_step hQ1,
      Finset.sum_eq_single Fin.elim0 (fun h _ hne ↦ absurd (Subsingleton.elim h _) hne)
        (fun habs ↦ absurd (Finset.mem_univ _) habs),
      autoregressivePMF_zero, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hQ0,
      pmfShannonEntropyReal_uniformOnSupport, uniformOnSupport_apply_toReal, ite_eq_right h0_ne,
      hcard_P0]; norm_num
  have hHP : (7 / 8 : ℝ) * Real.log 8 ≤
      InformationTheory.pmfShannonEntropyReal (autoregressivePMF P_step 2) := by
    rw [pmfShannonEntropyReal_autoregressivePMF, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [hsum_step1 P_step (fun _ ↦ rfl)]
    have h0_nn : 0 ≤ ∑ h : Fin 0 → Fin 8, (autoregressivePMF P_step 0 h).toReal *
        InformationTheory.pmfShannonEntropyReal (P_step 0 h) := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)
    have hP0_at0 : (P_step 0 Fin.elim0 0).toReal = 7 / 8 := by
      change (ENNReal.ofReal (w 0)).toReal = 7 / 8
      rw [ENNReal.toReal_ofReal (hw_nn 0)]; simp [w]
    rw [hP0_at0]; linarith
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [hHQ]; linarith

/-- At zero KL budget `δ = 0`, replacing each step by `klOptimalDist (P_step t h) 0` leaves
`autoregressivePMF P_step m` unchanged. -/
theorem autoregressivePMF_klOptimalDist_zero (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) (m : ℕ) :
    autoregressivePMF (fun t h ↦ klOptimalDist (P_step t h) 0) m =
      autoregressivePMF P_step m := by simp

/-- At zero adaptive scale `C = 0`, replacing each step by
`klOptimalDist (P_step t h) (adaptiveDelta 0 (P_step t h))` leaves `autoregressivePMF P_step m`
unchanged. -/
theorem autoregressivePMF_klOptimalDist_adaptiveDelta_zero
    (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) (m : ℕ) :
    autoregressivePMF (fun t h ↦ klOptimalDist (P_step t h) (adaptiveDelta 0 (P_step t h))) m =
      autoregressivePMF P_step m := by simp

/-- At zero TV budget `δ = 0`, replacing each step by `tvOptimalDist (P_step t h) 0` leaves
`autoregressivePMF P_step m` unchanged. -/
theorem autoregressivePMF_tvOptimalDist_zero (P_step : ∀ t : ℕ, (Fin t → V) → PMF V) (m : ℕ) :
    autoregressivePMF (fun t h ↦ tvOptimalDist (P_step t h) 0) m =
      autoregressivePMF P_step m := by simp

/-- **Sequence $\ell^1$ total-variation subadditivity**: if conditional step divergences satisfy
`tvDistL1 (Q_step t.1 h) (P_step t.1 h) ≤ δ t` for all `t : Fin m` and prefixes `h`, then the
sequence $\ell^1$ total-variation distance is at most `∑ t : Fin m, δ t`. -/
theorem tvDistL1_autoregressivePMF_le_sum {Q_step P_step : ∀ t : ℕ, (Fin t → V) → PMF V} {m : ℕ}
    {δ : Fin m → ℝ}
    (htv : ∀ t : Fin m, ∀ h : Fin t.1 → V, tvDistL1 (Q_step t.1 h) (P_step t.1 h) ≤ δ t) :
    tvDistL1 (autoregressivePMF Q_step m) (autoregressivePMF P_step m) ≤ ∑ t : Fin m, δ t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tvDistL1_def, sum_snoc, Fin.sum_univ_castSucc]
    have hstep : ∀ h : Fin m → V,
        (∑ v : V, |(autoregressivePMF Q_step (m + 1) (Fin.snoc h v)).toReal -
            (autoregressivePMF P_step (m + 1) (Fin.snoc h v)).toReal|) ≤
          |(autoregressivePMF Q_step m h).toReal - (autoregressivePMF P_step m h).toReal| +
            (autoregressivePMF Q_step m h).toReal * δ (Fin.last m) := fun h ↦ by
      set q₁ := (autoregressivePMF Q_step m h).toReal
      set p₁ := (autoregressivePMF P_step m h).toReal
      calc ∑ v : V, |(autoregressivePMF Q_step (m + 1) (Fin.snoc h v)).toReal -
              (autoregressivePMF P_step (m + 1) (Fin.snoc h v)).toReal|
          ≤ ∑ v : V, (|q₁ - p₁| * (P_step m h v).toReal +
              q₁ * |(Q_step m h v).toReal - (P_step m h v).toReal|) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [autoregressivePMF_succ_snoc_toReal, autoregressivePMF_succ_snoc_toReal]
            calc |q₁ * (Q_step m h v).toReal - p₁ * (P_step m h v).toReal|
                = |(q₁ - p₁) * (P_step m h v).toReal +
                    q₁ * ((Q_step m h v).toReal - (P_step m h v).toReal)| := by ring_nf
              _ ≤ |(q₁ - p₁) * (P_step m h v).toReal| +
                    |q₁ * ((Q_step m h v).toReal - (P_step m h v).toReal)| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul,
                            abs_of_nonneg ENNReal.toReal_nonneg]
        _ = |q₁ - p₁| + q₁ * tvDistL1 (Q_step m h) (P_step m h) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              PMF.sum_toReal_eq_one, mul_one, ← tvDistL1_def]
        _ ≤ _ := add_le_add_right
            (mul_le_mul_of_nonneg_left (htv (Fin.last m) h) ENNReal.toReal_nonneg) _
    calc _ ≤ ∑ h : Fin m → V, (|(autoregressivePMF Q_step m h).toReal -
              (autoregressivePMF P_step m h).toReal| +
            (autoregressivePMF Q_step m h).toReal * δ (Fin.last m)) :=
          Finset.sum_le_sum fun h _ ↦ hstep h
      _ = tvDistL1 (autoregressivePMF Q_step m) (autoregressivePMF P_step m) +
            δ (Fin.last m) := by
          rw [Finset.sum_add_distrib, ← tvDistL1_def, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
            one_mul]
      _ ≤ (∑ t : Fin m, δ (Fin.castSucc t)) + δ (Fin.last m) :=
          add_le_add_left (ih fun t h ↦ htv (Fin.castSucc t) h) _

/-- Sequence TV feasibility from tokenwise TV feasibility across all causal prefixes. -/
theorem isTVFeasible_autoregressivePMF {Q_step P_step : ∀ t : ℕ, (Fin t → V) → PMF V} {m : ℕ}
    {δ : Fin m → ℝ}
    (hfeas : ∀ t : Fin m, ∀ h : Fin t.1 → V, IsTVFeasible (P_step t.1 h) (δ t) (Q_step t.1 h)) :
    IsTVFeasible (autoregressivePMF P_step m) (∑ t : Fin m, δ t)
      (autoregressivePMF Q_step m) := by
  rw [isTVFeasible_iff]
  exact ⟨support_autoregressivePMF_subset
      (fun t ht h ↦ ((isTVFeasible_iff _ _ _).1 (hfeas ⟨t, ht⟩ h)).1),
    tvDistL1_autoregressivePMF_le_sum fun t h ↦ ((isTVFeasible_iff _ _ _).1 (hfeas t h)).2⟩

/-- Causal token-by-token `tvOptimalDist` optimization satisfies sequence `IsTVFeasible` with
cumulative budget `∑ t : Fin m, δ t.1`. -/
theorem isTVFeasible_autoregressivePMF_tvOptimalDist (P_step : ∀ t : ℕ, (Fin t → V) → PMF V)
    {δ : ℕ → ℝ} {m : ℕ} (hδ : ∀ t < m, 0 ≤ δ t) :
    IsTVFeasible (autoregressivePMF P_step m) (∑ t : Fin m, δ t.1)
      (autoregressivePMF (fun t h ↦ tvOptimalDist (P_step t h) (δ t)) m) :=
  isTVFeasible_autoregressivePMF fun t h ↦ isTVFeasible_tvOptimalDist (P_step t.1 h) (hδ t.1 t.2)

end FiniteVocabulary

end AutoregressiveSequence

section ArithmeticCodingIntervals

/-- Lower endpoint $\sum_{r=0}^{|bs|-1} b_r 2^{-(r+1)}$ of the dyadic interval encoding `bs`. -/
def dyadicLower : List Bool → ℝ
  | [] => 0
  | b :: bs => ((if b then 1 else 0) + dyadicLower bs) / 2

/-- Definitional unfolding of `dyadicLower`. -/
lemma dyadicLower_def (bs : List Bool) :
    dyadicLower bs =
      match bs with
      | [] => 0
      | b :: rest => ((if b then 1 else 0) + dyadicLower rest) / 2 := by cases bs <;> rfl

/-- `dyadicLower []` is `0`. -/
@[simp, grind =]
lemma dyadicLower_nil : dyadicLower [] = 0 := by rfl

/-- One-bit recurrence for `dyadicLower (b :: bs)`. -/
@[simp, grind =]
lemma dyadicLower_cons (b : Bool) (bs : List Bool) :
    dyadicLower (b :: bs) = ((if b then (1 : ℝ) else 0) + dyadicLower bs) / 2 := by rfl

/-- Upper endpoint `dyadicLower bs + (1 / 2) ^ bs.length` of the dyadic interval for `bs`. -/
def dyadicUpper (bs : List Bool) : ℝ := dyadicLower bs + (1 / 2 : ℝ) ^ bs.length

/-- Definitional unfolding of `dyadicUpper`. -/
lemma dyadicUpper_def (bs : List Bool) :
    dyadicUpper bs = dyadicLower bs + (1 / 2 : ℝ) ^ bs.length := by rfl

/-- `dyadicUpper []` equals `1`. -/
@[simp, grind =]
lemma dyadicUpper_nil : dyadicUpper [] = 1 := by simp [dyadicUpper_def]

private lemma dyadicUpper_cons (b : Bool) (bs : List Bool) :
    dyadicUpper (b :: bs) = ((if b then (1 : ℝ) else 0) + dyadicUpper bs) / 2 := by
  rw [dyadicUpper_def, dyadicUpper_def, dyadicLower_cons, List.length_cons, pow_succ]; ring

/-- Half-open dyadic interval `[dyadicLower bs, dyadicUpper bs)` in `[0, 1)` for `bs`. -/
def dyadicInterval (bs : List Bool) : Set ℝ := Set.Ico (dyadicLower bs) (dyadicUpper bs)

/-- Definitional unfolding of `dyadicInterval`. -/
lemma dyadicInterval_def (bs : List Bool) :
    dyadicInterval bs = Set.Ico (dyadicLower bs) (dyadicUpper bs) := by rfl

/-- `dyadicLower bs` is always nonnegative. -/
theorem dyadicLower_nonneg (bs : List Bool) : 0 ≤ dyadicLower bs := by
  induction bs with
  | nil => simp
  | cons b bs ih => rw [dyadicLower_cons]; cases b <;> simp <;> linarith

/-- Every dyadic interval has strictly positive width `dyadicLower bs < dyadicUpper bs`. -/
theorem dyadicLower_lt_dyadicUpper (bs : List Bool) : dyadicLower bs < dyadicUpper bs := by
  rw [dyadicUpper_def]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ bs.length by positivity]

/-- `dyadicUpper bs` is at most `1`. -/
theorem dyadicUpper_le_one (bs : List Bool) : dyadicUpper bs ≤ 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih => rw [dyadicUpper_cons]; cases b <;> simp <;> linarith

/-- Every dyadic interval is contained in `[0, 1)`. -/
theorem dyadicInterval_subset_Ico_zero_one (bs : List Bool) : dyadicInterval bs ⊆ Set.Ico 0 1 :=
  Set.Ico_subset_Ico (dyadicLower_nonneg bs) (dyadicUpper_le_one bs)

private lemma dyadicLower_append (bs₁ bs₂ : List Bool) :
    dyadicLower (bs₁ ++ bs₂) = dyadicLower bs₁ + (1 / 2 : ℝ) ^ bs₁.length * dyadicLower bs₂ := by
  induction bs₁ with
  | nil => simp
  | cons b bs₁ ih =>
    simp only [List.cons_append, dyadicLower_cons, List.length_cons, pow_succ, ih]; ring

/-- Extending a bitstring refines its dyadic interval:
`dyadicInterval (bs₁ ++ bs₂) ⊆ dyadicInterval bs₁`. -/
theorem dyadicInterval_append_subset (bs₁ bs₂ : List Bool) :
    dyadicInterval (bs₁ ++ bs₂) ⊆ dyadicInterval bs₁ := by
  rw [dyadicInterval_def, dyadicInterval_def]
  refine Set.Ico_subset_Ico ?_ ?_
  · rw [dyadicLower_append]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (dyadicLower_nonneg bs₂))
  · have hup : dyadicUpper (bs₁ ++ bs₂) =
        dyadicLower bs₁ + (1 / 2 : ℝ) ^ bs₁.length * dyadicUpper bs₂ := by
      rw [dyadicUpper_def (bs₁ ++ bs₂), dyadicUpper_def bs₂, dyadicLower_append,
        List.length_append, pow_add]; ring
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ bs₁.length := by positivity
    have h2 : dyadicUpper bs₂ ≤ 1 := dyadicUpper_le_one bs₂
    rw [hup, dyadicUpper_def bs₁]; nlinarith

/-- Equal-length distinct bitstrings encode pairwise disjoint dyadic intervals. -/
theorem disjoint_dyadicInterval_of_ne {bs₁ bs₂ : List Bool} (hlen : bs₁.length = bs₂.length)
    (hne : bs₁ ≠ bs₂) : Disjoint (dyadicInterval bs₁) (dyadicInterval bs₂) := by
  induction bs₁ generalizing bs₂ with
  | nil => cases bs₂ with | nil => exact absurd rfl hne | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      rw [Set.disjoint_left]; intro x hx₁ hx₂
      rw [dyadicInterval_def, Set.mem_Ico, dyadicLower_cons, dyadicUpper_cons] at hx₁ hx₂
      by_cases hb : b₁ = b₂
      · subst hb
        have hdisj := Set.disjoint_left.mp
          (ih (Nat.succ.inj hlen) fun h ↦ hne (congrArg (List.cons b₁) h))
        exact hdisj (a := 2 * x - if b₁ then 1 else 0)
          (by rw [dyadicInterval_def, Set.mem_Ico]; exact ⟨by linarith, by linarith⟩)
          (by rw [dyadicInterval_def, Set.mem_Ico]; exact ⟨by linarith, by linarith⟩)
      · cases b₁ <;> cases b₂
        · exact hb rfl
        · have := dyadicUpper_le_one t₁; have := dyadicLower_nonneg t₂; simp at hx₁ hx₂; linarith
        · have := dyadicLower_nonneg t₁; have := dyadicUpper_le_one t₂; simp at hx₁ hx₂; linarith
        · exact hb rfl

/-- Worked arithmetic-coding interval for the 5-bit sequence `10111`:
`dyadicInterval [true, false, true, true, true] = [23 / 32, 3 / 4) = [0.71875, 0.75)`. -/
theorem dyadicInterval_example_10111 :
    dyadicInterval [true, false, true, true, true] = Set.Ico (23 / 32) (3 / 4) := by
  rw [dyadicInterval_def, dyadicUpper_def]; norm_num

/-- Cumulative probability interval `[prefixMass P j, prefixMass P (j + 1))` assigned to token
`j : Fin N` by `P : PMF (Fin N)` in arithmetic coding. -/
def tokenInterval {N : ℕ} (P : PMF (Fin N)) (j : Fin N) : Set ℝ :=
  Set.Ico (prefixMass P j.1) (prefixMass P (j.1 + 1))

/-- Definitional unfolding of `tokenInterval`. -/
lemma tokenInterval_def {N : ℕ} (P : PMF (Fin N)) (j : Fin N) :
    tokenInterval P j = Set.Ico (prefixMass P j.1) (prefixMass P (j.1 + 1)) := by rfl

/-- Distinct tokens have disjoint cumulative probability intervals. -/
theorem disjoint_tokenInterval {N : ℕ} (P : PMF (Fin N)) {j k : Fin N} (hjk : j ≠ k) :
    Disjoint (tokenInterval P j) (tokenInterval P k) := by
  rw [Set.disjoint_left]; intro x hj hk; rw [tokenInterval_def, Set.mem_Ico] at hj hk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt <;>
    linarith [monotone_prefixMass P (Nat.succ_le_of_lt ‹_›)]

/-- Because `dyadicInterval bs` is nonempty and cumulative token intervals are pairwise disjoint,
at most one token interval can contain a given message dyadic interval. -/
theorem eq_of_dyadicInterval_subset_tokenInterval {N : ℕ} {P : PMF (Fin N)} {bs : List Bool}
    {j k : Fin N} (hj : dyadicInterval bs ⊆ tokenInterval P j)
    (hk : dyadicInterval bs ⊆ tokenInterval P k) : j = k := by
  by_contra hne
  have hmem : dyadicLower bs ∈ dyadicInterval bs := by
    rw [dyadicInterval_def, Set.mem_Ico]; exact ⟨le_rfl, dyadicLower_lt_dyadicUpper bs⟩
  exact Set.disjoint_left.mp (disjoint_tokenInterval P hne) (hj hmem) (hk hmem)

/-- A uniform distribution over 4 positive-probability tokens has base-2 Shannon entropy `2`. -/
theorem pmfShannonEntropyBase_two_uniform_fin_four {P : PMF (Fin 4)} (h : P.support = Set.univ) :
    pmfShannonEntropyBase 2 (uniformOnSupport P) = 2 := by
  rw [pmfShannonEntropyBase_def, pmfShannonEntropyReal_uniformOnSupport,
    supportCard_eq_card_of_support_univ h, Fintype.card_fin]
  have hlog4 : Real.log (4 : ℕ) = 2 * Real.log 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  rw [hlog4]; field_simp [(Real.log_pos one_lt_two).ne']

end ArithmeticCodingIntervals

section TokenizationAndPrefixPrompting

private def subwordPiece : Fin 6 → List Char
  | 0 => ['T', 'h', 'i', 's', ' '] | 1 => ['m', 'o', 'u', 'n', 't'] | 2 => ['a', 'i', 'n']
  | 3 => ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'] | 4 => [' ', 'i', 's', ' ']
  | 5 => ['h', 'i', 'g', 'h', '.']

private def detokChars : List (Fin 6) → List Char
  | [] => [] | i :: xs => subwordPiece i ++ detokChars xs

private def tokChars : List Char → List (Fin 6)
  | 'T' :: 'h' :: 'i' :: 's' :: ' ' :: cs => 0 :: tokChars cs
  | 'm' :: 'o' :: 'u' :: 'n' :: 't' :: 'a' :: 'i' :: 'n' :: cs => 3 :: tokChars cs
  | 'm' :: 'o' :: 'u' :: 'n' :: 't' :: cs => 1 :: tokChars cs
  | 'a' :: 'i' :: 'n' :: cs => 2 :: tokChars cs
  | ' ' :: 'i' :: 's' :: ' ' :: cs => 4 :: tokChars cs
  | 'h' :: 'i' :: 'g' :: 'h' :: '.' :: cs => 5 :: tokChars cs
  | _ => []

private lemma detokChars_tokChars : ∀ s : List (Fin 6),
    detokChars (tokChars (detokChars s)) = detokChars s
  | [] => rfl
  | i :: rest => by
    fin_cases i
    · exact congrArg (subwordPiece 0 ++ ·) (detokChars_tokChars rest)
    · cases rest with
      | nil => rfl
      | cons j rest' =>
        fin_cases j; exacts [
          congrArg (subwordPiece 1 ++ ·) (detokChars_tokChars (0 :: rest')),
          congrArg (subwordPiece 1 ++ ·) (detokChars_tokChars (1 :: rest')),
          congrArg (subwordPiece 3 ++ ·) (detokChars_tokChars rest'),
          congrArg (subwordPiece 1 ++ ·) (detokChars_tokChars (3 :: rest')),
          congrArg (subwordPiece 1 ++ ·) (detokChars_tokChars (4 :: rest')),
          congrArg (subwordPiece 1 ++ ·) (detokChars_tokChars (5 :: rest'))]
    · exact congrArg (subwordPiece 2 ++ ·) (detokChars_tokChars rest)
    · exact congrArg (subwordPiece 3 ++ ·) (detokChars_tokChars rest)
    · exact congrArg (subwordPiece 4 ++ ·) (detokChars_tokChars rest)
    · exact congrArg (subwordPiece 5 ++ ·) (detokChars_tokChars rest)
termination_by s => s.length

/-- Concrete subword-merge tokenization mismatch on `"This mountain is high."`: there exist a
detokenizer `detok : List (Fin 6) → String`, a greedy subword tokenizer
`tok : String → List (Fin 6)` that preserves every detokenized text
(`∀ s, detok (tok (detok s)) = detok s`), and distinct token sequences `xs ≠ ys` (splitting
`"mount" + "ain"` vs merged `"mountain"`) that both detokenize to `"This mountain is high."`
while re-tokenizing `detok xs` merges it into `ys ≠ xs`. -/
theorem exists_tokenizer_merge_mismatch :
    ∃ (detok : List (Fin 6) → String) (tok : String → List (Fin 6)) (xs ys : List (Fin 6)),
      (∀ s : List (Fin 6), detok (tok (detok s)) = detok s) ∧
      detok (tok "This mountain is high.") = "This mountain is high." ∧
      xs ≠ ys ∧
      detok xs = "This mountain is high." ∧
      detok ys = "This mountain is high." ∧
      tok (detok xs) = ys := by
  refine ⟨fun s ↦ String.ofList (detokChars s), fun str ↦ tokChars str.toList,
    [0, 1, 2, 4, 5], [0, 3, 4, 5], fun s ↦ ?_, by decide, by decide, by decide, by decide,
    by decide⟩
  simp [String.toList_ofList, detokChars_tokChars]

/-- **Prefix-prompted steganographic round-trip recovery**: if prepending a `B`-bit prefix `b` to
secret message `S` produces a token sequence `f T_p (b ++ S)` that survives detokenization and
re-tokenization without merge errors and is inverted by `g T_p`, then discarding the first `B`
decoded bits recovers `S` exactly. -/
theorem prefixPrompt_decode_eq {Prompt Text V : Type*}
    (f : Prompt → List Bool → List V) (g : Prompt → List V → List Bool)
    (detok : List V → Text) (tok : Text → List V)
    (T_p : Prompt) (b S : List Bool) (B : ℕ)
    (hdec : g T_p (f T_p (b ++ S)) = b ++ S)
    (hlen : b.length = B)
    (htok : tok (detok (f T_p (b ++ S))) = f T_p (b ++ S)) :
    (g T_p (tok (detok (f T_p (b ++ S))))).drop B = S := by
  rw [htok, hdec, ← hlen, List.drop_left]

private lemma four_sub_logb_ten_eq {L : ℝ} (hL : 0 < L) :
    4 - Real.logb 10 2 - Real.logb 10 L = -Real.logb 10 (L * 2 * (10 : ℝ) ^ (-4 : ℤ)) := by
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ (-4 : ℤ) := by positivity
  rw [Real.logb_mul (mul_pos hL zero_lt_two).ne' hpow_pos.ne', Real.logb_mul hL.ne' two_ne_zero,
    show (10 : ℝ) ^ (-4 : ℤ) = ((10 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]
  ring

private lemma tokenError_master_iff {B_len L : ℝ} (hL : 0 < L) (hL5 : L < 5000) :
    0 < 4 - Real.logb 10 2 - Real.logb 10 L ∧
      (1 - (10 : ℝ) ^ (-8 : ℤ) ≤ 1 - (L * 2 * (10 : ℝ) ^ (-4 : ℤ)) ^ ((2 : ℝ) ^ B_len) ↔
        3 - Real.logb 2 (4 - Real.logb 10 2 - Real.logb 10 L) ≤ B_len) := by
  set p : ℝ := L * 2 * (10 : ℝ) ^ (-4 : ℤ); set α : ℝ := 4 - Real.logb 10 2 - Real.logb 10 L
  have hp_eq : p = L / 5000 := by dsimp [p]; norm_num; ring
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have hα_eq : α = -Real.logb 10 p := four_sub_logb_ten_eq hL
  have hα_pos : 0 < α := by
    linarith [Real.logb_neg (by norm_num : (1 : ℝ) < 10) hp_pos (by rw [hp_eq]; linarith)]
  refine ⟨hα_pos, ?_⟩
  have hsub : (1 - (10 : ℝ) ^ (-8 : ℤ) ≤ 1 - p ^ ((2 : ℝ) ^ B_len)) ↔
      p ^ ((2 : ℝ) ^ B_len) ≤ (10 : ℝ) ^ (-8 : ℤ) := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlog10_rhs : Real.logb 10 ((10 : ℝ) ^ (-8 : ℤ)) = -8 := by
    rw [show (10 : ℝ) ^ (-8 : ℤ) = ((10 : ℝ) ^ (8 : ℕ))⁻¹ by norm_num, Real.logb_inv,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]; ring
  have hlog2_lhs : Real.logb 2 (8 / α) = 3 - Real.logb 2 α := by
    rw [Real.logb_div (by norm_num) hα_pos.ne', show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring
  rw [hsub, ← Real.logb_le_logb (by norm_num : (1 : ℝ) < 10) (Real.rpow_pos_of_pos hp_pos _)
      (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hp_pos, hlog10_rhs,
    show (2 : ℝ) ^ B_len * Real.logb 10 p = -((2 : ℝ) ^ B_len * α) by rw [hα_eq]; ring,
    neg_le_neg_iff, ← div_le_iff₀ hα_pos, ← Real.logb_le_logb one_lt_two
      (div_pos (by norm_num) hα_pos) (Real.rpow_pos_of_pos zero_lt_two B_len),
    hlog2_lhs, Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]

/-- If the $2^{B}$ retry success probability bound holds for positive prefix length `B_len > 0`
and message length `S_len > 0`, then `4 - log₁₀ 2 - log₁₀ S_len > 0` and `B_len` strictly exceeds
`3 - log₂ (4 - log₁₀ 2 - log₁₀ S_len)`. -/
theorem tokenError_prob_bound_imp_prefix_gt {B_len S_len : ℝ} (hB : 0 < B_len) (hS : 0 < S_len)
    (hprob : 1 - (10 : ℝ) ^ (-8 : ℤ) ≤
      1 - ((B_len + S_len) * 2 * (10 : ℝ) ^ (-4 : ℤ)) ^ ((2 : ℝ) ^ B_len)) :
    0 < 4 - Real.logb 10 2 - Real.logb 10 S_len ∧
      3 - Real.logb 2 (4 - Real.logb 10 2 - Real.logb 10 S_len) < B_len := by
  have hBS_lt : B_len + S_len < 5000 := by
    by_contra hge
    have hp_ge : 1 ≤ (B_len + S_len) * 2 * (10 : ℝ) ^ (-4 : ℤ) := by
      rw [mul_assoc, show (2 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) = 1 / 5000 by norm_num]
      linarith [not_lt.mp hge]
    have hrpow_ge := Real.one_le_rpow hp_ge (Real.rpow_pos_of_pos zero_lt_two B_len).le
    linarith [show (10 : ℝ) ^ (-8 : ℤ) < 1 by norm_num]
  obtain ⟨hα_BS_pos, hiff_BS⟩ := tokenError_master_iff (B_len := B_len) (add_pos hB hS) hBS_lt
  have hB_ge := hiff_BS.mp hprob
  have hα_lt : 4 - Real.logb 10 2 - Real.logb 10 (B_len + S_len) <
      4 - Real.logb 10 2 - Real.logb 10 S_len := by
    linarith [Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hS (lt_add_of_pos_left S_len hB)]
  exact ⟨hα_BS_pos.trans hα_lt,
    by linarith [Real.logb_lt_logb one_lt_two hα_BS_pos hα_lt]⟩

/-- Exact equivalence for the simplified failure-probability formula (neglecting `B_len` inside
`B_len + S_len`) when `0 < S_len < 5000`. -/
theorem tokenError_simplified_iff {B_len S_len : ℝ} (hS₀ : 0 < S_len) (hS₁ : S_len < 5000) :
    0 < 4 - Real.logb 10 2 - Real.logb 10 S_len ∧
      (1 - (10 : ℝ) ^ (-8 : ℤ) ≤ 1 - (S_len * 2 * (10 : ℝ) ^ (-4 : ℤ)) ^ ((2 : ℝ) ^ B_len) ↔
        3 - Real.logb 2 (4 - Real.logb 10 2 - Real.logb 10 S_len) ≤ B_len) :=
  tokenError_master_iff hS₀ hS₁

/-- Sufficient prefix-length condition guaranteeing the unapproximated $1 - 10^{-8}$ retry success
bound when `0 ≤ B_len`, `0 < S_len`, and `B_len + S_len < 5000`. -/
theorem tokenError_prob_bound_of_prefix_ge {B_len S_len : ℝ} (hB : 0 ≤ B_len) (hS : 0 < S_len)
    (hBS : B_len + S_len < 5000)
    (hge : 3 - Real.logb 2 (4 - Real.logb 10 2 - Real.logb 10 (B_len + S_len)) ≤ B_len) :
    1 - (10 : ℝ) ^ (-8 : ℤ) ≤
      1 - ((B_len + S_len) * 2 * (10 : ℝ) ^ (-4 : ℤ)) ^ ((2 : ℝ) ^ B_len) :=
  (tokenError_master_iff (add_pos_of_nonneg_of_pos hB hS) hBS).2.mpr hge

/-- Bitstring-carrier form of the retry success probability bound for nonempty bit sequences
`B S : List Bool`: if $1 - ((|B| + |S|) \cdot 2 \cdot 10^{-4})^{2^{|B|}} \ge 1 - 10^{-8}$, then
`0 < 4 - log₁₀ 2 - log₁₀ |S|` and `3 - log₂ (4 - log₁₀ 2 - log₁₀ |S|) < |B|`. -/
theorem tokenError_prob_bound_imp_list_length_gt {B S : List Bool}
    (hB : B ≠ []) (hS : S ≠ [])
    (hprob : 1 - (10 : ℝ) ^ (-8 : ℤ) ≤
      1 - (((B.length + S.length : ℕ) : ℝ) * 2 * (10 : ℝ) ^ (-4 : ℤ)) ^ (2 ^ B.length)) :
    0 < 4 - Real.logb 10 2 - Real.logb 10 S.length ∧
      3 - Real.logb 2 (4 - Real.logb 10 2 - Real.logb 10 S.length) < B.length := by
  refine tokenError_prob_bound_imp_prefix_gt
    (Nat.cast_pos.mpr (List.length_pos_iff.mpr hB))
    (Nat.cast_pos.mpr (List.length_pos_iff.mpr hS)) ?_
  rwa [← Real.rpow_natCast _ (2 ^ B.length), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast (2 : ℝ) B.length, Nat.cast_add] at hprob

end TokenizationAndPrefixPrompting

end Papers.arxiv_2410_04328

end
