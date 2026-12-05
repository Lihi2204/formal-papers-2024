module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v1),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_03451/README.md.
-/

public import Papers.arxiv_2411_03451.Minimax

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NRD Decomposition Theorem (§4.5)

Formalization of §4.5 (`thm:NRD-decomp` and monovariant `claim:mono`) of `arXiv:2411.03451v1`
(*Redundancy Is All You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan
Guruswami), proved under standard Lean axioms.

## Main declarations

- `exists_puncture_card_le_and_card_punctureCode_le` (§4.5, Theorem 4.13 / `thm:NRD-decomp`): for
  `d ≥ 1` and `λ ≥ 1`, there exists `I` of size `≤ 2 λ NRD(C) log_2(4m)` such that
  `|C_{≤ d}|_{Iᶜ}| ≤ m * 2^{3 d log_2^2(2m) / λ}`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03451

open Finset Real
open scoped BigOperators ENNReal NNReal

private lemma sum_pmf_toReal_one' {α : Type*} [Fintype α] (D : PMF α) :
    ∑ a : α, (D a).toReal = 1 := by
  have hsum : ∑ a : α, D a = 1 := by rw [← D.tsum_coe, tsum_fintype]
  rw [← ENNReal.toReal_sum (fun a _ ↦ D.apply_ne_top a), hsum, ENNReal.toReal_one]

section NRDDecomposition

private lemma sum_choose_le_pow_add_one_aux (m d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), m.choose i ≤ (m + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hchoose : m.choose (d + 1) ≤ m * m.choose d := by
      have h1 : m.choose (d + 1) ≤ m.choose (d + 1) * (d + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
      have h2 := Nat.choose_succ_right_eq m d
      have h3 : m.choose d * (m - d) ≤ m * m.choose d := by
        rw [Nat.mul_comm (m.choose d)]; exact Nat.mul_le_mul_right _ (Nat.sub_le m d)
      exact h1.trans (h2 ▸ h3)
    have hmem : m.choose d ≤ ∑ i ∈ Finset.range (d + 1), m.choose i :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self d))
    calc ∑ i ∈ Finset.range (d + 1), m.choose i + m.choose (d + 1)
      _ ≤ ∑ i ∈ Finset.range (d + 1), m.choose i + m * ∑ i ∈ Finset.range (d + 1), m.choose i :=
          Nat.add_le_add_left (hchoose.trans (Nat.mul_le_mul_left m hmem)) _
      _ = (m + 1) * ∑ i ∈ Finset.range (d + 1), m.choose i := by ring
      _ ≤ (m + 1) * (m + 1) ^ d := Nat.mul_le_mul_left (m + 1) ih

private lemma card_codeLe_le_pow {ι : Type*} [Fintype ι]
    (C : Finset (ι → Bool)) (d : ℕ) :
    #(codeLe C d) ≤ (Fintype.card ι + 1) ^ d := by
  classical
  let U : Finset (Finset ι) := (Finset.range (d + 1)).biUnion fun k ↦
    (Finset.univ : Finset ι).powersetCard k
  have hsub : (codeLe C d).image codewordSupp ⊆ U := fun s hs ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hs
    have hwt : #(codewordSupp c) ≤ d := by
      rw [codewordSupp_def, ← hammingWeight_def]; exact (mem_codeLe.mp hc).2
    exact mem_biUnion.mpr ⟨#(codewordSupp c), mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  have hinj : Function.Injective (codewordSupp (ι := ι)) := fun c₁ c₂ hEq ↦ by
    ext i; rw [Bool.eq_iff_iff, ← mem_codewordSupp, ← mem_codewordSupp, hEq]
  calc #(codeLe C d)
      = #((codeLe C d).image codewordSupp) := (card_image_of_injective _ hinj).symm
    _ ≤ #U := card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (d + 1), #((Finset.univ : Finset ι).powersetCard k) :=
        card_biUnion_le
    _ = ∑ k ∈ Finset.range (d + 1), (Fintype.card ι).choose k := by
        refine sum_congr rfl fun k _ ↦ by simp
    _ ≤ (Fintype.card ι + 1) ^ d := sum_choose_le_pow_add_one_aux (Fintype.card ι) d

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h16 : (2 : ℝ) ^ 4 < Real.exp 3 := by
    have hpow : (2.7182818283 : ℝ) ^ 3 < Real.exp 3 := by
      have hp := pow_lt_pow_left₀ he (by norm_num) (by norm_num : 3 ≠ 0)
      rwa [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * 1 = 3 by norm_num] at hp
    exact lt_trans (by norm_num) hpow
  have hlog := Real.log_lt_log (by positivity) h16
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma log_two_mul_add_two_lt_logb_sub_half {m : ℕ} (hm : 5 ≤ m) :
    Real.log (2 * (m : ℝ) + 2) < Real.logb 2 (4 * (m : ℝ)) - 1 / 2 := by
  have hm_real : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hle4m : 2 * (m : ℝ) + 2 ≤ 4 * (m : ℝ) := by linarith
  have hlog_le : Real.log (2 * (m : ℝ) + 2) ≤ Real.log (4 * (m : ℝ)) :=
    Real.log_le_log (by positivity) hle4m
  have hlog4m_ge4 : 4 ≤ Real.logb 2 (4 * (m : ℝ)) := by
    have h4 : (4 : ℝ) = Real.logb 2 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      simp
    conv_lhs => rw [h4]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)
  have hlogb_pos : 0 < Real.logb 2 (4 * (m : ℝ)) := by linarith
  have hmul : Real.log (4 * (m : ℝ)) = Real.log 2 * Real.logb 2 (4 * (m : ℝ)) := by
    rw [Real.logb]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hlt : Real.log (4 * (m : ℝ)) < (3 / 4 : ℝ) * Real.logb 2 (4 * (m : ℝ)) := by
    rw [hmul]; exact mul_lt_mul_of_pos_right log_two_lt_three_fourths hlogb_pos
  linarith

private lemma thetaEntropyBound_puncture_sdiff_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset (ι → Bool)) (I : Finset ι) (T : Finset (ι → Bool)) (d : ℕ) {θ : ℝ} (hθ : 1 ≤ θ) :
    thetaEntropyBound (punctureCode Iᶜ (codeLe C d \ T)) θ ≤ thetaEntropyBound C θ := by
  rw [thetaEntropyBound_def, thetaEntropyBound_def]
  have hnrd_le : (nrdCode (punctureCode Iᶜ (codeLe C d \ T)) : ℝ) ≤ (nrdCode C : ℝ) := by
    exact_mod_cast (nrdCode_punctureCode_le Iᶜ (codeLe C d \ T)).trans
      (nrdCode_mono (sdiff_subset.trans (codeLe_subset C d)))
  have hcard_le : (Fintype.card (Iᶜ : Finset ι) : ℝ) + 1 ≤ (Fintype.card ι : ℝ) + 1 := by
    rw [Fintype.card_coe]
    have : #Iᶜ ≤ Fintype.card ι := card_le_univ Iᶜ
    exact_mod_cast Nat.add_le_add_right this 1
  have hlog_le : Real.logb 2 ((Fintype.card (Iᶜ : Finset ι) : ℝ) + 1) ≤
      Real.logb 2 ((Fintype.card ι : ℝ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcard_le
  have hlog3θ_nn : 0 ≤ Real.logb 2 (3 * θ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hcoeff_nn : 0 ≤ 3 * Real.logb 2 (3 * θ) / θ := by positivity
  have hcard_ic_nn : (0 : ℝ) ≤ Fintype.card ↥(Iᶜ) := Nat.cast_nonneg _
  have hlog_nn : 0 ≤ Real.logb 2 ((Fintype.card ↥(Iᶜ) : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hnrd_le hcoeff_nn) hlog_le hlog_nn
    (mul_nonneg hcoeff_nn (Nat.cast_nonneg _))

private lemma hammingWeight_punctureWord_eq_card_filter {ι : Type*}
    (S : Finset ι) (c : ι → Bool) :
    hammingWeight (punctureWord S c) = #(S.filter fun j ↦ c j = true) := by
  classical
  rw [hammingWeight_def]
  exact card_bij (fun x _ ↦ x.1) (fun x hx ↦ mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    fun j hj ↦ ⟨⟨j, (mem_filter.mp hj).1⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩

private lemma compl_insert_eq_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (i : ι) : (insert i I)ᶜ = Iᶜ.erase i := by
  ext j; simp [mem_compl, mem_erase]

private lemma hammingWeight_punctureWord_insert_of_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) {i : ι} (hi : i ∉ I) (c : ι → Bool) (hci : c i = true) :
    hammingWeight (punctureWord (insert i I)ᶜ c) + 1 = hammingWeight (punctureWord Iᶜ c) := by
  rw [hammingWeight_punctureWord_eq_card_filter, hammingWeight_punctureWord_eq_card_filter,
    compl_insert_eq_erase, filter_erase]
  exact card_erase_add_one (mem_filter.mpr ⟨mem_compl.mpr hi, hci⟩)

private lemma hammingWeight_punctureWord_insert_of_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (i : ι) (c : ι → Bool) (hci : c i = false) :
    hammingWeight (punctureWord (insert i I)ᶜ c) = hammingWeight (punctureWord Iᶜ c) := by
  rw [hammingWeight_punctureWord_eq_card_filter, hammingWeight_punctureWord_eq_card_filter,
    compl_insert_eq_erase]
  congr 1; ext j
  simp only [mem_filter, mem_erase]
  refine ⟨fun ⟨⟨hne, hj⟩, hc⟩ ↦ ⟨hj, hc⟩, fun ⟨hj, hc⟩ ↦ ⟨⟨fun hEq ↦ ?_, hj⟩, hc⟩⟩
  rw [hEq, hci] at hc; cases hc

private noncomputable def monoWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset (ι → Bool)) (d : ℕ) (I : Finset ι) (T : Finset (ι → Bool)) : ℝ :=
  ∑ c ∈ codeLe C d \ T, (2 : ℝ) ^ hammingWeight (punctureWord Iᶜ c)

private lemma monoWeight_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset (ι → Bool)) (d : ℕ) (I : Finset ι) (T : Finset (ι → Bool)) :
    0 ≤ monoWeight C d I T :=
  sum_nonneg fun _ _ ↦ by positivity

private lemma monoWeight_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset (ι → Bool)) (d : ℕ) {θ : ℝ} (hθ : 1 < θ) :
    ∀ (j : ℕ), j ≤ Fintype.card ι →
      ∃ (I : Finset ι) (T : Finset (ι → Bool)),
        #I ≤ j ∧ T ⊆ codeLe C d ∧
        (#(punctureCode Iᶜ T) : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ thetaEntropyBound C θ ∧
        monoWeight C d I T ≤ (1 - 1 / (2 * θ)) ^ j * monoWeight C d ∅ ∅
  | 0, _ => ⟨∅, ∅, by simp, empty_subset _, by
      have : punctureCode (∅ : Finset ι)ᶜ (∅ : Finset (ι → Bool)) = ∅ := by ext; simp
      simp [this], by simp⟩
  | j + 1, hj => by
    obtain ⟨I, T, hI_le, hT_sub, hT_card, hf_le⟩ :=
      monoWeight_step C d hθ j (Nat.le_of_succ_le hj)
    have hcoeff_nn : 0 ≤ 1 - 1 / (2 * θ) := by
      have h2θ : 2 < 2 * θ := by linarith
      have : 1 / (2 * θ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    by_cases hdone : (codeLe C d \ T) = ∅
    · refine ⟨I, T, by omega, hT_sub, hT_card.trans ?_, ?_⟩
      · have hpow_nn : 0 ≤ (2 : ℝ) ^ thetaEntropyBound C θ := Real.rpow_nonneg (by norm_num) _
        have hj_le : (j : ℝ) ≤ (j + 1 : ℕ) := by push_cast; linarith
        exact mul_le_mul_of_nonneg_right hj_le hpow_nn
      · have hm0 : monoWeight C d I T = 0 := by simp [monoWeight, hdone]
        rw [hm0]; exact mul_nonneg (pow_nonneg hcoeff_nn j.succ) (monoWeight_nonneg C d ∅ ∅)
    · have hIc_pos : 0 < #Iᶜ := by rw [card_compl]; omega
      have : Nonempty ↥(Iᶜ) := (card_pos.mp hIc_pos).coe_sort
      let C_rem := punctureCode Iᶜ (codeLe C d \ T)
      obtain ⟨S_rem, hS_sub, hS_card, Q, hQ⟩ :=
        exists_subset_card_le_exp_hasThetaCover C_rem (θ := θ) hθ.le
      let T' : Finset (ι → Bool) := T ∪ ((codeLe C d \ T).filter fun c ↦ punctureWord Iᶜ c ∈ S_rem)
      have hT'_sub : T' ⊆ codeLe C d :=
        union_subset hT_sub ((filter_subset _ _).trans sdiff_subset)
      have hS_bound : (#S_rem : ℝ) ≤ (2 : ℝ) ^ thetaEntropyBound C θ :=
        hS_card.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (thetaEntropyBound_puncture_sdiff_le C I T d hθ.le))
      have hmono_T' : monoWeight C d I T' ≤ monoWeight C d I T := by
        refine sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff Subset.rfl subset_union_left) ?_
        intro _ _ _; positivity
      have hexpect : ∑ i₀ : ↥(Iᶜ), (Q i₀).toReal * monoWeight C d (insert i₀.1 I) T' ≤
          (1 - 1 / (2 * θ)) * monoWeight C d I T' := by
        calc ∑ i₀ : ↥(Iᶜ), (Q i₀).toReal * monoWeight C d (insert i₀.1 I) T'
            = ∑ i₀ : ↥(Iᶜ), ∑ c ∈ codeLe C d \ T',
                (Q i₀).toReal * (2 : ℝ) ^ hammingWeight (punctureWord (insert i₀.1 I)ᶜ c) := by
              refine sum_congr rfl fun i₀ _ ↦ by rw [monoWeight, Finset.mul_sum]
          _ = ∑ c ∈ codeLe C d \ T', ∑ i₀ : ↥(Iᶜ),
                (Q i₀).toReal * (2 : ℝ) ^ hammingWeight (punctureWord (insert i₀.1 I)ᶜ c) :=
              sum_comm
          _ ≤ ∑ c ∈ codeLe C d \ T',
                (1 - 1 / (2 * θ)) * (2 : ℝ) ^ hammingWeight (punctureWord Iᶜ c) := by
              refine sum_le_sum fun c hc ↦ ?_
              have hc_mem := mem_sdiff.mp hc
              have hc_not_T : c ∉ T := fun hT ↦ hc_mem.2 (mem_union_left _ hT)
              have hc_sdiff : c ∈ codeLe C d \ T := mem_sdiff.mpr ⟨hc_mem.1, hc_not_T⟩
              have hc_not_S : punctureWord Iᶜ c ∉ S_rem := fun hm ↦
                hc_mem.2 (mem_union_right _ (mem_filter.mpr ⟨hc_sdiff, hm⟩))
              have hc_rem : punctureWord Iᶜ c ∈ C_rem \ S_rem :=
                mem_sdiff.mpr ⟨mem_punctureCode.mpr ⟨c, hc_sdiff, rfl⟩, hc_not_S⟩
              have hQc := hQ (punctureWord Iᶜ c) hc_rem
              have hsum_term : ∑ i₀ : ↥(Iᶜ), (Q i₀).toReal *
                    (2 : ℝ) ^ hammingWeight (punctureWord (insert i₀.1 I)ᶜ c) =
                  (2 : ℝ) ^ hammingWeight (punctureWord Iᶜ c) *
                    (1 - (1 / 2 : ℝ) * ∑ i₀ : ↥(Iᶜ), if c i₀.1 then (Q i₀).toReal else 0) := by
                have hQ1 := sum_pmf_toReal_one' Q
                have hexp : ∑ i₀ : ↥(Iᶜ), (Q i₀).toReal *
                      (if c i₀.1 then (1 / 2 : ℝ) else 1) =
                    1 - (1 / 2 : ℝ) * ∑ i₀ : ↥(Iᶜ), if c i₀.1 then (Q i₀).toReal else 0 := by
                  have hid : ∀ i₀ : ↥(Iᶜ), (Q i₀).toReal * (if c i₀.1 then (1 / 2 : ℝ) else 1) =
                      (Q i₀).toReal - (1 / 2 : ℝ) * (if c i₀.1 then (Q i₀).toReal else 0) :=
                    fun i₀ ↦ by
                      cases hci : c i₀.1
                      · simp
                      · simp; ring
                  simp_rw [hid, sum_sub_distrib, ← Finset.mul_sum, hQ1]
                rw [← hexp, Finset.mul_sum]
                refine sum_congr rfl fun i₀ _ ↦ ?_
                have hi₀I : i₀.1 ∉ I := mem_compl.mp i₀.2
                cases hci : c i₀.1
                · rw [hammingWeight_punctureWord_insert_of_false I i₀.1 c hci]
                  simp; ring
                · have hw := hammingWeight_punctureWord_insert_of_true I hi₀I c hci
                  have hpow : (2 : ℝ) ^ hammingWeight (punctureWord Iᶜ c) =
                      2 * (2 : ℝ) ^ hammingWeight (punctureWord (insert i₀.1 I)ᶜ c) := by
                    rw [← hw, pow_succ']
                  rw [hpow]; simp; ring
              rw [hsum_term, mul_comm (1 - 1 / (2 * θ))]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hhalf : 1 / (2 * θ) ≤
                  (1 / 2 : ℝ) * ∑ i₀ : ↥(Iᶜ), if c i₀.1 then (Q i₀).toReal else 0 := by
                calc 1 / (2 * θ) = (1 / 2 : ℝ) * θ⁻¹ := by ring
                  _ ≤ (1 / 2 : ℝ) * ∑ i₀ : ↥(Iᶜ), if c i₀.1 then (Q i₀).toReal else 0 :=
                      mul_le_mul_of_nonneg_left hQc (by norm_num)
              linarith
          _ = (1 - 1 / (2 * θ)) * monoWeight C d I T' := by rw [monoWeight, Finset.mul_sum]
      have hex_i₀ : ∃ i₀ : ↥(Iᶜ),
          monoWeight C d (insert i₀.1 I) T' ≤ (1 - 1 / (2 * θ)) * monoWeight C d I T' := by
        by_contra hall
        push Not at hall
        obtain ⟨i₁, hi₁⟩ := Q.support_nonempty
        have hi₁_pos : 0 < (Q i₁).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff Q i₁).mp hi₁) (Q.apply_ne_top i₁)
        have hlt_sum : (1 - 1 / (2 * θ)) * monoWeight C d I T' <
            ∑ i₀ : ↥(Iᶜ), (Q i₀).toReal * monoWeight C d (insert i₀.1 I) T' := by
          have hlhs : (1 - 1 / (2 * θ)) * monoWeight C d I T' =
              ∑ i₀ : ↥(Iᶜ), (Q i₀).toReal * ((1 - 1 / (2 * θ)) * monoWeight C d I T') := by
            rw [← Finset.sum_mul, sum_pmf_toReal_one', one_mul]
          rw [hlhs]
          refine Finset.sum_lt_sum (fun i₀ _ ↦ mul_le_mul_of_nonneg_left (hall i₀).le
            ENNReal.toReal_nonneg) ⟨i₁, mem_univ i₁, mul_lt_mul_of_pos_left (hall i₁) hi₁_pos⟩
        linarith
      obtain ⟨i₀, hi₀_mono⟩ := hex_i₀
      let I' := insert i₀.1 I
      have hi₀_not : i₀.1 ∉ I := mem_compl.mp i₀.2
      have hI'_card : #I' ≤ j + 1 := by rw [card_insert_of_notMem hi₀_not]; omega
      have hI'c_sub : I'ᶜ ⊆ Iᶜ := compl_subset_compl.mpr (subset_insert _ _)
      let proj : (↥(Iᶜ) → Bool) → (↥(I'ᶜ) → Bool) := fun u k ↦ u ⟨k.1, hI'c_sub k.2⟩
      have hT'_punct_sub : punctureCode I'ᶜ T' ⊆
          (punctureCode Iᶜ T).image proj ∪ S_rem.image proj := fun u hu ↦ by
        obtain ⟨c, hcT', rfl⟩ := mem_punctureCode.mp hu
        have hproj : punctureWord I'ᶜ c = proj (punctureWord Iᶜ c) := rfl
        rw [hproj]
        rcases mem_union.mp hcT' with hcT | hcF
        · exact mem_union_left _ (mem_image.mpr ⟨_, mem_punctureCode.mpr ⟨c, hcT, rfl⟩, rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨_, (mem_filter.mp hcF).2, rfl⟩)
      have hT'_card : (#(punctureCode I'ᶜ T') : ℝ) ≤
          ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ thetaEntropyBound C θ := by
        have hnat : #(punctureCode I'ᶜ T') ≤ #(punctureCode Iᶜ T) + #S_rem :=
          (card_le_card hT'_punct_sub).trans
            ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        calc (#(punctureCode I'ᶜ T') : ℝ)
            ≤ (#(punctureCode Iᶜ T) : ℝ) + (#S_rem : ℝ) := by exact_mod_cast hnat
          _ ≤ (j : ℝ) * (2 : ℝ) ^ thetaEntropyBound C θ + (2 : ℝ) ^ thetaEntropyBound C θ :=
              add_le_add hT_card hS_bound
          _ = ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ thetaEntropyBound C θ := by push_cast; ring
      refine ⟨I', T', hI'_card, hT'_sub, hT'_card, ?_⟩
      calc monoWeight C d I' T'
          ≤ (1 - 1 / (2 * θ)) * monoWeight C d I T' := hi₀_mono
        _ ≤ (1 - 1 / (2 * θ)) * monoWeight C d I T :=
            mul_le_mul_of_nonneg_left hmono_T' hcoeff_nn
        _ ≤ (1 - 1 / (2 * θ)) * ((1 - 1 / (2 * θ)) ^ j * monoWeight C d ∅ ∅) :=
            mul_le_mul_of_nonneg_left hf_le hcoeff_nn
        _ = (1 - 1 / (2 * θ)) ^ (j + 1) * monoWeight C d ∅ ∅ := by rw [pow_succ']; ring

/-- Theorem 4.13 (`thm:NRD-decomp`): for any code `C : Finset (ι → Bool)` on
`m = Fintype.card ι ≥ 1` coordinates, `d ≥ 1`, and `λ ≥ 1`, there exists `I ⊆ Finset.univ` with
`|I| ≤ 2 * λ * NRD(C) * log_2(4m)` such that `|C_{≤ d}|_{Iᶜ}| ≤ m * 2^{3 * d * log_2^2(2m) / λ}`. -/
theorem exists_puncture_card_le_and_card_punctureCode_le {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (C : Finset (ι → Bool)) {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ I : Finset ι, (#I : ℝ) ≤ 2 * lam * (nrdCode C : ℝ) * Real.logb 2 (4 * (Fintype.card ι : ℝ)) ∧
      (#(punctureCode Iᶜ (codeLe C d)) : ℝ) ≤
        (Fintype.card ι : ℝ) *
          (2 : ℝ) ^ (3 * (d : ℝ) * (Real.logb 2 (2 * (Fintype.card ι : ℝ))) ^ 2 / lam) := by
  let m : ℕ := Fintype.card ι
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
  have hd_real : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlog2m_ge1 : 1 ≤ Real.logb 2 (2 * (m : ℝ)) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)
  have hlog4m_ge2 : 2 ≤ Real.logb 2 (4 * (m : ℝ)) := by
    have h4 : (2 : ℝ) = Real.logb 2 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; simp
    conv_lhs => rw [h4]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)
  by_cases hcase1 : lam * (nrdCode C : ℝ) ≤ (d : ℝ)
  · refine ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity, ?_⟩
    have hle_orSpan : #(punctureCode (∅ : Finset ι)ᶜ (codeLe C d)) ≤ (m + 1) ^ nrdCode C :=
      (card_punctureCode_le _ _).trans
        ((card_le_card ((codeLe_subset C d).trans (subset_orSpan C))).trans (card_orSpan_le_pow C))
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have hexp_le : (nrdCode C : ℝ) * Real.logb 2 ((m : ℝ) + 1) ≤
        3 * (d : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam := by
      have hnrd_le : (nrdCode C : ℝ) ≤ (d : ℝ) / lam :=
        (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hlogm1 : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 (2 * (m : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hm1_le
      have hsq : Real.logb 2 (2 * (m : ℝ)) ≤ (Real.logb 2 (2 * (m : ℝ))) ^ 2 := by nlinarith
      calc (nrdCode C : ℝ) * Real.logb 2 ((m : ℝ) + 1)
          ≤ ((d : ℝ) / lam) * Real.logb 2 (2 * (m : ℝ)) :=
            mul_le_mul hnrd_le hlogm1 (Real.logb_nonneg (by norm_num) (by linarith)) (by positivity)
        _ ≤ ((d : ℝ) / lam) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ 3 * (((d : ℝ) / lam) * (Real.logb 2 (2 * (m : ℝ))) ^ 2) :=
            le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = 3 * (d : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam := by ring
    calc (#(punctureCode (∅ : Finset ι)ᶜ (codeLe C d)) : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) ^ nrdCode C := by exact_mod_cast hle_orSpan
      _ = ((m : ℝ) + 1) ^ (nrdCode C : ℝ) := by push_cast; rw [Real.rpow_natCast]
      _ = ((2 : ℝ) ^ Real.logb 2 ((m : ℝ) + 1)) ^ (nrdCode C : ℝ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      _ = (2 : ℝ) ^ ((nrdCode C : ℝ) * Real.logb 2 ((m : ℝ) + 1)) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ (3 * (d : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ ≤ (m : ℝ) * (2 : ℝ) ^ (3 * (d : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) hm_real
  · push Not at hcase1
    by_cases hcase2 : (m : ℝ) ≤ 2 * lam * (nrdCode C : ℝ) * Real.logb 2 (4 * (m : ℝ))
    · refine ⟨Finset.univ, (card_univ (α := ι)).symm ▸ hcase2, ?_⟩
      have hcard1 : #(punctureCode (Finset.univ : Finset ι)ᶜ (codeLe C d)) ≤ 1 := by
        have hcomp : (Finset.univ : Finset ι)ᶜ = ∅ := compl_univ
        have h1 : #(punctureCode (Finset.univ : Finset ι)ᶜ (codeLe C d)) ≤
            Fintype.card (↥((Finset.univ : Finset ι)ᶜ) → Bool) := card_le_univ _
        simpa [hcomp] using h1
      calc (#(punctureCode (Finset.univ : Finset ι)ᶜ (codeLe C d)) : ℝ)
          ≤ 1 := by exact_mod_cast hcard1
        _ ≤ (m : ℝ) * 1 := by linarith
        _ ≤ (m : ℝ) * (2 : ℝ) ^ (3 * (d : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow (by norm_num) (by positivity))
              (by linarith)
    · push Not at hcase2
      have hnrd_pos : 1 ≤ nrdCode C := by
        by_contra h0
        have hn0 : nrdCode C = 0 := by omega
        rw [hn0, Nat.cast_zero, mul_zero] at hcase1
        linarith
      have hnrd_real : (1 : ℝ) ≤ nrdCode C := Nat.one_le_cast.mpr hnrd_pos
      have hm_ge5 : 5 ≤ m := by
        have h4lt : (4 : ℝ) < m := calc
          (4 : ℝ) = 2 * 1 * 1 * 2 := by norm_num
          _ ≤ 2 * lam * (nrdCode C : ℝ) * Real.logb 2 (4 * (m : ℝ)) := by gcongr
          _ < (m : ℝ) := hcase2
        exact_mod_cast (by
          have : (4 : ℕ) < m := by exact_mod_cast h4lt
          omega : 5 ≤ m)
      let θ : ℝ := lam * (nrdCode C : ℝ) / (d : ℝ)
      have hθ : 1 < θ := (one_lt_div (by linarith)).mpr hcase1
      let B : ℝ := 2 * lam * (nrdCode C : ℝ) * Real.logb 2 (4 * (m : ℝ))
      let t_max : ℕ := Nat.floor B
      have hB_nn : 0 ≤ B := by positivity
      have ht_le_B : (t_max : ℝ) ≤ B := Nat.floor_le hB_nn
      have ht_lt_m : t_max < m := by
        have : (t_max : ℝ) < (m : ℝ) := ht_le_B.trans_lt hcase2
        exact_mod_cast this
      obtain ⟨I, T, hI_le, hT_sub, hT_card, hf_le⟩ :=
        monoWeight_step C d hθ t_max ht_lt_m.le
      have hf0_bound : monoWeight C d ∅ ∅ ≤ Real.exp ((d : ℝ) * Real.log (2 * (m : ℝ) + 2)) := by
        have hempty : (∅ : Finset ι)ᶜ = Finset.univ := compl_empty
        have hsum_le : monoWeight C d ∅ ∅ ≤ #(codeLe C d) * (2 : ℝ) ^ d := by
          rw [monoWeight, sdiff_empty]
          calc ∑ c ∈ codeLe C d, (2 : ℝ) ^ hammingWeight (punctureWord (∅ : Finset ι)ᶜ c)
              ≤ ∑ _c ∈ codeLe C d, (2 : ℝ) ^ d := sum_le_sum fun c hc ↦ by
                have hwt : hammingWeight (punctureWord (∅ : Finset ι)ᶜ c) ≤ d := by
                  have hinj : hammingWeight (punctureWord (∅ : Finset ι)ᶜ c) = hammingWeight c := by
                    rw [hempty, hammingWeight_def, hammingWeight_def]
                    exact card_bij (fun x _ ↦ x.1)
                      (fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                      (fun _ _ _ _ h ↦ Subtype.ext h)
                      fun i hi ↦ ⟨⟨i, mem_univ _⟩,
                        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
                  rw [hinj]; exact (mem_codeLe.mp hc).2
                exact pow_le_pow_right₀ (by norm_num) hwt
            _ = #(codeLe C d) * (2 : ℝ) ^ d := by rw [sum_const, nsmul_eq_mul]
        have hcard_le : (#(codeLe C d) : ℝ) ≤ ((m : ℝ) + 1) ^ d := by
          exact_mod_cast card_codeLe_le_pow C d
        calc monoWeight C d ∅ ∅
            ≤ ((m : ℝ) + 1) ^ d * (2 : ℝ) ^ d :=
              hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
          _ = (2 * (m : ℝ) + 2) ^ d := by rw [← mul_pow]; ring_nf
          _ = (Real.exp (Real.log (2 * (m : ℝ) + 2))) ^ d := by
              rw [Real.exp_log (by positivity)]
          _ = Real.exp ((d : ℝ) * Real.log (2 * (m : ℝ) + 2)) := by
              rw [← Real.exp_nat_mul]
      have ht_gt_pred : (2 * Real.logb 2 (4 * (m : ℝ)) - 1) * lam * (nrdCode C : ℝ) <
          (t_max : ℝ) := by
        have h1 : B < (t_max : ℝ) + 1 := Nat.lt_floor_add_one B
        have h2 : 1 ≤ lam * (nrdCode C : ℝ) := one_le_mul_of_one_le_of_one_le hlam hnrd_real
        dsimp only [B] at h1; linarith
      have hexp_decay : (1 - 1 / (2 * θ)) ^ t_max ≤ Real.exp (-(t_max : ℝ) / (2 * θ)) := by
        have h0 : 0 ≤ 1 - 1 / (2 * θ) := by
          have : 1 / (2 * θ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        have h1 : 1 - 1 / (2 * θ) ≤ Real.exp (-(1 / (2 * θ))) := by
          linarith [Real.add_one_le_exp (-(1 / (2 * θ)))]
        calc (1 - 1 / (2 * θ)) ^ t_max
            ≤ (Real.exp (-(1 / (2 * θ)))) ^ t_max := pow_le_pow_left₀ h0 h1 t_max
          _ = Real.exp (-(t_max : ℝ) / (2 * θ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hf_lt1 : monoWeight C d I T < 1 := by
        have hneg : (d : ℝ) * Real.log (2 * (m : ℝ) + 2) - (t_max : ℝ) / (2 * θ) < 0 := by
          have hdiv_eq :
              ((2 * Real.logb 2 (4 * (m : ℝ)) - 1) * lam * (nrdCode C : ℝ)) / (2 * θ) =
                (d : ℝ) * (Real.logb 2 (4 * (m : ℝ)) - 1 / 2) := by
            dsimp only [θ]; field_simp [show lam ≠ 0 by linarith, show (nrdCode C : ℝ) ≠ 0 by
              linarith, show (d : ℝ) ≠ 0 by linarith]
          have hdiv_lt : (d : ℝ) * (Real.logb 2 (4 * (m : ℝ)) - 1 / 2) < (t_max : ℝ) / (2 * θ) :=
            hdiv_eq ▸ div_lt_div_of_pos_right ht_gt_pred (by linarith)
          have hlog_lt := log_two_mul_add_two_lt_logb_sub_half hm_ge5
          nlinarith [mul_lt_mul_of_pos_left hlog_lt (show (0 : ℝ) < d by linarith)]
        have hprod : Real.exp (-(t_max : ℝ) / (2 * θ)) *
              Real.exp ((d : ℝ) * Real.log (2 * (m : ℝ) + 2)) < 1 := by
          rw [← Real.exp_add, Real.exp_lt_one_iff, neg_div]; linarith
        exact hf_le.trans_lt ((mul_le_mul hexp_decay hf0_bound (monoWeight_nonneg C d ∅ ∅)
          (Real.exp_nonneg _)).trans_lt hprod)
      have hT_eq : T = codeLe C d := by
        refine Subset.antisymm hT_sub fun c hc ↦ ?_
        by_contra hc_not
        have hterm : 1 ≤ monoWeight C d I T := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ hammingWeight (punctureWord Iᶜ c) :=
            one_le_pow₀ (by norm_num)
          rw [monoWeight]
          exact h1.trans (single_le_sum
            (f := fun x ↦ (2 : ℝ) ^ hammingWeight (punctureWord Iᶜ x))
            (fun _ _ ↦ pow_nonneg (by norm_num) _) (mem_sdiff.mpr ⟨hc, hc_not⟩))
        linarith
      have hθ_lt_2m : 3 * θ ≤ 2 * (m : ℝ) := by
        have h3lam : 3 * lam * (nrdCode C : ℝ) * Real.logb 2 (4 * (m : ℝ)) ≤
            (3 / 2 : ℝ) * (m : ℝ) := by linarith
        have h3θ : 3 * θ ≤ 3 * lam * (nrdCode C : ℝ) := by
          dsimp only [θ]
          rw [show 3 * (lam * (nrdCode C : ℝ) / (d : ℝ)) =
            (3 * lam * (nrdCode C : ℝ)) / (d : ℝ) by ring]
          exact div_le_self (by positivity) hd_real
        have hdiv : 3 * lam * (nrdCode C : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) / 2 := by
          calc 3 * lam * (nrdCode C : ℝ)
              = (3 * lam * (nrdCode C : ℝ) * Real.logb 2 (4 * (m : ℝ))) /
                  Real.logb 2 (4 * (m : ℝ)) := by
                field_simp [show Real.logb 2 (4 * (m : ℝ)) ≠ 0 by linarith]
            _ ≤ ((3 / 2 : ℝ) * (m : ℝ)) / 2 :=
                div_le_div₀ (by positivity) h3lam (by linarith) hlog4m_ge2
        linarith
      have hexp_le : thetaEntropyBound C θ ≤
          3 * (d : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam := by
        rw [thetaEntropyBound_def]
        have hm1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
        have hlog1 : Real.logb 2 (3 * θ) ≤ Real.logb 2 (2 * (m : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hθ_lt_2m
        have hlog2 : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 (2 * (m : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hm1
        have hlog3θ_nn : 0 ≤ Real.logb 2 (3 * θ) := Real.logb_nonneg (by norm_num) (by linarith)
        have hlogm1_nn : 0 ≤ Real.logb 2 ((m : ℝ) + 1) :=
          Real.logb_nonneg (by norm_num) (by linarith)
        have hinv_eq : 3 / θ * (nrdCode C : ℝ) = 3 * (d : ℝ) / lam := by
          dsimp only [θ]; field_simp [show lam ≠ 0 by linarith,
            show (nrdCode C : ℝ) ≠ 0 by linarith, show (d : ℝ) ≠ 0 by linarith]
        calc 3 * Real.logb 2 (3 * θ) / θ * (nrdCode C : ℝ) * Real.logb 2 ((m : ℝ) + 1)
            = (3 / θ * (nrdCode C : ℝ)) * Real.logb 2 (3 * θ) * Real.logb 2 ((m : ℝ) + 1) := by
              ring
          _ = (3 * (d : ℝ) / lam) * Real.logb 2 (3 * θ) * Real.logb 2 ((m : ℝ) + 1) := by
              rw [hinv_eq]
          _ ≤ (3 * (d : ℝ) / lam) * Real.logb 2 (2 * (m : ℝ)) * Real.logb 2 (2 * (m : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog1 (by positivity)) hlog2 hlogm1_nn
                (by positivity)
          _ = 3 * (d : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam := by ring
      refine ⟨I, (Nat.cast_le.mpr hI_le).trans ht_le_B, ?_⟩
      calc (#(punctureCode Iᶜ (codeLe C d)) : ℝ)
          = (#(punctureCode Iᶜ T) : ℝ) := by rw [hT_eq]
        _ ≤ (t_max : ℝ) * (2 : ℝ) ^ thetaEntropyBound C θ := hT_card
        _ ≤ (m : ℝ) * (2 : ℝ) ^ (3 * (d : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam) := by
            have hpow_le : (2 : ℝ) ^ thetaEntropyBound C θ ≤
                (2 : ℝ) ^ (3 * (d : ℝ) * (Real.logb 2 (2 * (m : ℝ))) ^ 2 / lam) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
            have ht_le_m : (t_max : ℝ) ≤ (m : ℝ) := by exact_mod_cast ht_lt_m.le
            exact mul_le_mul ht_le_m hpow_le (Real.rpow_nonneg (by norm_num) _) (by positivity)

end NRDDecomposition

end Papers.arxiv_2411_03451
