module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, H. Vincent Poor, Iickho Song,
   Wenyi Zhang, "A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent
   Fidelity Criteria", arXiv:2405.11818 (v2), https://arxiv.org/abs/2405.11818. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11818.CodingLemmas

import PaperLib.InformationTheory.RateDistortion.Coding
import PaperLib.InformationTheory.RateDistortion.SideInfoConverse
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Lossless Label Assembly and Optimal Coding Theorem (`arXiv:2405.11818v2`)

Lossless label compression, code assembly (Lemma 5), and Theorem 1 (optimal variable-length
coding under subsource-dependent fidelity criteria) from Sections III-A, IV-B, and Appendices C–D
of Jiakun Liu, H. Vincent Poor, Iickho Song, and Wenyi Zhang, *"A Rate-Distortion Analysis for
Composite Sources Under Subsource-Dependent Fidelity Criteria"* (`arXiv:2405.11818v2`).

## Main declarations

- Lossless label compression and code assembly (Lemma 5):
  `exists_lossless_code_rate`, `exists_assembled_vlc_of_labelBasedCode`.
- **Theorem 1**:
  `general_direct_coding` (direct part with strict asymptotic max-length rate bound
  `\eqref{e:results.theorems.rate}` and achievability), `general_converse_coding` (converse part).

## Source correspondence

- `\label{lem:sketches.ctc.assemble}` (Lemma 5):
  `exists_lossless_code_rate`, `exists_assembled_vlc_of_labelBasedCode`.
- `\label{thm:results.theorems.general}` (Theorem 1, Appendix D `\label{s:genproof}`):
  `general_direct_coding`, `general_converse_coding`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section Lemma5Assemble

variable {S X Xhat U : Type*}

private def natToBitsL : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, m => decide (m % 2 = 1) :: natToBitsL k (m / 2)

private lemma natToBitsL_length : ∀ (k m : ℕ), (natToBitsL k m).length = k
  | 0, _ => rfl
  | k + 1, m => by simp [natToBitsL, natToBitsL_length k (m / 2)]

private def bitsToNatL : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNatL bs

private lemma bitsToNatL_natToBitsL : ∀ (k m : ℕ), bitsToNatL (natToBitsL k m) = m % 2 ^ k
  | 0, m => by simp [natToBitsL, bitsToNatL, Nat.mod_one]
  | k + 1, m => by
    rw [natToBitsL, bitsToNatL, bitsToNatL_natToBitsL k (m / 2)]
    have hmod_bit : (if decide (m % 2 = 1) = true then 1 else 0) = m % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hmod_bit, pow_succ', Nat.mod_mul]

private lemma bitsToNatL_natToBitsL_of_lt {k m : ℕ} (hm : m < 2 ^ k) :
    bitsToNatL (natToBitsL k m) = m := by
  rw [bitsToNatL_natToBitsL, Nat.mod_eq_of_lt hm]

/-- Universal lossless variable-length source coding theorem (typical-set encoding):
for any finite-alphabet `pU : PMF U`, there exists a `U`-lossless variable-length code `cL`
such that `Pr[|cL.encode(U^n)| ≤ n R_L] → 1` for every `R_L > H_2(pU)`. -/
theorem exists_lossless_code_rate [Fintype U] (pU : PMF U) :
    ∃ cL : VariableLengthCode U U,
      IsLossless cL ∧
      ∀ R_L : ℝ, pmfEntropyBase 2 pU < R_L →
        Tendsto (fun n : ℕ ↦
          piProb pU n fun us ↦ ((cL.encode (List.ofFn us)).length : ℝ) ≤ (n : ℝ) * R_L)
          atTop (nhds 1) := by
  classical
  set H : ℝ := pmfEntropyBase 2 pU
  have hH_nn : 0 ≤ H := pmfEntropyBase_nonneg 2 pU
  let εₙ : ℕ → ℝ := fun n ↦ 1 / Real.sqrt (Real.sqrt ((n : ℝ) + 1))
  have hεₙ_pos : ∀ n : ℕ, 0 < εₙ n := fun n ↦ by dsimp only [εₙ]; positivity
  have hεₙ_tendsto : Tendsto εₙ atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt ((n : ℝ) + 1))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp h1)
    exact (tendsto_inv_atTop_zero.comp h2).congr fun n ↦ (one_div _).symm
  let T : ∀ n : ℕ, Finset (Fin n → U) := fun n ↦
    Finset.univ.filter fun w ↦
      (2 : ℝ) ^ (-((n : ℝ) * (H + εₙ n))) ≤ (PMF.pi (fun _ : Fin n ↦ pU) w).toReal
  have hT_card : ∀ n : ℕ, ((T n).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (H + εₙ n)) := by
    intro n
    have hsum_le : ∑ w ∈ T n, (2 : ℝ) ^ (-((n : ℝ) * (H + εₙ n))) ≤
        ∑ w ∈ T n, (PMF.pi (fun _ : Fin n ↦ pU) w).toReal :=
      Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2
    have hle1 : ∑ w ∈ T n, (PMF.pi (fun _ : Fin n ↦ pU) w).toReal ≤ 1 := by
      rw [← (PMF.pi (fun _ : Fin n ↦ pU)).sum_toReal_eq_one]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * (H + εₙ n)) := Real.rpow_pos_of_pos (by norm_num) _
    have hmul : ((T n).card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (H + εₙ n))) ≤ 1 := hsum_le.trans hle1
    have hinv : (2 : ℝ) ^ (-((n : ℝ) * (H + εₙ n))) =
        ((2 : ℝ) ^ ((n : ℝ) * (H + εₙ n)))⁻¹ := Real.rpow_neg (by norm_num) _
    rw [hinv, ← div_eq_mul_inv, div_le_one hpow_pos] at hmul
    exact hmul
  let eT : ∀ n : ℕ, ↥(T n) ≃ Fin (T n).card := fun n ↦ (T n).equivFin
  let eAll : ∀ n : ℕ, (Fin n → U) ≃ Fin (Fintype.card (Fin n → U)) := fun n ↦ Fintype.equivFin _
  let kT : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) * (H + εₙ n))
  let kAll : ℕ → ℕ := fun n ↦ Nat.clog 2 (Fintype.card (Fin n → U))
  let enc : List U → List Bool := fun us ↦
    let n := us.length
    let w : Fin n → U := fun i ↦ us[i.1]
    if hw : w ∈ T n then
      eliasGamma n.succPNat ++ [false] ++ natToBitsL (kT n) (eT n ⟨w, hw⟩).1
    else
      eliasGamma n.succPNat ++ [true] ++ natToBitsL (kAll n) (eAll n w).1
  let dec : List Bool → List U := fun bs ↦
    match eliasGammaDecode bs with
    | none => []
    | some (nPlusOne, rest) =>
      let n : ℕ := (nPlusOne : ℕ) - 1
      match rest with
      | [] => []
      | false :: payload =>
        let idx := bitsToNatL payload
        if hidx : idx < (T n).card then
          List.ofFn ((eT n).symm ⟨idx, hidx⟩).1
        else []
      | true :: payload =>
        let idx := bitsToNatL payload
        if hidx : idx < Fintype.card (Fin n → U) then
          List.ofFn ((eAll n).symm ⟨idx, hidx⟩)
        else []
  have hdec_enc : ∀ us : List U, dec (enc us) = us := by
    intro us
    set n := us.length
    let w : Fin n → U := fun i ↦ us[i.1]
    have hw_ofFn : List.ofFn w = us := by
      apply List.ext_getElem <;> simp [w, n]
    have hsucc : (n.succPNat : ℕ) - 1 = n := by simp
    dsimp only [enc]
    by_cases hw : w ∈ T n
    · rw [dite_eq_left hw]
      dsimp only [dec]
      rw [List.append_assoc, eliasGammaDecode_eliasGamma_append]
      simp only [List.singleton_append]
      have hcard_le : (T n).card ≤ 2 ^ kT n := by
        have h1 := hT_card n
        have h2 : (2 : ℝ) ^ ((n : ℝ) * (H + εₙ n)) ≤ (2 : ℝ) ^ (kT n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        have h3 : ((T n).card : ℝ) ≤ ((2 ^ kT n : ℕ) : ℝ) := by
          simpa [Real.rpow_natCast] using h1.trans h2
        exact_mod_cast h3
      have hlt : (eT n ⟨w, hw⟩).1 < 2 ^ kT n := lt_of_lt_of_le (eT n ⟨w, hw⟩).2 hcard_le
      have hbits : bitsToNatL (natToBitsL (kT n) (eT n ⟨w, hw⟩).1) = (eT n ⟨w, hw⟩).1 :=
        bitsToNatL_natToBitsL_of_lt hlt
      have hidx : bitsToNatL (natToBitsL (kT n) (eT n ⟨w, hw⟩).1) < (T n).card := by
        rw [hbits]; exact (eT n ⟨w, hw⟩).2
      have hstep : ∀ (m : ℕ) (hm : m = n),
          (if h : bitsToNatL (natToBitsL (kT n) (eT n ⟨w, hw⟩).1) < (T m).card then
            List.ofFn ((eT m).symm ⟨bitsToNatL (natToBitsL (kT n) (eT n ⟨w, hw⟩).1), h⟩).1
          else []) = us := by
        intro m hm; subst hm
        rw [dite_eq_left hidx]
        have hfin : (⟨bitsToNatL (natToBitsL (kT n) (eT n ⟨w, hw⟩).1), hidx⟩ : Fin (T n).card) =
            eT n ⟨w, hw⟩ := Fin.ext hbits
        rw [hfin, Equiv.symm_apply_apply, hw_ofFn]
      exact hstep ((n.succPNat : ℕ) - 1) hsucc
    · rw [dite_eq_right hw]
      dsimp only [dec]
      rw [List.append_assoc, eliasGammaDecode_eliasGamma_append]
      simp only [List.singleton_append]
      have hcard_le : Fintype.card (Fin n → U) ≤ 2 ^ kAll n :=
        Nat.le_pow_clog (by omega) _
      have hlt : (eAll n w).1 < 2 ^ kAll n := lt_of_lt_of_le (eAll n w).2 hcard_le
      have hbits : bitsToNatL (natToBitsL (kAll n) (eAll n w).1) = (eAll n w).1 :=
        bitsToNatL_natToBitsL_of_lt hlt
      have hidx : bitsToNatL (natToBitsL (kAll n) (eAll n w).1) < Fintype.card (Fin n → U) := by
        rw [hbits]; exact (eAll n w).2
      have hstep : ∀ (m : ℕ) (hm : m = n),
          (if h : bitsToNatL (natToBitsL (kAll n) (eAll n w).1) < Fintype.card (Fin m → U) then
            List.ofFn ((eAll m).symm ⟨bitsToNatL (natToBitsL (kAll n) (eAll n w).1), h⟩)
          else []) = us := by
        intro m hm; subst hm
        rw [dite_eq_left hidx]
        have hfin : (⟨bitsToNatL (natToBitsL (kAll n) (eAll n w).1), hidx⟩ :
            Fin (Fintype.card (Fin n → U))) = eAll n w := Fin.ext hbits
        rw [hfin, Equiv.symm_apply_apply, hw_ofFn]
      exact hstep ((n.succPNat : ℕ) - 1) hsucc
  let cL : VariableLengthCode U U :=
    { encode := enc, decode := dec, length_eq := fun us ↦ by rw [hdec_enc us] }
  refine ⟨cL, hdec_enc, fun R_L hRL ↦ ?_⟩
  have htyp_lim : Tendsto (fun n : ℕ ↦ piProb pU n fun w ↦ w ∈ T n) atTop (nhds 1) := by
    let g : U → ℝ := fun u ↦ if pU u = 0 then 0 else -Real.logb 2 (pU u).toReal
    have hg_mean : ∑ u : U, (pU u).toReal * g u = H := by
      dsimp only [g, H]
      rw [pmfEntropyBase_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu0 : pU u = 0
      · simp [hu0]
      · simp only [hu0, ↓reduceIte, Real.logb, Real.negMulLog_def, Nat.cast_ofNat]
        ring
    let v : ℝ := ∑ u : U, (pU u).toReal * (g u - H) ^ 2
    have hcent : ∑ u : U, (pU u).toReal * (g u - H) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hg_mean, pU.sum_toReal_eq_one, one_mul,
        sub_self]
    have hlo : ∀ᶠ n : ℕ in atTop,
        1 - v / ((n : ℝ) * (εₙ n) ^ 2) ≤ piProb pU n fun w ↦ w ∈ T n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hfail_le : piProb pU n (fun w ↦ w ∉ T n) ≤ v / ((n : ℝ) * (εₙ n) ^ 2) := by
        rw [piProb_eq_sum]
        have hvar := sum_pi_centered_sq n pU hcent
        have hpt : ∀ w : Fin n → U,
            (if w ∉ T n then (PMF.pi (fun _ : Fin n ↦ pU) w).toReal else 0) *
                ((n : ℝ) * εₙ n) ^ 2 ≤
              (PMF.pi (fun _ : Fin n ↦ pU) w).toReal * (∑ i : Fin n, (g (w i) - H)) ^ 2 := by
          intro w
          by_cases hnot : w ∉ T n
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hnot)]
            rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := PMF.pi (fun _ : Fin n ↦ pU) w)) with
              h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · have hall_pos : ∀ i : Fin n, pU (w i) ≠ 0 := by
                intro i hi
                have hprod0 : PMF.pi (fun _ : Fin n ↦ pU) w = 0 := by
                  rw [PMF.pi_apply]
                  exact Finset.prod_eq_zero (Finset.mem_univ i) hi
                rw [hprod0, ENNReal.toReal_zero] at hpos
                exact lt_irrefl 0 hpos
              have hlt : (PMF.pi (fun _ : Fin n ↦ pU) w).toReal <
                  (2 : ℝ) ^ (-((n : ℝ) * (H + εₙ n))) := by
                simpa [T] using hnot
              have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have hlog_lt := Real.log_lt_log hpos hlt
              rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_lt
              have hsum_g : ∑ i : Fin n, g (w i) =
                  -Real.log (PMF.pi (fun _ : Fin n ↦ pU) w).toReal / Real.log 2 := by
                rw [PMF.pi_apply, ENNReal.toReal_prod,
                  Real.log_prod fun i _ ↦ (ENNReal.toReal_pos (hall_pos i) (pU.apply_ne_top _)).ne',
                  ← Finset.sum_neg_distrib, Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [g, hall_pos i, Real.logb, neg_div]
              have hgt_sum : (n : ℝ) * (H + εₙ n) < ∑ i : Fin n, g (w i) := by
                rw [hsum_g, lt_div_iff₀ hlog2]
                linarith
              have hdiff : (n : ℝ) * εₙ n < ∑ i : Fin n, (g (w i) - H) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                linarith
              have hsq : ((n : ℝ) * εₙ n) ^ 2 ≤ (∑ i : Fin n, (g (w i) - H)) ^ 2 := by
                have hne_pos : 0 < (n : ℝ) * εₙ n := mul_pos hn_pos (hεₙ_pos n)
                nlinarith
              exact mul_le_mul_of_nonneg_left hsq hpos.le
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), zero_mul]
            exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
        have hsum := (Finset.sum_le_sum fun w _ ↦ hpt w).trans_eq hvar
        rw [← Finset.sum_mul] at hsum
        rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos (hεₙ_pos n)))]
        nlinarith
      have h1 := one_sub_piProb pU n (fun w ↦ w ∈ T n)
      linarith
    have hden_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (εₙ n) ^ 2) atTop atTop := by
      have hsqrt_eq : ∀ n : ℕ, 1 ≤ n →
          Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) * (εₙ n) ^ 2 := by
        intro n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsq : (εₙ n) ^ 2 = 1 / Real.sqrt ((n : ℝ) + 1) := by
          dsimp only [εₙ]
          rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
        rw [hsq, mul_one_div]
        have hle2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hsq2 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
          have h1 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hle2
          have h2 : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
            Real.sqrt_mul (by norm_num) _
          have h3 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
          nlinarith [Real.sqrt_nonneg (n : ℝ)]
        have hdiv : (n : ℝ) / (2 * Real.sqrt (n : ℝ)) ≤ (n : ℝ) / Real.sqrt ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_left hn_pos.le (Real.sqrt_pos.mpr (by linarith)) hsq2
        have heq : (n : ℝ) / (2 * Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) / 2 := by
          have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          field_simp [hs_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
        linarith
      have hhalf : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / 2) atTop atTop := by
        simpa [div_eq_mul_inv] using
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
            (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      exact tendsto_atTop_mono' atTop
        ((eventually_ge_atTop 1).mono fun n hn ↦ hsqrt_eq n hn) hhalf
    have hlim : Tendsto (fun n : ℕ ↦ 1 - v / ((n : ℝ) * (εₙ n) ^ 2)) atTop (nhds 1) := by
      have ht : Tendsto (fun n : ℕ ↦ v / ((n : ℝ) * (εₙ n) ^ 2)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := v)).mul (tendsto_inv_atTop_zero.comp hden_lim)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlo
      (Eventually.of_forall fun n ↦ piProb_le_one pU n _)
  have hrate_ev : ∀ᶠ n : ℕ in atTop,
      ∀ w ∈ T n, ((cL.encode (List.ofFn w)).length : ℝ) ≤ (n : ℝ) * R_L := by
    have hgap : 0 < R_L - H := sub_pos.mpr hRL
    have hlim_ov : Tendsto (fun n : ℕ ↦
        (3 + 2 * Real.logb 2 ((n : ℝ) + 1)) / (n : ℝ) + εₙ n) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ 2 * (Real.logb 2 ((n : ℝ) + 1) / (n : ℝ)))
          atTop (nhds 0) := by
        have hlog := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        have hlog' : Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) + 1) / ((n : ℝ) + 1))
            atTop (nhds 0) := hlog.congr fun n ↦ by simp
        have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
          rw [add_zero] at hinv
          exact hinv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            field_simp [hn_pos.ne'])
        have hprod := (hlog'.mul hrat).const_mul 2
        rw [mul_one, mul_zero] at hprod
        exact hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by linarith)])
      have hsum := (h1.add h2).add hεₙ_tendsto
      rw [add_zero, add_zero] at hsum
      exact hsum.congr fun n ↦ by ring
    filter_upwards [eventually_ge_atTop 1, hlim_ov.eventually (Iic_mem_nhds hgap)] with n hn hov
    intro w hw
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlen_enc : (cL.encode (List.ofFn w)).length =
        (eliasGamma n.succPNat).length + 1 + kT n := by
      change (enc (List.ofFn w)).length = _
      dsimp only [enc]
      have hlen_ofFn : (List.ofFn w).length = n := List.length_ofFn
      have hcast : ∀ (m : ℕ) (hm : m = n) (f : Fin m → U),
          (∀ i : Fin m, f i = w ⟨i.1, hm ▸ i.2⟩) →
          (if hf : f ∈ T m then
            eliasGamma m.succPNat ++ [false] ++ natToBitsL (kT m) (eT m ⟨f, hf⟩).1
          else
            eliasGamma m.succPNat ++ [true] ++ natToBitsL (kAll m) (eAll m f).1).length =
          (eliasGamma n.succPNat).length + 1 + kT n := by
        intro m hm f hf
        subst hm
        have hfw : f = w := funext hf
        subst hfw
        rw [dite_eq_left hw, List.length_append, List.length_append, List.length_singleton,
          natToBitsL_length]
      exact hcast (List.ofFn w).length hlen_ofFn _ fun i ↦ by simp
    rw [hlen_enc, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hgam : ((eliasGamma n.succPNat).length : ℝ) ≤ 1 + 2 * Real.logb 2 ((n : ℝ) + 1) := by
      have h := eliasGamma_length_le_logb n.succPNat
      simpa [Nat.succPNat] using h
    have hceil : (kT n : ℝ) ≤ (n : ℝ) * (H + εₙ n) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hn_pos.le (add_nonneg hH_nn (hεₙ_pos n).le))).le
    have hbound : (3 + 2 * Real.logb 2 ((n : ℝ) + 1)) + (n : ℝ) * εₙ n ≤ (n : ℝ) * (R_L - H) := by
      have hmul := mul_le_mul_of_nonneg_left hov hn_pos.le
      rw [mul_add, mul_div_cancel₀ _ hn_pos.ne'] at hmul
      exact hmul
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htyp_lim tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ piProb_le_one pU n _)
  filter_upwards [hrate_ev] with n hn
  exact piProb_mono pU n fun w hw ↦ hn w hw

/-- Asymptotic vanishing of `(1 + 2 * log₂(n * c + 1)) / n` for `c > 0`. -/
lemma tendsto_logb_div_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (1 + 2 * Real.logb 2 ((n : ℝ) * c + 1)) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ 2 * (Real.logb 2 ((n : ℝ) * c + 1) / (n : ℝ)))
      atTop (nhds 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * c + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
    have hlog := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp hlin
    have hlog' : Tendsto (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) * c + 1) / ((n : ℝ) * c + 1))
        atTop (nhds 0) := hlog.congr fun n ↦ by simp
    have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) * c + 1) / (n : ℝ)) atTop (nhds c) := by
      have hinv : Tendsto (fun n : ℕ ↦ c + 1 / (n : ℝ)) atTop (nhds (c + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at hinv
      exact hinv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        field_simp [hn_pos.ne'])
    have hprod := (hlog'.mul hrat).const_mul 2
    rw [zero_mul, mul_zero] at hprod
    exact hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      field_simp [hn_pos.ne', (show (n : ℝ) * c + 1 ≠ 0 by positivity)])
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by ring

/-- Code assembly: given an `(X, Xhat, U)`-label-based code `(f₁, φ₁)` and `R₁ ∈ ℝ` with
`Pr[|f₁(X^n, U^n)| ≤ n R₁] → 1` (which automatically implies `0 ≤ R₁`), there exist an
`(X, Xhat)`-variable-length code `(f₂, φ₂)` and a label decoder `ψ : List Bool → List U` such that:
1. for every `R₂ > R₁ + H(c(X))`, `Pr[|f₂(X^n)| ≤ n R₂] → 1`; and
2. for every `xs : List X`, `ψ(f₂(xs)) = xs.map cls` and
   `φ₂(f₂(xs)) = φ₁(f₁(xs, xs.map cls), xs.map cls)`. -/
theorem exists_assembled_vlc_of_labelBasedCode [Fintype S] [Fintype X] [Fintype U]
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pSX : PMF (S × X)) (cls : X → U) (c₁ : LabelBasedCode X Xhat U)
    {R₁ : ℝ}
    (hrate₁ : Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦
        ((c₁.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R₁)
      atTop (nhds 1)) :
    ∃ (c₂ : VariableLengthCode X Xhat) (ψ : List Bool → List U),
      (∀ R₂ : ℝ, R₁ + (bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure).toReal < R₂ →
        Tendsto (fun n : ℕ ↦
          piProb pSX n fun z ↦ ((c₂.encode (List.ofFn fun i ↦ (z i).2)).length : ℝ) ≤ (n : ℝ) * R₂)
          atTop (nhds 1)) ∧
      (∀ xs : List X,
        ψ (c₂.encode xs) = xs.map cls ∧
        c₂.decode (c₂.encode xs) = c₁.decode (c₁.encodePair xs (xs.map cls)) (xs.map cls)) := by
  classical
  let pU : PMF U := pSX.map (cls ∘ Prod.snd)
  have hH_eq : (bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure).toReal = pmfEntropyBase 2 pU := by
    have hcls0 : Measurable cls := fun A _ ↦ (A.preimage cls).toFinite.measurableSet
    have hcls : Measurable (cls ∘ Prod.snd : S × X → U) := hcls0.comp measurable_snd
    have hmap : pSX.toMeasure.map (cls ∘ Prod.snd) = pU.toMeasure :=
      PMF.toMeasure_map (cls ∘ Prod.snd) pSX hcls
    have hpmf : (pSX.toMeasure.map (cls ∘ Prod.snd)).toPMF = pU := by
      ext u
      rw [Measure.toPMF_apply, hmap, PMF.toMeasure_apply_singleton _ u (measurableSet_singleton u)]
    rw [bitEntropyRV_eq_pmfEntropyBase, hpmf,
      ENNReal.toReal_ofReal (pmfEntropyBase_nonneg 2 pU)]
  obtain ⟨cL, hcL_loss, hcL_rate⟩ := exists_lossless_code_rate pU
  let enc₂ : List X → List Bool := fun xs ↦
    let us := xs.map cls
    eliasTag (cL.encode us) ++ c₁.encodePair xs us
  let dec₂ : List Bool → List Xhat := fun bs ↦
    match eliasUntag bs with
    | none => []
    | some (bL, b1) => c₁.decode b1 (cL.decode bL)
  let ψ : List Bool → List U := fun bs ↦
    match eliasUntag bs with
    | none => []
    | some (bL, _) => cL.decode bL
  have hspec : ∀ xs : List X,
      ψ (enc₂ xs) = xs.map cls ∧
      dec₂ (enc₂ xs) = c₁.decode (c₁.encodePair xs (xs.map cls)) (xs.map cls) := by
    intro xs
    dsimp only [enc₂, dec₂, ψ]
    rw [eliasUntag_eliasTag_append]
    dsimp only
    rw [hcL_loss (xs.map cls)]
    exact ⟨rfl, rfl⟩
  let c₂ : VariableLengthCode X Xhat :=
    { encode := enc₂
      decode := dec₂
      length_eq := fun xs ↦ by
        rw [(hspec xs).2]
        exact c₁.decode_encodePair_length (by simp) }
  refine ⟨c₂, ψ, fun R₂ hR₂ ↦ ?_, hspec⟩
  rw [hH_eq] at hR₂
  let δ : ℝ := (R₂ - (R₁ + pmfEntropyBase 2 pU)) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let R_L : ℝ := pmfEntropyBase 2 pU + δ
  have hRL_gt : pmfEntropyBase 2 pU < R_L := by dsimp [R_L]; linarith
  have hlabel_prob : Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦
        ((cL.encode (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R_L)
      atTop (nhds 1) := by
    have heq : ∀ n : ℕ,
        piProb pSX n (fun z ↦
          ((cL.encode (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R_L) =
        piProb pU n (fun us ↦ ((cL.encode (List.ofFn us)).length : ℝ) ≤ (n : ℝ) * R_L) := by
      intro n
      rw [piProb_eq_sum, piProb_eq_sum]
      have hpush : ∀ us : Fin n → U,
          (PMF.pi (fun _ : Fin n ↦ pU) us).toReal =
            ∑ z : Fin n → S × X,
              if (fun i ↦ cls (z i).2) = us
              then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0 := by
        intro us
        have hprod : (PMF.pi (fun _ : Fin n ↦ pU) us).toReal =
            ∏ i : Fin n, ∑ p : S × X, if cls p.2 = us i then (pSX p).toReal else 0 := by
          rw [PMF.pi_apply, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          dsimp only [pU]
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun p _ ↦ by
              split_ifs; exacts [pSX.apply_ne_top p, ENNReal.zero_ne_top])]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases h : cls p.2 = us i
          · simp [h]
          · have hne : us i ≠ cls p.2 := Ne.symm h
            simp [h, hne]
        rw [hprod, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : (fun i ↦ cls (z i).2) = us
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz), PMF.pi_apply, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi : cls (z i).2 = us i := congrFun hz i
          simp [hi]
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)]
          have hex : ∃ i : Fin n, cls (z i).2 ≠ us i := by
            by_contra hall; push Not at hall; exact hz (funext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      trans (∑ us : Fin n → U, ∑ z : Fin n → S × X,
        if (fun i ↦ cls (z i).2) = us ∧
            ((cL.encode (List.ofFn us)).length : ℝ) ≤ (n : ℝ) * R_L
        then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_eq_single (fun i ↦ cls (z i).2)]
        · simp
        · intro us _ hus; simp [Ne.symm hus]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · refine Finset.sum_congr rfl fun us _ ↦ ?_
        by_cases hle : ((cL.encode (List.ofFn us)).length : ℝ) ≤ (n : ℝ) * R_L
        · simp only [hle, and_true, ↓reduceIte, hpush us]
        · simp [hle]
    simp_rw [heq]
    exact hcL_rate R_L hRL_gt
  have hboth := tendsto_piProb_and pSX _ _ hrate₁ hlabel_prob
  have hRL_pos : 0 < R_L :=
    lt_of_le_of_lt (pmfEntropyBase_nonneg 2 pU) hRL_gt
  have hov_lim := tendsto_logb_div_nat hRL_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hboth tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
  filter_upwards [eventually_ge_atTop 1, hov_lim.eventually (Iic_mem_nhds hδ)] with n hn hov
  refine piProb_mono pSX n fun z ⟨h1, hL⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmap_eq : (List.ofFn fun i ↦ (z i).2).map cls = List.ofFn fun i ↦ cls (z i).2 := by
    rw [List.map_ofFn]; rfl
  have hlen : ((c₂.encode (List.ofFn fun i ↦ (z i).2)).length : ℝ) =
      ((eliasTag (cL.encode (List.ofFn fun i ↦ cls (z i).2))).length : ℝ) +
        ((c₁.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) := by
    change ((enc₂ (List.ofFn fun i ↦ (z i).2)).length : ℝ) = _
    dsimp only [enc₂]
    rw [hmap_eq, List.length_append, Nat.cast_add]
  rw [hlen]
  have htag := eliasTag_length_le_logb (cL.encode (List.ofFn fun i ↦ cls (z i).2))
  have hlog_le : Real.logb 2 (((cL.encode (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) + 1) ≤
      Real.logb 2 ((n : ℝ) * R_L + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hov_mul : 1 + 2 * Real.logb 2 ((n : ℝ) * R_L + 1) ≤ (n : ℝ) * δ := by
    have h := mul_le_mul_of_nonneg_left hov hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at h
  have hR_sum : R₁ + R_L + δ ≤ R₂ := by dsimp [R_L, δ]; linarith
  nlinarith

end Lemma5Assemble

section Theorem1General

variable {S X Xhat Λ : Type*}

/-- Direct coding theorem for optimal variable-length codes: for every real rate $R > R^*(D)$,
there exists an
$(X, \hat{X})$-variable-length code $c$ achieving $(R, D)$ for $(S, X) \sim p_{SX}$ and
$\{(d_\lambda, \mathcal{S}_\lambda)\}_{\lambda \in \Lambda}$, whose normalized maximum codeword
length is eventually bounded above and satisfies the strict uniform max-length rate bound
$\limsup_{n \to \infty} n^{-1} \max_{\boldsymbol{x} \in \mathcal{X}^n}
|c.\mathrm{encode}(\boldsymbol{x})| < R$ (`\eqref{e:results.theorems.rate}`). -/
theorem general_direct_coding [Fintype S] [Fintype X] [Finite Xhat] [Nonempty Xhat]
    [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (R : ℝ) (hR : optRD pSX.toMeasure d S_sub D < ENNReal.ofReal R) :
    ∃ c : VariableLengthCode X Xhat,
      AchievesVLC pSX d S_sub R D c ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (maxCodeLength c.encode n : ℝ) / (n : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦ (maxCodeLength c.encode n : ℝ) / (n : ℝ)) atTop < R := by
  classical
  let _ : Fintype Xhat := Fintype.ofFinite Xhat
  have hR_pos : 0 < R := by
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hR
    exact not_lt_bot hR
  rw [optRD_toMeasure_eq_sideInfoRD] at hR
  obtain ⟨R', M, f_blk, φ_blk, hR'_lt, hM_bounds, hblk_dist⟩ :=
    sideInfoRD_direct pSX (shiftedDistortion d S_sub D) D R hR
  let xhat₀ : Xhat := Classical.arbitrary Xhat
  let enc : List X → List Bool := fun xs ↦
    if hn : 0 < xs.length then
      eliasGamma (Nat.toPNat xs.length hn) ++
        natToBitsL (Nat.ceil ((xs.length : ℝ) * R'))
          (f_blk xs.length (fun i : Fin xs.length ↦ xs[i.1])).1
    else []
  let dec : List Bool → List Xhat := fun bs ↦
    match eliasGammaDecode bs with
    | none => []
    | some (n_pnat, rest) =>
      let n := n_pnat.1
      let k := Nat.ceil ((n : ℝ) * R')
      if rest.length = k then
        let m_nat := bitsToNatL rest
        if hm : m_nat < M n then List.ofFn (φ_blk n ⟨m_nat, hm⟩)
        else List.replicate n xhat₀
      else List.replicate n xhat₀
  have hdec_enc : ∀ xs : List X,
      dec (enc xs) =
        if 0 < xs.length then
          List.ofFn (φ_blk xs.length (f_blk xs.length (fun i : Fin xs.length ↦ xs[i.1])))
        else [] := by
    intro xs
    by_cases hn : 0 < xs.length
    · have henc : enc xs = eliasGamma (Nat.toPNat xs.length hn) ++
          natToBitsL (Nat.ceil ((xs.length : ℝ) * R'))
            (f_blk xs.length (fun i : Fin xs.length ↦ xs[i.1])).1 := by
        dsimp only [enc]; rw [dite_eq_left hn]
      rw [henc]; dsimp only [dec]; rw [eliasGammaDecode_eliasGamma_append]
      dsimp only [Nat.toPNat]
      set n := xs.length
      set k := Nat.ceil ((n : ℝ) * R')
      set m := f_blk n (fun i : Fin n ↦ xs[i.1])
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (natToBitsL_length k m.1))]
      have hM_le_pow : M n ≤ 2 ^ k := by
        have h1 := (hM_bounds n hn).2
        have h2 : (2 : ℝ) ^ ((n : ℝ) * R') ≤ (2 : ℝ) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        have h3 : (M n : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
          simpa [Real.rpow_natCast] using h1.trans h2
        exact_mod_cast h3
      have hbits : bitsToNatL (natToBitsL k m.1) = m.1 :=
        bitsToNatL_natToBitsL_of_lt (lt_of_lt_of_le m.2 hM_le_pow)
      have hm_lt : bitsToNatL (natToBitsL k m.1) < M n := by rw [hbits]; exact m.2
      rw [dite_eq_left hm_lt, ite_eq_left_iff.mpr fun h ↦ False.elim (h hn)]
      congr 2; exact Fin.ext hbits
    · have henc : enc xs = [] := by dsimp only [enc]; rw [dite_eq_right hn]
      rw [henc, ite_eq_right_iff.mpr fun h ↦ False.elim (hn h)]
      dsimp only [dec]
      rw [eliasGammaDecode_nil]
  let c₀ : VariableLengthCode X Xhat :=
    { encode := enc, decode := dec
      length_eq := fun xs ↦ by
        rw [hdec_enc xs]
        split_ifs with hn
        · simp
        · simp at hn; simp [hn] }
  have hR'_nn : 0 ≤ R' := by
    by_contra hlt; push Not at hlt
    have h1 : (1 : ℝ) ≤ (M 1 : ℝ) := by exact_mod_cast (hM_bounds 1 le_rfl).1
    have h2 := (hM_bounds 1 le_rfl).2
    have hpow : (2 : ℝ) ^ ((1 : ℝ) * R') < 1 := by
      rw [one_mul]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hlt
    simp only [Nat.cast_one] at h2
    linarith
  have hmax_ev : ∀ᶠ n : ℕ in atTop,
      (maxCodeLength c₀.encode n : ℝ) / (n : ℝ) ≤ R' + (2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsup : maxCodeLength c₀.encode n ≤
        (eliasGamma (Nat.toPNat n hn)).length + Nat.ceil ((n : ℝ) * R') := by
      rw [maxCodeLength_def]
      refine Finset.sup_le fun xs _ ↦ ?_
      change (enc (List.ofFn xs)).length ≤ _
      have hpos : 0 < (List.ofFn xs).length := by simp; omega
      dsimp only [enc]
      rw [dite_eq_left hpos, List.length_append, natToBitsL_length]
      have hpnat : Nat.toPNat (List.ofFn xs).length hpos = Nat.toPNat n hn :=
        Subtype.ext List.length_ofFn
      rw [hpnat, List.length_ofFn]
    have hsup_r : (maxCodeLength c₀.encode n : ℝ) ≤
        ((eliasGamma (Nat.toPNat n hn)).length : ℝ) + (Nat.ceil ((n : ℝ) * R') : ℝ) := by
      exact_mod_cast hsup
    have hgam : ((eliasGamma (Nat.toPNat n hn)).length : ℝ) ≤ 1 + 2 * Real.logb 2 (n : ℝ) :=
      eliasGamma_length_le_logb (Nat.toPNat n hn)
    have hceil : (Nat.ceil ((n : ℝ) * R') : ℝ) ≤ (n : ℝ) * R' + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hn_pos.le hR'_nn)).le
    have hle : (maxCodeLength c₀.encode n : ℝ) ≤ (n : ℝ) * R' + 2 + 2 * Real.logb 2 (n : ℝ) := by
      linarith
    calc (maxCodeLength c₀.encode n : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) * R' + 2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hle hn_pos.le
      _ = R' + (2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
  have htend_R' : Tendsto (fun n : ℕ ↦ R' + (2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ))
      atTop (nhds R') := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (Real.logb 2 (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      have hlog := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa using (hlog.congr fun n ↦ by simp).const_mul 2
    have hsum := tendsto_const_nhds (x := R').add (h1.add h2)
    rw [add_zero, add_zero] at hsum
    exact hsum.congr fun n ↦ by ring
  have hlimsup_c₀ : Filter.limsup (fun n : ℕ ↦ (maxCodeLength c₀.encode n : ℝ) / (n : ℝ))
      atTop ≤ R' := by
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (maxCodeLength c₀.encode n : ℝ) / (n : ℝ)) :=
      Filter.IsCoboundedUnder.of_frequently_ge (a := 0)
        (Eventually.of_forall fun _ ↦ by positivity).frequently
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ R' + (2 + 2 * Real.logb 2 (n : ℝ)) / (n : ℝ)) :=
      ⟨R' + 1, htend_R'.eventually (Iic_mem_nhds (by linarith))⟩
    exact (Filter.limsup_le_limsup hmax_ev hcob hbdd).trans_eq htend_R'.limsup_eq
  have hbdd_c₀ : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (maxCodeLength c₀.encode n : ℝ) / (n : ℝ)) :=
    ⟨R' + 1, (hmax_ev.and (htend_R'.eventually (Iic_mem_nhds (by linarith)))).mono
      fun _ ⟨h1, h2⟩ ↦ h1.trans h2⟩
  have hdec_ofFn : ∀ (n : ℕ), 1 ≤ n → ∀ xs : Fin n → X,
      c₀.decode (c₀.encode (List.ofFn xs)) = List.ofFn (φ_blk n (f_blk n xs)) := by
    intro n hn xs
    change dec (enc (List.ofFn xs)) = _
    rw [hdec_enc (List.ofFn xs)]
    have hpos : 0 < (List.ofFn xs).length := by simp; omega
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos)]
    have hcast : ∀ (m : ℕ) (hm : m = n) (g : Fin m → X),
        (∀ i : Fin m, g i = xs ⟨i.1, hm ▸ i.2⟩) →
        List.ofFn (φ_blk m (f_blk m g)) = List.ofFn (φ_blk n (f_blk n xs)) := by
      intro m hm g hg; subst hm; rw [show g = xs from funext hg]
    exact hcast (List.ofFn xs).length List.length_ofFn _ fun i ↦ by simp
  refine ⟨c₀, ⟨hR_pos.le, fun ε hε ↦ ?_⟩, hbdd_c₀, lt_of_le_of_lt hlimsup_c₀ hR'_lt⟩
  have hrate_lim : Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦ ((c₀.encode (List.ofFn fun i ↦ (z i).2)).length : ℝ) ≤ (n : ℝ) * R)
      atTop (nhds 1) := by
    have hev_one : ∀ᶠ n : ℕ in atTop,
        piProb pSX n (fun z ↦ ((c₀.encode (List.ofFn fun i ↦ (z i).2)).length : ℝ) ≤ (n : ℝ) * R) =
          1 := by
      filter_upwards [eventually_ge_atTop 1, hmax_ev,
        htend_R'.eventually (Iic_mem_nhds hR'_lt)] with n hn hmax hleR
      refine piProb_of_forall pSX n fun z ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 : (maxCodeLength c₀.encode n : ℝ) / (n : ℝ) ≤ R := hmax.trans hleR
      have h2 : (maxCodeLength c₀.encode n : ℝ) ≤ (n : ℝ) * R := by
        have := (div_le_iff₀ hn_pos).mp h1; linarith
      have h3 : (c₀.encode (List.ofFn fun i ↦ (z i).2)).length ≤ maxCodeLength c₀.encode n := by
        rw [maxCodeLength_def]
        exact Finset.le_sup (f := fun xs : Fin n → X ↦ (c₀.encode (List.ofFn xs)).length)
          (Finset.mem_univ fun i ↦ (z i).2)
      exact (Nat.cast_le.mpr h3).trans h2
    exact tendsto_const_nhds.congr' (hev_one.mono fun _ h ↦ h.symm)
  have hdist_l : ∀ l : Λ, Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦ MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
        (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
        (c₀.decode (c₀.encode (List.ofFn fun i ↦ (z i).2))))
      atTop (nhds 1) := by
    intro l
    by_cases hl : 0 < subsourceProb pSX.toMeasure (S_sub l)
    · have hblk_l := hblk_dist l (ε / 2 * subsourceProb pSX.toMeasure (S_sub l)) (by positivity)
      have hblk_pi : Tendsto (fun n : ℕ ↦
          piProb pSX n fun z ↦
            (1 / (n : ℝ)) * (∑ i : Fin n, shiftedDistortion d S_sub D l (z i).1 (z i).2
              (φ_blk n (f_blk n (fun j ↦ (z j).2)) i)) ≤
              D l + ε / 2 * subsourceProb pSX.toMeasure (S_sub l))
          atTop (nhds 1) := by
        refine hblk_l.congr fun n ↦ (piProb_eq_sum _ _ _).symm
      have hwlln_l := wlln_ge_sub pSX (fun p : S × X ↦ subsourceIndicator S_sub l p.1)
        (half_pos hl)
      have hmean_l : ∑ a : S × X, (pSX a).toReal * subsourceIndicator S_sub l a.1 =
          subsourceProb pSX.toMeasure (S_sub l) := by
        rw [subsourceProb_toMeasure]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a.1 ∈ S_sub l
        · rw [subsourceIndicator_of_mem _ _ ha, Set.indicator_of_mem ha, mul_one]
        · rw [subsourceIndicator_of_notMem _ _ ha, Set.indicator_of_notMem ha, mul_zero]
      rw [hmean_l] at hwlln_l
      have hboth := tendsto_piProb_and pSX _ _ hblk_pi hwlln_l
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hboth tendsto_const_nhds ?_
        (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine piProb_mono pSX n fun z ⟨hbd, hwlln⟩ ↦ ?_
      rw [hdec_ofFn n hn (fun i ↦ (z i).2), meetsFidelityCriterion_ofFn,
        meetsFidelityCriterionFn_def]
      have hsum_id : (∑ i : Fin n, (S_sub l).indicator
            (fun _ ↦ d l (z i).2 (φ_blk n (f_blk n (fun j ↦ (z j).2)) i) - (D l + ε)) (z i).1) =
          (∑ i : Fin n, shiftedDistortion d S_sub D l (z i).1 (z i).2
            (φ_blk n (f_blk n (fun j ↦ (z j).2)) i)) - (n : ℝ) * D l -
            ε * ∑ i : Fin n, subsourceIndicator S_sub l (z i).1 := by
        have hpt : ∀ i : Fin n, (S_sub l).indicator
              (fun _ ↦ d l (z i).2 (φ_blk n (f_blk n (fun j ↦ (z j).2)) i) - (D l + ε)) (z i).1 =
            shiftedDistortion d S_sub D l (z i).1 (z i).2
              (φ_blk n (f_blk n (fun j ↦ (z j).2)) i) - D l -
              ε * subsourceIndicator S_sub l (z i).1 := fun i ↦ by
          by_cases hs : (z i).1 ∈ S_sub l
          · simp [hs, shiftedDistortion_of_mem, subsourceIndicator_of_mem]; ring
          · simp [hs, shiftedDistortion_of_notMem, subsourceIndicator_of_notMem]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
      rw [hsum_id]
      have hbd_mul : (∑ i : Fin n, shiftedDistortion d S_sub D l (z i).1 (z i).2
            (φ_blk n (f_blk n (fun j ↦ (z j).2)) i)) ≤
          (n : ℝ) * (D l + ε / 2 * subsourceProb pSX.toMeasure (S_sub l)) := by
        rw [one_div, inv_mul_le_iff₀ hn_pos] at hbd; exact hbd
      have hwlln' : (n : ℝ) * (subsourceProb pSX.toMeasure (S_sub l) / 2) ≤
          ∑ i : Fin n, subsourceIndicator S_sub l (z i).1 := by linarith
      nlinarith
    · have hzero : subsourceProb pSX.toMeasure (S_sub l) = 0 :=
        le_antisymm (not_lt.mp hl) (subsourceProb_nonneg pSX.toMeasure (S_sub l))
      have hall_zero : ∀ s ∈ S_sub l, ∀ x : X, pSX (s, x) = 0 :=
        (subsourceProb_toMeasure_eq_zero_iff pSX (S_sub l)).mp hzero
      have hev_one : ∀ᶠ n : ℕ in atTop,
          piProb pSX n (fun z ↦ MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
            (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
            (c₀.decode (c₀.encode (List.ofFn fun i ↦ (z i).2)))) = 1 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [piProb_eq_sum, ← (PMF.pi (fun _ : Fin n ↦ pSX)).sum_toReal_eq_one]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hhit : ∃ i : Fin n, (z i).1 ∈ S_sub l
        · obtain ⟨i₀, hi₀⟩ := hhit
          have hpi0 : PMF.pi (fun _ : Fin n ↦ pSX) z = 0 := by
            rw [PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hall_zero (z i₀).1 hi₀ (z i₀).2)
          simp [hpi0]
        · push Not at hhit
          have hmeet : MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
              (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
              (c₀.decode (c₀.encode (List.ofFn fun i ↦ (z i).2))) := by
            rw [hdec_ofFn n hn (fun i ↦ (z i).2), meetsFidelityCriterion_ofFn]
            exact meetsFidelityCriterionFn_of_forall_notMem _ _ _ hhit _ _
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmeet)]
      exact tendsto_const_nhds.congr' (hev_one.mono fun _ h ↦ h.symm)
  exact tendsto_piProb_and pSX _ _ hrate_lim (tendsto_piProb_forall pSX _ hdist_l)

/-- Converse coding theorem for optimal variable-length codes: if an $(X,
\hat{X})$-variable-length code $c$ achieves
$(R, D)$ for $(S, X) \sim p_{SX}$ and $\{(d_\lambda, \mathcal{S}_\lambda)\}_{\lambda \in \Lambda}$,
then $R^*(D) \le R$. -/
theorem general_converse_coding [Fintype S] [Fintype X] [Finite Xhat] [Nonempty Xhat]
    [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (D : Λ → ℝ)
    (R : ℝ) (c : VariableLengthCode X Xhat)
    (hach : AchievesVLC pSX d S_sub R D c) :
    optRD pSX.toMeasure d S_sub D ≤ ENNReal.ofReal R := by
  classical
  let _ : Fintype Xhat := Fintype.ofFinite Xhat
  have hR_nn : 0 ≤ R := hach.1
  let xhat₀ : Xhat := Classical.arbitrary Xhat
  let goodWords : ∀ n : ℕ, Finset (List Bool) := fun n ↦
    (Finset.univ.image fun xs : Fin n → X ↦ c.encode (List.ofFn xs)).filter
      fun bs ↦ (bs.length : ℝ) ≤ (n : ℝ) * R
  let M : ℕ → ℕ := fun n ↦ (goodWords n).card + 1
  have hM_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ M n := fun n _ ↦ Nat.succ_pos _
  let eW : ∀ n : ℕ, ↥(goodWords n) ≃ Fin (goodWords n).card := fun n ↦ (goodWords n).equivFin
  let f_blk : ∀ n : ℕ, (Fin n → X) → Fin (M n) := fun n xs ↦
    let bs := c.encode (List.ofFn xs)
    if hbs : bs ∈ goodWords n then ⟨(eW n ⟨bs, hbs⟩).1, Nat.lt_succ_of_lt (eW n ⟨bs, hbs⟩).2⟩
    else ⟨(goodWords n).card, Nat.lt_succ_self _⟩
  let φ_blk : ∀ n : ℕ, Fin (M n) → (Fin n → Xhat) := fun n m ↦
    if hm : m.1 < (goodWords n).card then
      let bs := ((eW n).symm ⟨m.1, hm⟩).1
      let y := c.decode bs
      fun i : Fin n ↦ y.getD i.1 xhat₀
    else fun _ ↦ xhat₀
  have hblk_agree : ∀ (n : ℕ) (xs : Fin n → X),
      ((c.encode (List.ofFn xs)).length : ℝ) ≤ (n : ℝ) * R →
      List.ofFn (φ_blk n (f_blk n xs)) = c.decode (c.encode (List.ofFn xs)) := by
    intro n xs hlen
    set bs := c.encode (List.ofFn xs)
    have hbs : bs ∈ goodWords n :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨xs, Finset.mem_univ _, rfl⟩, hlen⟩
    have hf : f_blk n xs = ⟨(eW n ⟨bs, hbs⟩).1, Nat.lt_succ_of_lt (eW n ⟨bs, hbs⟩).2⟩ := by
      dsimp only [f_blk]; rw [dite_eq_left hbs]
    rw [hf]
    dsimp only [φ_blk]
    rw [dite_eq_left (eW n ⟨bs, hbs⟩).2]
    have hsymm : ((eW n).symm ⟨(eW n ⟨bs, hbs⟩).1, (eW n ⟨bs, hbs⟩).2⟩).1 = bs := by
      simp
    simp only [hsymm]
    have hylen : (c.decode bs).length = n := by
      simpa [bs] using c.length_eq (List.ofFn xs)
    apply List.ext_getElem
    · simp [hylen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
        Option.getD_some]
  have hM_le : ∀ n : ℕ, 1 ≤ n → (M n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R + 1) := by
    intro n _
    set k : ℕ := Nat.floor ((n : ℝ) * R)
    have hsub : goodWords n ⊆ (Finset.range (k + 1)).biUnion fun j ↦
        Finset.univ.image fun b : Fin j → Bool ↦ List.ofFn b := by
      intro bs hbs
      have hlen_r : (bs.length : ℝ) ≤ (n : ℝ) * R := (Finset.mem_filter.mp hbs).2
      have hlen_k : bs.length ≤ k := Nat.le_floor hlen_r
      refine Finset.mem_biUnion.mpr ⟨bs.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen_k),
        Finset.mem_image.mpr ⟨fun i : Fin bs.length ↦ bs[i.1], Finset.mem_univ _, ?_⟩⟩
      apply List.ext_getElem <;> simp
    have hcard_le : (goodWords n).card ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ j := by
      calc (goodWords n).card
          ≤ ((Finset.range (k + 1)).biUnion fun j ↦
              Finset.univ.image fun b : Fin j → Bool ↦ List.ofFn b).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.range (k + 1),
              (Finset.univ.image fun b : Fin j → Bool ↦ List.ofFn b).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact Finset.card_image_le.trans (by simp)
    have hgeom : (∑ j ∈ Finset.range (k + 1), 2 ^ j) + 1 = 2 ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    have hM_nat : M n ≤ 2 ^ (k + 1) := by dsimp [M]; omega
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) * R + 1 := by
      have hfl : (k : ℝ) ≤ (n : ℝ) * R := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hR_nn)
      linarith
    calc (M n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hM_nat
      _ = (2 : ℝ) ^ ((k : ℝ) + 1) := by rw [← Nat.cast_add_one, Real.rpow_natCast]; norm_cast
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
  have hrate_ev : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, Real.logb 2 (M n : ℝ) / (n : ℝ) ≤ R + δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hM_pos_r : (0 : ℝ) < M n := Nat.cast_pos.mpr (hM_pos n hn1)
    have hlog : Real.logb 2 (M n : ℝ) ≤ (n : ℝ) * R + 1 := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM_pos_r (hM_le n hn1)
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
    have hinv_le : 1 / (n : ℝ) ≤ δ := by
      have h1 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
      rw [div_le_iff₀ hn_pos]
      have h2 := (div_lt_iff₀ hδ).mp h1
      linarith
    calc Real.logb 2 (M n : ℝ) / (n : ℝ)
        ≤ ((n : ℝ) * R + 1) / (n : ℝ) := div_le_div_of_nonneg_right hlog hn_pos.le
      _ = R + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ R + δ := by linarith
  have hdist_blk : ∀ (l : Λ) (ε : ℝ), 0 < ε →
      Tendsto (fun n : ℕ ↦
        ∑ z : Fin n → S × X,
          if (1 / (n : ℝ)) *
              (∑ i : Fin n, shiftedDistortion d S_sub D l (z i).1 (z i).2
                (φ_blk n (f_blk n (fun j ↦ (z j).2)) i)) ≤ D l + ε
          then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0)
        atTop (nhds 1) := by
    intro l ε hε
    have hach_ε := hach.2 ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hach_ε tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ by
        simpa [piProb_eq_sum] using piProb_le_one pSX n fun z ↦
          (1 / (n : ℝ)) * (∑ i : Fin n, shiftedDistortion d S_sub D l (z i).1 (z i).2
            (φ_blk n (f_blk n (fun j ↦ (z j).2)) i)) ≤ D l + ε)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← piProb_eq_sum]
    refine piProb_mono pSX n fun z ⟨hlen, hmeet⟩ ↦ ?_
    have hml := hmeet l
    rw [← hblk_agree n (fun i ↦ (z i).2) hlen, meetsFidelityCriterion_ofFn,
      meetsFidelityCriterionFn_def] at hml
    rw [one_div, inv_mul_le_iff₀ hn_pos]
    have hpt : ∀ i : Fin n,
        shiftedDistortion d S_sub D l (z i).1 (z i).2 (φ_blk n (f_blk n (fun j ↦ (z j).2)) i) ≤
          (D l + ε) + (S_sub l).indicator
            (fun _ ↦ d l (z i).2 (φ_blk n (f_blk n (fun j ↦ (z j).2)) i) - (D l + ε)) (z i).1 := by
      intro i
      by_cases hs : (z i).1 ∈ S_sub l
      · simp [hs, shiftedDistortion_of_mem]
      · simp [hs, shiftedDistortion_of_notMem]; linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    linarith
  rw [optRD_toMeasure_eq_sideInfoRD]
  exact sideInfoRD_le_of_rate_le_add_tendsto pSX (shiftedDistortion d S_sub D) D R M hM_pos f_blk
    φ_blk hrate_ev hdist_blk

end Theorem1General

end Papers.arxiv_2405_11818

end
