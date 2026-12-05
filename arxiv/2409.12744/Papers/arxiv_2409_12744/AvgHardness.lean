module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.AvgHardnessPart1
public import Papers.arxiv_2409_12744.AvgHardnessPart2
public import Papers.arxiv_2409_12744.AvgHardnessPart3
public import Papers.arxiv_2409_12744.OptimalCoding
public import Papers.arxiv_2409_12744.ShallowAndCoding
import Papers.arxiv_2409_12744.ChernoffHash
import Papers.arxiv_2409_12744.Preliminaries
import Papers.arxiv_2409_12744.RKSimulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PPT

/-!
# Main OWF vs. Average-Case `rK^poly` Equivalence (`Theorem \ref{t:owf-rKt-formal}`)

This module completes Section 5 (`sec_avghardness.tex`) and the main equivalence theorem
`Theorem \ref{t:owf-rKt-formal}` (`main.tex:294-314`):

* `owf_rkt_lam_one_witness`: witnesses the literal typo `λ ∈ [0, 1]` at `main.tex:299`, where
  `λ = 1` gives `1 - λ = 0` in the `1 / (1 - λ)` amplification step at `sec_avghardness.tex:169`
  and falls outside the `λ ∈ [0, 1)` definition of `λ-Search-MINrKT` (`main.tex:291`).
* `polySamplable_uniformList`: the uniform bit-string family `BitString.uniformList` is
  `PolySamplable` of exact length `id`.
* `thm_owfRkt` (`Theorem \ref{t:owf-rKt-formal}`, `main.tex:294-314`):
  four-way `List.TFAE` equivalence between nonexistence of infinitely-often one-way functions,
  average-case easiness of `λ-Search-MINrKT` over every `PolySamplable D id`, average-case
  easiness of `λ-MINrKT` over every `PolySamplable D id`, and uniform average-case easiness
  of `(2/3)-MINrKT`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Kolmogorov Cslib.Probability Cslib.Probability.PMF Cslib.BitString
  Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-- **Typo witness for `Theorem \ref{t:owf-rKt-formal}` (`main.tex:299`)**:
item (2) at `main.tex:299` literally writes `λ ∈ [0, 1]`, whereas `1 - λ = 0` at `λ = 1`
invalidates the `1 / (1 - λ)` amplification step at `sec_avghardness.tex:169` and falls outside
the `λ ∈ [0, 1)` domain of `λ-Search-MINrKT` (`main.tex:291`). -/
theorem owf_rkt_lam_one_witness :
    ∀ lam : ℝ, lam = 1 → (1 - lam = 0 ∧ ¬ lam < 1 ∧ 1 / (1 - lam) = 0) := by
  rintro _ rfl
  norm_num

/-- The uniform distribution family `{U_n}` is `PolySamplable` of exact length `id`. -/
theorem polySamplable_uniformList : PolySamplable BitString.uniformList id :=
  ⟨ComputableInPolyTime.id',
    fun _ _ hx => BitString.length_of_mem_support_uniformList hx,
    ⟨BitString.sampleList, ComputableInPolyTime.id'.sampleList,
      fun n => BitString.eval_sampleList n⟩⟩

private lemma poly_eval_le_const_pow (p : Polynomial ℕ) :
    ∃ c d : ℕ, 0 < c ∧ ∀ m, p.eval m ≤ c * (m + 2) ^ d := by
  obtain ⟨c0, d0, hbd⟩ := (ComputableInPolyTime.unary_eval p).polyBounded.exists_le
  refine ⟨max c0 1, d0, by omega, fun m => ?_⟩
  have h1 : p.eval m ≤ c0 * (m + 1) ^ d0 := by simpa using hbd m
  have hpow : (m + 1) ^ d0 ≤ (m + 2) ^ d0 := Nat.pow_le_pow_left (by omega) d0
  have hc : c0 ≤ max c0 1 := le_max_left _ _
  calc p.eval m ≤ c0 * (m + 1) ^ d0 := h1
    _ ≤ max c0 1 * (m + 2) ^ d0 := Nat.mul_le_mul hc hpow

private lemma two_pow_clog_add_one_le (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (Nat.clog 2 m + 1) ≤ 4 * m := by
  rw [pow_succ']
  rcases eq_or_lt_of_le hm with rfl | hgt
  · norm_num
  · have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
        (Nat.sub_lt (Nat.clog_pos Nat.one_lt_two hgt) zero_lt_one)
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      have hc : 1 ≤ Nat.clog 2 m := Nat.clog_pos Nat.one_lt_two hgt
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ']
    omega

private lemma pair_zero_polySamplablePair {D : ℕ → PMF (List Bool)} (hD : PolySamplable D id) :
    PolySamplablePair (fun n => (D n).map fun x => (x, List.replicate n false)) := by
  refine ⟨fun n xy hxy => ?_, ?_⟩
  · rw [PMF.mem_support_map_iff] at hxy
    rcases hxy with ⟨x, hx, rfl⟩
    exact ⟨by simpa using hD.support_len n x hx, by simp⟩
  · obtain ⟨sample, hs_ppt, hs_eval⟩ := hD.exists_sampler
    let samplePair : ℕ → ProbComp (List Bool × List Bool) := fun n => do
      let x ← sample n
      pure (x, List.replicate n false)
    refine ⟨samplePair, ?_, fun n => ?_⟩
    · refine IsPPTOn.bind_with hs_ppt ?_
      refine ComputableInPolyTime.isPPTOn ?_
      have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
          (encPair encUnary encBits) encUnary := by fun_prop
      have hx : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
          (encPair encUnary encBits) encBits := by fun_prop
      exact hx.prod ((ComputableInPolyTime.bitsReplicate false).comp hn)
    · simp only [samplePair, ProbComp.eval_bind, ProbComp.eval_pure, hs_eval n]
      rfl

private lemma pairCondProb_pairZero {D : ℕ → PMF (List Bool)} (n : ℕ) (x : List Bool) :
    pairCondProb ((D n).map fun u => (u, List.replicate n false)) x (List.replicate n false) =
      (D n x).toReal := by
  rw [pairCondProb_eq]
  have hnum : (((D n).map fun u => (u, List.replicate n false)) (x, List.replicate n false)) =
      D n x := by
    rw [PMF.map_apply, tsum_eq_single x]
    · simp
    · intro u hu
      split_ifs with heq
      · exact absurd (Prod.ext_iff.mp heq).1.symm hu
      · rfl
  have hden : (((D n).map fun u => (u, List.replicate n false)).map Prod.snd)
      (List.replicate n false) = 1 := by
    rw [PMF.map_comp]
    have hconst : (Prod.snd ∘ fun u : List Bool => (u, List.replicate n false)) =
        Function.const _ (List.replicate n false) := rfl
    rw [hconst, PMF.map_const, PMF.pure_apply]
    simp
  rw [hnum, hden, ENNReal.toReal_one, div_one]

private lemma two_mul_exp_neg_k_add_five_le (k : ℕ) :
    2 * Real.exp (-4 * ((k + 5 : ℕ) : ℝ)) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
  have hexp_le : Real.exp (-4 * ((k + 5 : ℕ) : ℝ)) ≤ Real.exp (-((k + 5 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ (k + 5 : ℕ) := by positivity
    linarith
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h2_le_e
  have hpow_eq : Real.exp (-((k + 5 : ℕ) : ℝ)) = Real.exp (-1) ^ (k + 5) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow_le : Real.exp (-1) ^ (k + 5) ≤ (1 / 2 : ℝ) ^ (k + 5) :=
    pow_le_pow_left₀ (Real.exp_pos (-1)).le hexp_neg1 (k + 5)
  have h4_le_pow : 4 * (k + 1) ≤ 2 ^ (k + 4) := by
    clear hexp_le hpow_eq hpow_le
    induction k with
    | zero => decide
    | succ k ih =>
      calc 4 * (k + 1 + 1) ≤ 2 * (4 * (k + 1)) := by omega
        _ ≤ 2 * 2 ^ (k + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 4) := by rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]; ring
  have hpow_inv : 2 * (1 / 2 : ℝ) ^ (k + 5) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
    have h4r : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by exact_mod_cast h4_le_pow
    rw [show (2 : ℝ) * (1 / 2 : ℝ) ^ (k + 5) = 1 / (2 : ℝ) ^ (k + 4) by
      rw [one_div, one_div, inv_pow, show (2 : ℝ) ^ (k + 5) = 2 * (2 : ℝ) ^ (k + 4) by
        rw [show k + 5 = (k + 4) + 1 by omega, pow_succ'],
        mul_inv]
      ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- `(1) → (2)` in `Theorem \ref{t:owf-rKt-formal}` (`sec_avghardness.tex:121-178`). -/
private theorem owfRkt_one_to_two
    (hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F) :
    ∀ (lam : ℚ), 0 ≤ lam → lam < 1 → ∀ {D : ℕ → PMF (List Bool)}, PolySamplable D id →
      ∃ (c d : ℕ) (A : ((List Bool × ℕ) × ℕ) × ℕ → ProbComp (List Bool)),
        IsPPTOn (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encBits A ∧
        ∀ n ell k t : ℕ, c * (n + k + 2) ^ d ≤ t →
          1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
            (((D n).bind fun x =>
              (ProbComp.eval (A (((x, t), ell), k))).map fun p =>
                @decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x p)
                  (Classical.propDecidable _)) true).toReal := by
  classical
  intro lam hlam0 hlam1 D hD
  by_cases hlam_zero : lam = 0
  · subst hlam_zero
    refine ⟨1, 0, fun _ => pure [], ComputableInPolyTime.isPPTOn (ComputableInPolyTime.const []),
      fun n ell k t _ => ?_⟩
    have hwit : ∀ x, IsRKWitness ((0 : ℚ) : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x [] := fun x =>
      ⟨by simp, by
        have hpos : (0 : ℝ) ≤ ((ell : ℝ) + 1)⁻¹ := by positivity
        have hr := randProb_nonneg [] [] t x
        norm_num
        linarith⟩
    have hbind :
        ((D n).bind fun x =>
          (ProbComp.eval (pure [] : ProbComp (List Bool))).map fun p =>
            decide (IsRKWitness ((0 : ℚ) : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x p)) =
        PMF.pure true := by
      have hstep : ∀ x,
          ((ProbComp.eval (pure [] : ProbComp (List Bool))).map fun p =>
            decide (IsRKWitness ((0 : ℚ) : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x p)) =
          PMF.pure true := by
        intro x
        rw [ProbComp.eval_pure]
        change (PMF.pure ([] : List Bool)).bind (PMF.pure ∘ _) = _
        rw [PMF.pure_bind]
        change PMF.pure (decide (IsRKWitness ((0 : ℚ) : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x [])) = _
        rw [decide_eq_true (hwit x)]
      simp_rw [hstep]
      exact PMF.bind_const _ _
    rw [hbind, PMF.pure_apply]
    simp only [↓reduceIte, ENNReal.toReal_one]
    have hnonneg : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_zero)
  let DPair : ℕ → PMF (List Bool × List Bool) := fun n =>
    (D n).map fun x => (x, List.replicate n false)
  have hDPair : PolySamplablePair DPair := pair_zero_polySamplablePair hD
  obtain ⟨cOpt, dOpt, _, hcOpt_pos, _, _, hOpt⟩ := thm_optimalCodingAE hnoIO hDPair
  obtain ⟨pZero, cZero, hpZero_ge, hpZero_mono, hZero_bd⟩ := exists_rk_le_condRK_zeroes
  obtain ⟨pAmp, cAmp, hAmp_bd⟩ := rk_success_amplification
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen_rk⟩ := exists_condRKAt_le_length_add
  obtain ⟨p0, seedLenA, evalA, qNum, hp0_ge, hp0_mono, _, _, _, hPPT_A, hA_acc⟩ :=
    lemma_lpOwfCond hnoIO lam hlam0 hlam1
  let qAmp : ℕ := Nat.ceil (1 / (1 - (lam : ℝ))) + 1
  have hqAmp_ge1 : 1 ≤ qAmp := by omega
  have hlam_le_qAmp : (lam : ℝ) ≤ 1 - 1 / (qAmp : ℝ) := by
    have h1_lam : (0 : ℝ) < 1 - (lam : ℝ) := sub_pos.mpr (by exact_mod_cast hlam1)
    have hceil : 1 / (1 - (lam : ℝ)) ≤ (qAmp : ℝ) := by
      have hc := Nat.le_ceil (1 / (1 - (lam : ℝ)))
      have hlt : (Nat.ceil (1 / (1 - (lam : ℝ))) : ℝ) ≤ (qAmp : ℝ) :=
        Nat.cast_le.mpr (Nat.le_succ _)
      exact hc.trans hlt
    have hinv : 1 / (qAmp : ℝ) ≤ 1 - (lam : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < qAmp))]
      calc (1 : ℝ) = (1 / (1 - (lam : ℝ))) * (1 - (lam : ℝ)) := by field_simp [h1_lam.ne']
        _ ≤ (qAmp : ℝ) * (1 - (lam : ℝ)) := mul_le_mul_of_nonneg_right hceil h1_lam.le
        _ = (1 - (lam : ℝ)) * (qAmp : ℝ) := mul_comm _ _
    linarith
  obtain ⟨c_pZero, d_pZero, hc_pZero_pos, hpZero_bd⟩ := poly_eval_le_const_pow pZero
  obtain ⟨c_pL, d_pL, hc_pL_pos, hpL_bd⟩ := poly_eval_le_const_pow pL
  obtain ⟨c_p0, d_p0, hc_p0_pos, hp0_bd⟩ := poly_eval_le_const_pow p0
  obtain ⟨c_pAmp, d_pAmp, hc_pAmp_pos, hpAmp_bd⟩ := poly_eval_le_const_pow pAmp
  obtain ⟨c_qNum, d_qNum, hc_qNum_pos, hqNum_bd⟩ := poly_eval_le_const_pow qNum
  let cOpt4 : ℕ := cOpt * 4 ^ dOpt
  have hOpt4_le : ∀ n k, cOpt * (n + (4 * k + 3) + 2) ^ dOpt ≤ cOpt4 * (n + k + 2) ^ dOpt := by
    intro n k
    have hle : n + (4 * k + 3) + 2 ≤ 4 * (n + k + 2) := by omega
    calc cOpt * (n + (4 * k + 3) + 2) ^ dOpt
        ≤ cOpt * (4 * (n + k + 2)) ^ dOpt :=
          Nat.mul_le_mul_left cOpt (Nat.pow_le_pow_left hle dOpt)
      _ = cOpt4 * (n + k + 2) ^ dOpt := by rw [Nat.mul_pow, ← mul_assoc]
  let cZIn : ℕ := cOpt4 + 2
  let dZIn : ℕ := max dOpt 1
  have hZIn_le : ∀ n k,
      cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + n ≤ cZIn * (n + k + 2) ^ dZIn := by
    intro n k
    have h1 := hOpt4_le n k
    have hp1 : (n + k + 2) ^ dOpt ≤ (n + k + 2) ^ dZIn :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : n + k + 2 ≤ (n + k + 2) ^ dZIn :=
      Nat.le_self_pow (by have := le_max_right dOpt 1; omega) _
    calc cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + n
        ≤ cOpt4 * (n + k + 2) ^ dZIn + 2 * (n + k + 2) ^ dZIn := by nlinarith
      _ = cZIn * (n + k + 2) ^ dZIn := by ring
  let cTZ : ℕ := c_pZero * (cZIn + 2) ^ d_pZero + c_pL + c_p0
  let dTZ : ℕ := max (dZIn * d_pZero) (max d_pL d_p0)
  have hTZ_ge_p0 : ∀ n k, p0.eval n ≤ cTZ * (n + k + 2) ^ dTZ := by
    intro n k
    have h1 := hp0_bd n
    have hp1 : (n + 2) ^ d_p0 ≤ (n + k + 2) ^ dTZ :=
      (Nat.pow_le_pow_left (by omega) d_p0).trans
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)))
    calc p0.eval n ≤ c_p0 * (n + 2) ^ d_p0 := h1
      _ ≤ c_p0 * (n + k + 2) ^ dTZ := Nat.mul_le_mul_left _ hp1
      _ ≤ cTZ * (n + k + 2) ^ dTZ := Nat.mul_le_mul_right _ (by dsimp [cTZ]; omega)
  have hTZ_ge_pL : ∀ n k, pL.eval n ≤ cTZ * (n + k + 2) ^ dTZ := by
    intro n k
    have h1 := hpL_bd n
    have hp1 : (n + 2) ^ d_pL ≤ (n + k + 2) ^ dTZ :=
      (Nat.pow_le_pow_left (by omega) d_pL).trans
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
    calc pL.eval n ≤ c_pL * (n + 2) ^ d_pL := h1
      _ ≤ c_pL * (n + k + 2) ^ dTZ := Nat.mul_le_mul_left _ hp1
      _ ≤ cTZ * (n + k + 2) ^ dTZ := Nat.mul_le_mul_right _ (by dsimp [cTZ]; omega)
  have hTZ_ge_pZero : ∀ n k,
      pZero.eval (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + n) ≤ cTZ * (n + k + 2) ^ dTZ := by
    intro n k
    have hm := hpZero_mono (hZIn_le n k)
    have hbd := hpZero_bd (cZIn * (n + k + 2) ^ dZIn)
    have hbase : cZIn * (n + k + 2) ^ dZIn + 2 ≤ (cZIn + 2) * (n + k + 2) ^ dZIn := by
      have h1 : 1 ≤ (n + k + 2) ^ dZIn := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hpow : (cZIn * (n + k + 2) ^ dZIn + 2) ^ d_pZero ≤
        (cZIn + 2) ^ d_pZero * (n + k + 2) ^ dTZ := by
      calc (cZIn * (n + k + 2) ^ dZIn + 2) ^ d_pZero
          ≤ ((cZIn + 2) * (n + k + 2) ^ dZIn) ^ d_pZero := Nat.pow_le_pow_left hbase _
        _ = (cZIn + 2) ^ d_pZero * (n + k + 2) ^ (dZIn * d_pZero) := by
            rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (cZIn + 2) ^ d_pZero * (n + k + 2) ^ dTZ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    calc pZero.eval (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + n)
        ≤ pZero.eval (cZIn * (n + k + 2) ^ dZIn) := hm
      _ ≤ c_pZero * (cZIn * (n + k + 2) ^ dZIn + 2) ^ d_pZero := hbd
      _ ≤ c_pZero * (cZIn + 2) ^ d_pZero * (n + k + 2) ^ dTZ := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ hpow
      _ ≤ cTZ * (n + k + 2) ^ dTZ := Nat.mul_le_mul_right _ (by dsimp [cTZ]; omega)
  let tZeroFn : ℕ → ℕ → ℕ := fun n k => cTZ * (n + k + 2) ^ dTZ
  let cAmpIn : ℕ := cTZ + Nat.clog 2 qAmp + cL + 3
  let dAmpIn : ℕ := max dTZ 1
  have hAmpIn_le : ∀ n k,
      tZeroFn n k + Nat.clog 2 qAmp + (n + cL) + 2 ≤ cAmpIn * (n + k + 2) ^ dAmpIn := by
    intro n k
    have hp1 : (n + k + 2) ^ dTZ ≤ (n + k + 2) ^ dAmpIn :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : n + k + 2 ≤ (n + k + 2) ^ dAmpIn :=
      Nat.le_self_pow (by have := le_max_right dTZ 1; omega) _
    have h1 : 1 ≤ (n + k + 2) ^ dAmpIn := Nat.one_le_pow _ _ (by omega)
    calc tZeroFn n k + Nat.clog 2 qAmp + (n + cL) + 2
        ≤ cTZ * (n + k + 2) ^ dAmpIn + (Nat.clog 2 qAmp + cL + 3) * (n + k + 2) ^ dAmpIn := by
          dsimp only [tZeroFn]; nlinarith
      _ = cAmpIn * (n + k + 2) ^ dAmpIn := by ring
  let cFinal : ℕ := max cTZ (c_pAmp * cAmpIn ^ d_pAmp)
  let dFinal : ℕ := max dTZ (dAmpIn * d_pAmp)
  have hFinal_ge_tZero : ∀ n k, tZeroFn n k ≤ cFinal * (n + k + 2) ^ dFinal := fun n k =>
    Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hFinal_ge_pAmp : ∀ n k k0, k0 ≤ n + cL →
      pAmp.eval (tZeroFn n k + Nat.clog 2 qAmp + k0) ≤ cFinal * (n + k + 2) ^ dFinal := by
    intro n k k0 hk0
    have hm := pAmp.monotone_eval (by omega :
      tZeroFn n k + Nat.clog 2 qAmp + k0 ≤ tZeroFn n k + Nat.clog 2 qAmp + (n + cL))
    have hbd := hpAmp_bd (tZeroFn n k + Nat.clog 2 qAmp + (n + cL))
    have hpow : (tZeroFn n k + Nat.clog 2 qAmp + (n + cL) + 2) ^ d_pAmp ≤
        cAmpIn ^ d_pAmp * (n + k + 2) ^ dFinal := by
      calc (tZeroFn n k + Nat.clog 2 qAmp + (n + cL) + 2) ^ d_pAmp
          ≤ (cAmpIn * (n + k + 2) ^ dAmpIn) ^ d_pAmp :=
            Nat.pow_le_pow_left (hAmpIn_le n k) _
        _ = cAmpIn ^ d_pAmp * (n + k + 2) ^ (dAmpIn * d_pAmp) := by
            rw [Nat.mul_pow, ← pow_mul]
        _ ≤ cAmpIn ^ d_pAmp * (n + k + 2) ^ dFinal :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    calc pAmp.eval (tZeroFn n k + Nat.clog 2 qAmp + k0)
        ≤ c_pAmp * (tZeroFn n k + Nat.clog 2 qAmp + (n + cL) + 2) ^ d_pAmp := hm.trans hbd
      _ ≤ c_pAmp * cAmpIn ^ d_pAmp * (n + k + 2) ^ dFinal := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ hpow
      _ ≤ cFinal * (n + k + 2) ^ dFinal := Nat.mul_le_mul_right _ (le_max_right _ _)
  let sAmpPow : ℕ := cAmp * (Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1)
  let cShiftBase : ℕ := 2 ^ sAmpPow * (4 * (cTZ + 2)) ^ cAmp * (4 * (cOpt4 + cTZ + 2)) ^ cZero
  let dShiftBase : ℕ := dTZ * cAmp + (dOpt + dTZ) * cZero
  have hShift_bound : ∀ n k,
      (2 : ℝ) ^ (((cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) +
        cAmp * (Nat.clog 2 (tZeroFn n k + 2) + Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1) : ℕ) : ℝ)) ≤
        (cShiftBase * (n + k + 2) ^ dShiftBase : ℕ) := by
    intro n k
    rw [Real.rpow_natCast]
    norm_cast
    have hlog1 : 2 ^ (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) ≤
        4 * (cOpt4 + cTZ + 2) * (n + k + 2) ^ (dOpt + dTZ) := by
      have h1 := two_pow_clog_add_one_le
        (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) (by omega)
      have h2 := hOpt4_le n k
      have h3 : 1 ≤ (n + k + 2) ^ (dOpt + dTZ) := Nat.one_le_pow _ _ (by omega)
      have h4 : (n + k + 2) ^ dOpt ≤ (n + k + 2) ^ (dOpt + dTZ) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      have h5 : n + 2 ≤ (n + k + 2) ^ (dOpt + dTZ) := by
        rcases eq_or_lt_of_le (Nat.zero_le (dOpt + dTZ)) with hd0 | hdpos
        · have hd' : dOpt + dTZ = 0 := hd0.symm
          have h1' : dTZ = 0 := by omega
          have hd_p0_zero : d_p0 = 0 := by dsimp only [dTZ] at h1'; omega
          have hp_c := hp0_ge c_p0
          have hbd_c := hp0_bd c_p0
          rw [hd_p0_zero, pow_zero, mul_one] at hbd_c
          omega
        · exact (by omega : n + 2 ≤ n + k + 2).trans (Nat.le_self_pow hdpos.ne' _)
      nlinarith
    have hlog2 : 2 ^ (Nat.clog 2 (tZeroFn n k + 2) + 1) ≤
        4 * (cTZ + 2) * (n + k + 2) ^ dTZ := by
      have h1 := two_pow_clog_add_one_le (tZeroFn n k + 2) (by omega)
      have h2 : 1 ≤ (n + k + 2) ^ dTZ := Nat.one_le_pow _ _ (by omega)
      dsimp only [tZeroFn] at h1 ⊢
      nlinarith
    have hp1 : (2 ^ (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1)) ^ cZero ≤
        (4 * (cOpt4 + cTZ + 2)) ^ cZero * (n + k + 2) ^ ((dOpt + dTZ) * cZero) := by
      calc _ ≤ (4 * (cOpt4 + cTZ + 2) * (n + k + 2) ^ (dOpt + dTZ)) ^ cZero :=
            Nat.pow_le_pow_left hlog1 _
        _ = (4 * (cOpt4 + cTZ + 2)) ^ cZero * (n + k + 2) ^ ((dOpt + dTZ) * cZero) := by
            rw [Nat.mul_pow, ← pow_mul]
    have hp2 : (2 ^ (Nat.clog 2 (tZeroFn n k + 2) + 1)) ^ cAmp ≤
        (4 * (cTZ + 2)) ^ cAmp * (n + k + 2) ^ (dTZ * cAmp) := by
      calc _ ≤ (4 * (cTZ + 2) * (n + k + 2) ^ dTZ) ^ cAmp :=
            Nat.pow_le_pow_left hlog2 _
        _ = (4 * (cTZ + 2)) ^ cAmp * (n + k + 2) ^ (dTZ * cAmp) := by
            rw [Nat.mul_pow, ← pow_mul]
    calc 2 ^ (cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) +
            cAmp * (Nat.clog 2 (tZeroFn n k + 2) + Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1))
        ≤ 2 ^ (sAmpPow + cAmp * (Nat.clog 2 (tZeroFn n k + 2) + 1) +
            cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          dsimp only [sAmpPow]
          nlinarith
      _ = 2 ^ sAmpPow *
            (2 ^ (Nat.clog 2 (tZeroFn n k + 2) + 1)) ^ cAmp *
            (2 ^ (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1)) ^ cZero := by
          rw [pow_add, pow_add,
            show cAmp * (Nat.clog 2 (tZeroFn n k + 2) + 1) =
              (Nat.clog 2 (tZeroFn n k + 2) + 1) * cAmp by ring,
            show cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) =
              (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) * cZero by ring,
            pow_mul, pow_mul, pow_mul]
      _ ≤ 2 ^ sAmpPow *
            ((4 * (cTZ + 2)) ^ cAmp * (n + k + 2) ^ (dTZ * cAmp)) *
            ((4 * (cOpt4 + cTZ + 2)) ^ cZero * (n + k + 2) ^ ((dOpt + dTZ) * cZero)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) hp1
      _ = cShiftBase * (n + k + 2) ^ dShiftBase := by
          dsimp only [cShiftBase, dShiftBase]
          rw [pow_add]
          ring
  let cKBoost : ℕ := 4 * (c_qNum * cOpt4 * cShiftBase + 1)
  let dKBoost : ℕ := d_qNum + dOpt + dShiftBase + 1
  let kBoost : ℕ → ℕ → ℕ := fun n k => cKBoost * (n + k + 2) ^ dKBoost
  have hkBoost_ge : ∀ n k, 4 * k + 3 ≤ kBoost n k := fun n k => by
    have hpow : n + k + 2 ≤ (n + k + 2) ^ dKBoost :=
      Nat.le_self_pow (by dsimp [dKBoost]; omega) _
    have hc : 4 ≤ cKBoost := by dsimp [cKBoost]; omega
    calc 4 * k + 3 ≤ 4 * (n + k + 2) := by omega
      _ ≤ cKBoost * (n + k + 2) ^ dKBoost := Nat.mul_le_mul hc hpow
  have hkBoost_prod : ∀ n k,
      4 * (k + 1) * qNum.eval n * (cOpt * (n + (4 * k + 3) + 2) ^ dOpt) *
        (cShiftBase * (n + k + 2) ^ dShiftBase) ≤ kBoost n k + 1 := by
    intro n k
    have hq := hqNum_bd n
    have ho := hOpt4_le n k
    have hpow1 : (n + 2) ^ d_qNum ≤ (n + k + 2) ^ d_qNum := Nat.pow_le_pow_left (by omega) _
    have hpowk : k + 1 ≤ n + k + 2 := by omega
    calc 4 * (k + 1) * qNum.eval n * (cOpt * (n + (4 * k + 3) + 2) ^ dOpt) *
          (cShiftBase * (n + k + 2) ^ dShiftBase)
        ≤ 4 * (n + k + 2) * (c_qNum * (n + k + 2) ^ d_qNum) *
            (cOpt4 * (n + k + 2) ^ dOpt) * (cShiftBase * (n + k + 2) ^ dShiftBase) := by
          gcongr
          exact hq.trans (Nat.mul_le_mul_left _ hpow1)
      _ = 4 * (c_qNum * cOpt4 * cShiftBase) * (n + k + 2) ^ dKBoost := by
          dsimp only [dKBoost]
          rw [pow_add, pow_add, pow_add, pow_one]
          ring
      _ ≤ kBoost n k + 1 := by
          dsimp only [kBoost, cKBoost]
          nlinarith [Nat.one_le_pow dKBoost (n + k + 2) (by omega)]
  let A : ((List Bool × ℕ) × ℕ) × ℕ → ProbComp (List Bool) := fun arg =>
    (evalA (((arg.1.1.1, arg.1.1.2), arg.1.2), kBoost arg.1.1.1.length arg.2) ·) <$>
      BitString.sampleList
        (seedLenA arg.1.1.1.length arg.1.1.2 arg.1.2 (kBoost arg.1.1.1.length arg.2))
  let encAIn := encPair (encPair (encPair encBits encUnary) encUnary) encUnary
  have hprep : ComputableInPolyTime
      (fun a : ((List Bool × ℕ) × ℕ) × ℕ =>
        (((a.1.1.1, a.1.1.2), a.1.2), kBoost a.1.1.1.length a.2))
      encAIn encAIn := by
    dsimp only [encAIn, kBoost]
    fun_prop
  refine ⟨cFinal, dFinal, A, hPPT_A.preprocess hprep, fun n ell k t ht => ?_⟩
  have ht_p0 : p0.eval n ≤ t := (hTZ_ge_p0 n k).trans ((hFinal_ge_tZero n k).trans ht)
  have ht_pL : pL.eval n ≤ t := (hTZ_ge_pL n k).trans ((hFinal_ge_tZero n k).trans ht)
  have ht_tZero : tZeroFn n k ≤ t := (hFinal_ge_tZero n k).trans ht
  have hA_good := hA_acc n t ell (kBoost n k) ht_p0
  have hOpt_k := (hOpt n (4 * k + 3)).1
  have hkBoost_inv :
      1 / ((kBoost n k + 1 : ℕ) : ℝ) ≤ 1 / (4 * ((k + 1 : ℕ) : ℝ)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have := hkBoost_ge n k
    exact_mod_cast (by omega : 4 * (k + 1) ≤ kBoost n k + 1)
  have h4k_eq : ((4 * k + 3 + 1 : ℕ) : ℝ) = 4 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h4k_eq] at hOpt_k
  let isGoodSeed (rA : List Bool) : Bool :=
    decide (∑ x : BitString n,
      (if ¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
          (evalA (((List.ofFn x, t), ell), kBoost n k) rA) then
        (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)
      else 0) ≤ ((qNum.eval n : ℕ) : ℝ) / ((kBoost n k + 1 : ℕ) : ℝ))
  let isGoodCode (x : List Bool) : Bool :=
    decide (condRK (cOpt * (n + (4 * k + 3) + 2) ^ dOpt) x (List.replicate n false) ≠ ⊤ ∧
      ((condRK (cOpt * (n + (4 * k + 3) + 2) ^ dOpt) x (List.replicate n false)).toNat : ℝ) ≤
        -Real.logb 2 (D n x).toReal +
          Real.logb 2 ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt : ℕ) : ℝ))
  have hCode_prob :
      1 - 1 / (4 * ((k + 1 : ℕ) : ℝ)) ≤ (((D n).map isGoodCode) true).toReal := by
    refine hOpt_k.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
    dsimp only [DPair]
    rw [PMF.map_comp]
    refine PMF.map_true_mono _ fun x _ hx => ?_
    simp only [Function.comp_apply, isGoodCode, pairCondProb_pairZero] at hx ⊢
    exact hx
  have hper_good : ∀ rA : List Bool, isGoodSeed rA = true →
      1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤
        (((D n).map fun x =>
          decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x
            (evalA (((x, t), ell), kBoost n k) rA))) true).toReal := by
    intro rA hrA
    simp only [isGoodSeed, decide_eq_true_eq] at hrA
    let badX (x : List Bool) : Bool :=
      decide (isGoodCode x = true ∧
        ¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x
          (evalA (((x, t), ell), kBoost n k) rA))
    have hbad_code_le :
        (((D n).map fun x => !isGoodCode x) true).toReal ≤ 1 / (4 * ((k + 1 : ℕ) : ℝ)) := by
      rw [Probability.PMF.map_not_true,
        ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith
    have hbadX_point : ∀ x : BitString n,
        (if badX (List.ofFn x) = true then (D n (List.ofFn x)).toReal else 0) ≤
          ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt *
            (cShiftBase * (n + k + 2) ^ dShiftBase) : ℕ) : ℝ) *
            (if ¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
                (evalA (((List.ofFn x, t), ell), kBoost n k) rA) then
              (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)
            else 0) := by
      intro x
      by_cases hb : badX (List.ofFn x) = true
      · have hb' := hb
        simp only [badX, decide_eq_true_eq] at hb
        rcases hb with ⟨hcode, hnotW⟩
        simp only [hb', ↓reduceIte, hnotW, not_false_eq_true]
        simp only [isGoodCode, decide_eq_true_eq] at hcode
        rcases hcode with ⟨hc_ne, hc_le⟩
        by_cases hDx : D n (List.ofFn x) = 0
        · simp only [hDx, ENNReal.toReal_zero]
          positivity
        · have hDx_supp : List.ofFn x ∈ (D n).support := hDx
          have hx_len : (List.ofFn x).length = n := List.length_ofFn
          have hDx_pos : 0 < (D n (List.ofFn x)).toReal :=
            ENNReal.toReal_pos hDx (PMF.apply_ne_top _ _)
          have hrkZ := hZero_bd n (cOpt * (n + (4 * k + 3) + 2) ^ dOpt) (List.ofFn x) (tZeroFn n k)
            (by rw [hx_len]; exact hTZ_ge_pZero n k)
          have hrkZ_ne : rk (tZeroFn n k) (List.ofFn x) ≠ ⊤ :=
            ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hc_ne, ENat.natCast_ne_top _⟩) hrkZ
          have hrk_lam : rkAt (lam : ℝ) t (List.ofFn x) ≤
              rk (tZeroFn n k) (List.ofFn x) +
                (cAmp * (Nat.clog 2 (tZeroFn n k + 2) + Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1) :
                  ℕ) := by
            by_cases h23 : (lam : ℝ) ≤ 2 / 3
            · calc rkAt (lam : ℝ) t (List.ofFn x)
                  ≤ rkAt (2 / 3) t (List.ofFn x) := condRKAt_mono_lam h23 _ _ _
                _ ≤ rk (tZeroFn n k) (List.ofFn x) := condRKAt_anti_time (2 / 3) _ _ ht_tZero
                _ ≤ _ := le_self_add
            · push Not at h23
              set k0 := (rk (tZeroFn n k) (List.ofFn x)).toNat
              have hk0_eq : rk (tZeroFn n k) (List.ofFn x) = (k0 : ℕ∞) :=
                (ENat.natCast_toNat hrkZ_ne).symm
              have hk0_le : k0 ≤ n + cL := by
                have hlen : rk (tZeroFn n k) (List.ofFn x) ≤ ((n + cL : ℕ) : ℕ∞) := by
                  calc rk (tZeroFn n k) (List.ofFn x)
                      ≤ condRKAt 1 (tZeroFn n k) (List.ofFn x) [] :=
                        condRKAt_mono_lam (by norm_num) _ _ _
                    _ ≤ ((List.ofFn x).length + cL : ℕ) :=
                        hlen_rk _ _ _ (by rw [hx_len]; exact (hTZ_ge_pL n k))
                    _ = ((n + cL : ℕ) : ℕ∞) := by rw [hx_len]
                rw [hk0_eq] at hlen
                exact_mod_cast hlen
              have hamp := hAmp_bd (List.ofFn x) (tZeroFn n k) qAmp k0 hqAmp_ge1 (le_of_eq hk0_eq)
              have ht_amp : pAmp.eval (tZeroFn n k + Nat.clog 2 qAmp + k0) ≤ t :=
                (hFinal_ge_pAmp n k k0 hk0_le).trans ht
              calc rkAt (lam : ℝ) t (List.ofFn x)
                  ≤ rkAt (1 - 1 / (qAmp : ℝ)) t (List.ofFn x) :=
                    condRKAt_mono_lam hlam_le_qAmp _ _ _
                _ ≤ rkAt (1 - 1 / (qAmp : ℝ)) (pAmp.eval (tZeroFn n k + Nat.clog 2 qAmp + k0))
                      (List.ofFn x) := condRKAt_anti_time _ _ _ ht_amp
                _ ≤ k0 + (cAmp * (Nat.clog 2 (tZeroFn n k + 2) +
                      Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1) : ℕ) := hamp
                _ = rk (tZeroFn n k) (List.ofFn x) + _ := by rw [hk0_eq]
          have htotal_enat : rkAt (lam : ℝ) t (List.ofFn x) ≤
              condRK (cOpt * (n + (4 * k + 3) + 2) ^ dOpt) (List.ofFn x) (List.replicate n false) +
                ((cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) +
                  cAmp * (Nat.clog 2 (tZeroFn n k + 2) + Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1) :
                  ℕ) : ℕ∞) := by
            calc rkAt (lam : ℝ) t (List.ofFn x)
                ≤ rk (tZeroFn n k) (List.ofFn x) + _ := hrk_lam
              _ ≤ (condRK _ _ _ + _) + _ := add_le_add hrkZ le_rfl
              _ = condRK _ _ _ + _ := by rw [add_assoc, ← Nat.cast_add]
          have hrk_ne : rkAt (lam : ℝ) t (List.ofFn x) ≠ ⊤ :=
            ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hc_ne, ENat.natCast_ne_top _⟩) htotal_enat
          have htotal_nat : (rkAt (lam : ℝ) t (List.ofFn x)).toNat ≤
              (condRK (cOpt * (n + (4 * k + 3) + 2) ^ dOpt) (List.ofFn x)
                (List.replicate n false)).toNat +
                (cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) +
                  cAmp * (Nat.clog 2 (tZeroFn n k + 2) + Nat.clog 2 (Nat.clog 2 qAmp + 2) +
                    1)) := by
            rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrk_ne, Nat.cast_add,
              ENat.natCast_toNat hc_ne]
            exact htotal_enat
          have htotal_real : ((rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℝ) ≤
              -Real.logb 2 (D n (List.ofFn x)).toReal +
                Real.logb 2 ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt : ℕ) : ℝ) +
                ((cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) +
                  cAmp * (Nat.clog 2 (tZeroFn n k + 2) + Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1) :
                  ℕ) : ℝ) := by
            have h1 : ((rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℝ) ≤
                ((condRK (cOpt * (n + (4 * k + 3) + 2) ^ dOpt) (List.ofFn x)
                  (List.replicate n false)).toNat : ℝ) +
                  ((cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) +
                    cAmp * (Nat.clog 2 (tZeroFn n k + 2) + Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1) :
                    ℕ) : ℝ) := by exact_mod_cast htotal_nat
            linarith
          have hpow_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) htotal_real
          have h2_log : (2 : ℝ) ^ (-Real.logb 2 (D n (List.ofFn x)).toReal) =
              ((D n (List.ofFn x)).toReal)⁻¹ := by
            rw [Real.rpow_neg (by norm_num),
              Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hDx_pos]
          have h2_opt : (2 : ℝ) ^ (Real.logb 2 ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt : ℕ) : ℝ)) =
              ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt : ℕ) : ℝ) :=
            Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (by
              have : 0 < cOpt * (n + (4 * k + 3) + 2) ^ dOpt :=
                Nat.mul_pos hcOpt_pos (by positivity)
              exact_mod_cast this)
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), h2_log, h2_opt,
            Real.rpow_natCast, Real.rpow_natCast] at hpow_le
          have hDx_le : (D n (List.ofFn x)).toReal ≤
              ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt : ℕ) : ℝ) *
              (2 : ℝ) ^ (cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) +
                cAmp * (Nat.clog 2 (tZeroFn n k + 2) + Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1)) *
              (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ) := by
            have hmul := mul_le_mul_of_nonneg_left hpow_le hDx_pos.le
            have hmul2 := mul_le_mul_of_nonneg_right hmul (by positivity :
              0 ≤ (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ))
            have hcancel1 : (D n (List.ofFn x)).toReal * ((D n (List.ofFn x)).toReal)⁻¹ = 1 :=
              mul_inv_cancel₀ hDx_pos.ne'
            have hcancel2 : (2 : ℝ) ^ (rkAt (lam : ℝ) t (List.ofFn x)).toNat *
                (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ) = 1 := by
              rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
            calc (D n (List.ofFn x)).toReal
                ≤ (D n (List.ofFn x)).toReal *
                    ((2 : ℝ) ^ (rkAt (lam : ℝ) t (List.ofFn x)).toNat *
                    (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)) := by
                  rw [hcancel2, mul_one]
              _ = ((D n (List.ofFn x)).toReal *
                    (2 : ℝ) ^ (rkAt (lam : ℝ) t (List.ofFn x)).toNat) *
                    (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ) := by ring
              _ ≤ ((D n (List.ofFn x)).toReal * (((D n (List.ofFn x)).toReal)⁻¹ *
                    ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt : ℕ) : ℝ) *
                    (2 : ℝ) ^ (cZero * (Nat.clog 2
                      (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) +
                      cAmp * (Nat.clog 2 (tZeroFn n k + 2) +
                        Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1)))) *
                    (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ) := hmul2
              _ = ((D n (List.ofFn x)).toReal * ((D n (List.ofFn x)).toReal)⁻¹) *
                    (((cOpt * (n + (4 * k + 3) + 2) ^ dOpt : ℕ) : ℝ) *
                    (2 : ℝ) ^ (cZero * (Nat.clog 2
                      (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) + 1) +
                      cAmp * (Nat.clog 2 (tZeroFn n k + 2) +
                        Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1)) *
                    (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)) := by ring
              _ = _ := by rw [hcancel1, one_mul]
          refine hDx_le.trans ?_
          have hsh : (2 : ℝ) ^ (cZero * (Nat.clog 2 (cOpt * (n + (4 * k + 3) + 2) ^ dOpt + n + 2) +
              1) + cAmp * (Nat.clog 2 (tZeroFn n k + 2) + Nat.clog 2 (Nat.clog 2 qAmp + 2) + 1)) ≤
              ((cShiftBase * (n + k + 2) ^ dShiftBase : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast]
            exact hShift_bound n k
          rw [Nat.cast_mul (cOpt * (n + (4 * k + 3) + 2) ^ dOpt)
            (cShiftBase * (n + k + 2) ^ dShiftBase)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsh (Nat.cast_nonneg _)) (zpow_nonneg (by norm_num) _)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> positivity
    have hbadX_prob : (((D n).map badX) true).toReal ≤ 1 / (4 * ((k + 1 : ℕ) : ℝ)) := by
      have hmap_sum : (((D n).map badX) true).toReal =
          ∑ x : BitString n,
            (if badX (List.ofFn x) = true then (D n (List.ofFn x)).toReal else 0) := by
        have hcomp : (D n).map badX = ((D n).map (BitString.ofList n)).map fun u =>
            badX (List.ofFn u) := by
          rw [PMF.map_comp]
          refine Probability.PMF.map_congr_on_support _ _ _ fun x hx => ?_
          have hlen : x.length = n := hD.support_len n x hx
          rw [Function.comp_apply, BitString.ofFn_ofList hlen]
        have hsum_pre : ∀ u : BitString n,
            ((D n).map (BitString.ofList n) u).toReal = (D n (List.ofFn u)).toReal := by
          intro u
          rw [PMF.map_apply,
            ENNReal.tsum_toReal_eq (fun _ => by
              split_ifs
              · exact PMF.apply_ne_top _ _
              · simp),
            tsum_eq_single (List.ofFn u)]
          · simp [BitString.ofList_ofFn]
          · intro x hne
            split_ifs with heq
            · by_cases hx_supp : x ∈ (D n).support
              · exfalso
                apply hne
                have hlen : x.length = n := hD.support_len n x hx_supp
                calc x = List.ofFn (BitString.ofList n x) := (BitString.ofFn_ofList hlen).symm
                  _ = List.ofFn u := by rw [← heq]
              · simp [(PMF.apply_eq_zero_iff _ _).mpr hx_supp]
            · rfl
        rw [hcomp, PMF.map_apply,
          ENNReal.tsum_toReal_eq (fun _ => by
            split_ifs
            · exact PMF.apply_ne_top _ _
            · simp),
          tsum_fintype]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : badX (List.ofFn u) = true
        · rw [hu]
          simp only [↓reduceIte]
          exact hsum_pre u
        · have hF : badX (List.ofFn u) = false := Bool.eq_false_iff.mpr hu
          rw [hF]
          simp
      rw [hmap_sum]
      calc ∑ x : BitString n, (if badX (List.ofFn x) = true then (D n (List.ofFn x)).toReal else 0)
          ≤ ∑ x : BitString n,
              ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt *
                (cShiftBase * (n + k + 2) ^ dShiftBase) : ℕ) : ℝ) *
                (if ¬ IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t (List.ofFn x)
                    (evalA (((List.ofFn x, t), ell), kBoost n k) rA) then
                  (2 : ℝ) ^ (-(rkAt (lam : ℝ) t (List.ofFn x)).toNat : ℤ)
                else 0) := Finset.sum_le_sum fun x _ => hbadX_point x
        _ ≤ ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt *
                (cShiftBase * (n + k + 2) ^ dShiftBase) : ℕ) : ℝ) *
              (((qNum.eval n : ℕ) : ℝ) / ((kBoost n k + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left hrA (by positivity)
        _ ≤ 1 / (4 * ((k + 1 : ℕ) : ℝ)) := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            have hkp : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) * ((qNum.eval n : ℕ) : ℝ) *
                ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt : ℕ) : ℝ) *
                ((cShiftBase * (n + k + 2) ^ dShiftBase : ℕ) : ℝ) ≤
                ((kBoost n k + 1 : ℕ) : ℝ) := by exact_mod_cast hkBoost_prod n k
            calc ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt *
                    (cShiftBase * (n + k + 2) ^ dShiftBase) : ℕ) : ℝ) *
                    ((qNum.eval n : ℕ) : ℝ) * (4 * ((k + 1 : ℕ) : ℝ))
                = 4 * ((k + 1 : ℕ) : ℝ) * ((qNum.eval n : ℕ) : ℝ) *
                    ((cOpt * (n + (4 * k + 3) + 2) ^ dOpt : ℕ) : ℝ) *
                    ((cShiftBase * (n + k + 2) ^ dShiftBase : ℕ) : ℝ) := by
                  push_cast; ring
              _ ≤ ((kBoost n k + 1 : ℕ) : ℝ) := hkp
    have hfail_le :
        (((D n).map fun x =>
          !decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x
            (evalA (((x, t), ell), kBoost n k) rA))) true).toReal ≤
          1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      have hmono :
          ((D n).map fun x =>
            !decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x
              (evalA (((x, t), ell), kBoost n k) rA))) true ≤
          ((D n).map fun x => !isGoodCode x) true + ((D n).map badX) true := by
        rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
        refine tsum_le_tsum fun x => ?_
        by_cases hc : isGoodCode x = true
        · simp [badX, hc]
        · have hF : isGoodCode x = false := Bool.eq_false_iff.mpr hc
          simp [badX, hF]
          split_ifs <;> simp
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hmono
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hto
      have hsum : 1 / (4 * ((k + 1 : ℕ) : ℝ)) + 1 / (4 * ((k + 1 : ℕ) : ℝ)) =
          1 / (2 * ((k + 1 : ℕ) : ℝ)) := by ring
      linarith
    rw [Probability.PMF.map_not_true,
      ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one] at hfail_le
    linarith
  have hgood_seed_prob :
      1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤
        (((BitString.uniformList (seedLenA n t ell (kBoost n k))).map isGoodSeed) true).toReal := by
    have h1 : 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 - 1 / ((kBoost n k + 1 : ℕ) : ℝ) := by
      have hk := hkBoost_ge n k
      have hk_inv : 1 / ((kBoost n k + 1 : ℕ) : ℝ) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * (k + 1) ≤
          kBoost n k + 1))
      linarith
    exact h1.trans hA_good
  have hbind_eq :
      (((D n).bind fun x =>
        (ProbComp.eval (A (((x, t), ell), k))).map fun p =>
          decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x p)) true).toReal =
      (((BitString.uniformList (seedLenA n t ell (kBoost n k))).bind fun rA =>
        (D n).map fun x =>
          decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x
            (evalA (((x, t), ell), kBoost n k) rA))) true).toReal := by
    congr 1
    have hleft :
        ((D n).bind fun x =>
          (ProbComp.eval (A (((x, t), ell), k))).map fun p =>
            decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x p)) =
        ((D n).bind fun x =>
          (BitString.uniformList (seedLenA n t ell (kBoost n k))).map fun rA =>
            decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x
              (evalA (((x, t), ell), kBoost n k) rA))) := by
      refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      dsimp only [A]
      rw [ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp, hD.support_len n x hx]
      rfl
    rw [hleft]
    exact congrArg (· true) (PMF.bind_comm (D n)
      (BitString.uniformList (seedLenA n t ell (kBoost n k)))
      (fun x rA => PMF.pure (decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x
        (evalA (((x, t), ell), kBoost n k) rA)))))
  rw [hbind_eq, PMF.bind_apply,
    ENNReal.tsum_toReal_eq (fun _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have hprod_lb :
      (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ))) *
        (((BitString.uniformList (seedLenA n t ell (kBoost n k))).map isGoodSeed) true).toReal ≤
      ∑' rA,
        ((BitString.uniformList (seedLenA n t ell (kBoost n k)) rA) *
          (((D n).map fun x =>
            decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x
              (evalA (((x, t), ell), kBoost n k) rA))) true)).toReal := by
    have htsum_good :
        (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ))) *
          (((BitString.uniformList (seedLenA n t ell (kBoost n k))).map isGoodSeed) true).toReal =
        ∑' rA,
          if isGoodSeed rA = true then
            (BitString.uniformList (seedLenA n t ell (kBoost n k)) rA).toReal *
              (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)))
          else 0 := by
      rw [PMF.map_apply,
        ENNReal.tsum_toReal_eq (fun _ => by split_ifs <;> simp [PMF.apply_ne_top]), ← tsum_mul_left]
      refine tsum_congr fun rA => ?_
      by_cases hg : isGoodSeed rA = true
      · simp [hg, mul_comm]
      · simp [hg]
    rw [htsum_good]
    refine Summable.tsum_le_tsum (fun rA => ?_) ?_ ?_
    · rw [ENNReal.toReal_mul]
      by_cases hg : isGoodSeed rA = true
      · simp only [hg, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hper_good rA hg) ENNReal.toReal_nonneg
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · refine Summable.of_nonneg_of_le (fun rA => by
        split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg (by
            have : 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
            linarith)
        · exact le_rfl) (fun rA => by
        split_ifs
        · exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity))
            ENNReal.toReal_nonneg).trans_eq (mul_one _)
        · exact ENNReal.toReal_nonneg) (Cslib.Probability.PMF.summable_toReal _)
    · refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun rA => by
        rw [ENNReal.toReal_mul]
        exact (mul_le_mul_of_nonneg_left (PMF.toReal_apply_le_one _ _)
          ENNReal.toReal_nonneg).trans_eq (mul_one _))
        (Cslib.Probability.PMF.summable_toReal _)
  have hsq :
      1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
        (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ))) * (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have heq : (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ))) * (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ))) =
        1 - 1 / ((k + 1 : ℕ) : ℝ) + (1 / (2 * ((k + 1 : ℕ) : ℝ))) ^ 2 := by
      field_simp [hk1_pos.ne']
      ring
    rw [heq]
    linarith [sq_nonneg (1 / (2 * ((k + 1 : ℕ) : ℝ)))]
  have hcoef_nn : (0 : ℝ) ≤ 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
  exact hsq.trans ((mul_le_mul_of_nonneg_left hgood_seed_prob hcoef_nn).trans hprod_lb)

/-- `(2) → (3)` in `Theorem \ref{t:owf-rKt-formal}` (`sec_avghardness.tex:119`):
empirical Chernoff testing turns an average-case `λ-Search-MINrKT` algorithm into an
average-case `λ-MINrKT` decider. -/
private theorem owfRkt_two_to_three
    (h2 : ∀ (lam : ℚ), 0 ≤ lam → lam < 1 → ∀ {D : ℕ → PMF (List Bool)}, PolySamplable D id →
      ∃ (c d : ℕ) (A : ((List Bool × ℕ) × ℕ) × ℕ → ProbComp (List Bool)),
        IsPPTOn (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encBits A ∧
        ∀ n ell k t : ℕ, c * (n + k + 2) ^ d ≤ t →
          1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
            (((D n).bind fun x =>
              (ProbComp.eval (A (((x, t), ell), k))).map fun p =>
                @decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x p)
                  (Classical.propDecidable _)) true).toReal) :
    ∀ (lam : ℚ), 0 ≤ lam → lam < 1 → ∀ {D : ℕ → PMF (List Bool)}, PolySamplable D id →
      ∃ (c d : ℕ) (A : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ → ProbComp Bool),
        IsPPTOn
          (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encUnary)
          encBool A ∧
        ∀ n s ell k t : ℕ, c * (n + k + 2) ^ d ≤ t →
          1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
            (((D n).bind fun x =>
              (ProbComp.eval (A ((((x, s), t), ell), k))).map fun ans =>
                @decide (DecidesMinRKT (lam : ℝ) x s t ell ans)
                  (Classical.propDecidable _)) true).toReal := by
  classical
  intro lam hlam0 hlam1 D hD
  obtain ⟨c2, d2, A2, hA2_ppt, hA2_acc⟩ := h2 lam hlam0 hlam1 hD
  let aNum : ℕ := lam.num.natAbs
  let bDen : ℕ := lam.den
  have hb_pos : 0 < bDen := lam.pos
  have ha_eq : (lam : ℝ) = (aNum : ℝ) / (bDen : ℝ) := by
    have hnn : 0 ≤ lam.num := Rat.num_nonneg.mpr hlam0
    have hnum : (aNum : ℤ) = lam.num := Int.natAbs_of_nonneg hnn
    rw [Rat.cast_def, ← hnum]
    rfl
  let testFn : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool → List Bool → Bool :=
    fun arg r =>
      let x := arg.1.1.1.1.1
      let t := arg.1.1.1.2
      let ell := arg.1.1.2
      let k := arg.1.2
      let p := arg.2
      let T := 512 * (ell + 1) ^ 2 * (k + 5)
      let w := r.take (T * t)
      let cnt := (BitString.listRows T t w).countP fun ri =>
        (condRandRunFor p [] ri t).elim false (fun out => out == x)
      decide (4 * aNum * (ell + 1) * T ≤ 4 * bDen * (ell + 1) * cnt + 3 * bDen * T)
  let A3 : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ → ProbComp Bool := fun arg => do
    let x := arg.1.1.1.1
    let t := arg.1.1.2
    let ell := arg.1.2
    let k := arg.2
    let p ← A2 (((x, t), 2 * ell + 1), 2 * k + 1)
    if p.length ≤ arg.1.1.1.2 then
      (testFn (arg, p) ·) <$> BitString.sampleList (512 * (ell + 1) ^ 2 * (k + 5) * t)
    else
      pure false
  let encArg := encPair (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encUnary
  have hA3_ppt : IsPPTOn encArg encBool A3 := by
    have hprep : ComputableInPolyTime
        (fun arg : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ =>
          (((arg.1.1.1.1, arg.1.1.2), 2 * arg.1.2 + 1), 2 * arg.2 + 1))
        encArg (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) := by
      dsimp only [encArg]
      fun_prop
    refine IsPPTOn.bind_with (hA2_ppt.preprocess hprep) ?_
    let encAP := encPair encArg encBits
    have hcond : ComputableInPolyTime
        (fun ap : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool => decide (ap.2.length ≤
          ap.1.1.1.1.2))
        encAP encBool := by
      have hl : ComputableInPolyTime
          (fun ap : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool => ap.2.length)
          encAP encUnary := by
        exact (ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.snd encArg encBits)
      have hs : ComputableInPolyTime
          (fun ap : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool => ap.1.1.1.1.2)
          encAP encUnary := by dsimp only [encAP, encArg]; fun_prop
      exact ComputableInPolyTime.unary_le' hl hs
    have hcount_in : ComputableInPolyTime
        (fun ap : ((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool =>
          512 * (ap.1.1.2 + 1) ^ 2 * (ap.1.2 + 5) * ap.1.1.1.2) encAP encUnary := by
      dsimp only [encAP, encArg]
      fun_prop
    have htest_poly : ComputableInPolyTime (fun apr => testFn apr.1 apr.2)
        (encPair encAP encBits) encBool := by
      let encIn := encPair encAP encBits
      have harg := ComputableInPolyTime.fst encAP encBits
      have hr := ComputableInPolyTime.snd encAP encBits
      have hx : ComputableInPolyTime
          (fun apr : (((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool => apr.1.1.1.1.1.1)
          encIn encBits := by dsimp only [encIn, encAP, encArg]; fun_prop
      have hp : ComputableInPolyTime
          (fun apr : (((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool => apr.1.2)
          encIn encBits := by dsimp only [encIn, encAP, encArg]; fun_prop
      have ht : ComputableInPolyTime
          (fun apr : (((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool => apr.1.1.1.1.2)
          encIn encUnary := by dsimp only [encIn, encAP, encArg]; fun_prop
      have hell : ComputableInPolyTime
          (fun apr : (((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool => apr.1.1.1.2)
          encIn encUnary := by dsimp only [encIn, encAP, encArg]; fun_prop
      have hT : ComputableInPolyTime
          (fun apr : (((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool =>
            512 * (apr.1.1.1.2 + 1) ^ 2 * (apr.1.1.2 + 5))
          encIn encUnary := by dsimp only [encIn, encAP, encArg]; fun_prop
      have hseed : ComputableInPolyTime
          (fun apr : (((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool =>
            512 * (apr.1.1.1.2 + 1) ^ 2 * (apr.1.1.2 + 5) * apr.1.1.1.1.2)
          encIn encUnary := ComputableInPolyTime.unary_mul.comp (hT.prod ht)
      have hw := ComputableInPolyTime.bitsTakeWithInput hr hseed
      have hrows := ComputableInPolyTime.bitsRowsWithInput hT ht hw
      let predFn :
          ((((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool) → List Bool → Bool :=
        fun apr ri =>
          (condRandRunFor apr.1.2 [] ri apr.1.1.1.1.2).elim false
            (fun out => out == apr.1.1.1.1.1.1)
      have hpred : ComputableInPolyTime (fun qri => predFn qri.1 qri.2)
          (encPair encIn encBits) encBool := by
        let encR := encPair encIn encBits
        have r_apr := ComputableInPolyTime.fst encIn encBits
        have r_ri := ComputableInPolyTime.snd encIn encBits
        have r_nil : ComputableInPolyTime
            (fun _ : ((((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool) × List Bool =>
              ([] : List Bool)) encR encBits := ComputableInPolyTime.const []
        have hrun := ComputableInPolyTime.of_enc_eq
          (computableInPolyTime_condRandRunFor.comp
            ((((hp.comp r_apr).prod r_nil).prod r_ri).prod (ht.comp r_apr)))
          (fun _ => rfl)
        have hsome := ComputableInPolyTime.beq (ComputableInPolyTime.snd encR encBits)
          ((hx.comp r_apr).comp (ComputableInPolyTime.fst encR encBits))
        exact ComputableInPolyTime.optionElimWithInput hrun (ComputableInPolyTime.const false) hsome
      have hcnt := ComputableInPolyTime.countPWithInput (test := predFn) hrows hpred
      have hlhs : ComputableInPolyTime
          (fun apr : (((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool =>
            4 * aNum * (apr.1.1.1.2 + 1) * (512 * (apr.1.1.1.2 + 1) ^ 2 * (apr.1.1.2 + 5)))
          encIn encUnary := by
        have h4a := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (4 * aNum))
          (ComputableInPolyTime.unary_add' hell (ComputableInPolyTime.const 1))
        exact ComputableInPolyTime.unary_mul' h4a hT
      have hrhs : ComputableInPolyTime
          (fun apr : (((((List Bool × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × List Bool =>
            4 * bDen * (apr.1.1.1.2 + 1) *
              ((BitString.listRows (512 * (apr.1.1.1.2 + 1) ^ 2 * (apr.1.1.2 + 5)) apr.1.1.1.1.2
                (apr.2.take (512 * (apr.1.1.1.2 + 1) ^ 2 * (apr.1.1.2 + 5) * apr.1.1.1.1.2))).countP
                (fun ri =>
                  (condRandRunFor apr.1.2 [] ri apr.1.1.1.1.2).elim false
                    (fun out => out == apr.1.1.1.1.1.1))) +
              3 * bDen * (512 * (apr.1.1.1.2 + 1) ^ 2 * (apr.1.1.2 + 5)))
          encIn encUnary := by
        have h4b := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (4 * bDen))
          (ComputableInPolyTime.unary_add' hell (ComputableInPolyTime.const 1))
        exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' h4b hcnt)
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (3 * bDen)) hT)
      exact ComputableInPolyTime.unary_le' hlhs hrhs
    exact IsPPTOn.ite hcond (IsPPTOn.of_seeded hcount_in htest_poly)
      (ComputableInPolyTime.isPPTOn (ComputableInPolyTime.const false))
  refine ⟨c2 * 2 ^ d2, d2, A3, hA3_ppt, fun n s ell k t ht => ?_⟩
  have ht2 : c2 * (n + (2 * k + 1) + 2) ^ d2 ≤ t := by
    have h1 : n + (2 * k + 1) + 2 ≤ 2 * (n + k + 2) := by omega
    calc c2 * (n + (2 * k + 1) + 2) ^ d2
        ≤ c2 * (2 * (n + k + 2)) ^ d2 := Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left h1 _)
      _ = (c2 * 2 ^ d2) * (n + k + 2) ^ d2 := by rw [Nat.mul_pow, ← mul_assoc]
      _ ≤ t := ht
  have h2_good := hA2_acc n (2 * ell + 1) (2 * k + 1) t ht2
  let T : ℕ := 512 * (ell + 1) ^ 2 * (k + 5)
  let ε : ℝ := 1 / (4 * ((ell + 1 : ℕ) : ℝ))
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ 4 * (ell + 1))
  have htest_good : ∀ (x p : List Bool),
      IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 + 1 : ℕ) : ℝ)) t x p →
      1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤
        (((if p.length ≤ s then
            (BitString.uniformList (T * t)).map fun r => testFn (((((x, s), t), ell), k), p) r
          else PMF.pure false).map fun ans =>
          decide (DecidesMinRKT (lam : ℝ) x s t ell ans)) true).toReal := by
    intro x p hpW
    let pred : List Bool → Bool := fun r =>
      (condRandRunFor p [] r t).elim false (fun out => out == x)
    have hprob_eq : (((BitString.uniformList t).map pred) true).toReal = randProb p [] t x := by
      rw [randProb_eq]
      have hmap : (BitString.uniformList t).map pred =
          (BitString.uniformList t).map fun r => decide (condRandRunFor p [] r t = some x) := by
        congr 1
        ext ri
        dsimp only [pred]
        cases condRandRunFor p [] ri t with
        | none => simp
        | some _ =>
          simp only [Option.elim_some]
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Option.some.injEq]
      rw [hmap]
    have htail := listRows_additive_tail T t pred hε0 hε1
    rw [hprob_eq] at htail
    have htwo_exp : 2 * Real.exp (-((T : ℝ) * ε ^ 2 / 8)) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      have hexp_eq : -((T : ℝ) * ε ^ 2 / 8) = -4 * ((k + 5 : ℕ) : ℝ) := by
        have h1 : ((ell + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [ε, T]
        push_cast
        field_simp [h1]
        ring
      rw [hexp_eq]
      exact two_mul_exp_neg_k_add_five_le k
    have herr_le :
        (((BitString.uniformList (T * t)).map fun r =>
          decide (ε * (T : ℝ) ≤
            |(((BitString.listRows T t (r.take (T * t))).countP pred : ℕ) : ℝ) -
              randProb p [] t x * (T : ℝ)|)) true).toReal ≤
          1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      have hsupp : ((BitString.uniformList (T * t)).map fun r =>
            decide (ε * (T : ℝ) ≤
              |(((BitString.listRows T t (r.take (T * t))).countP pred : ℕ) : ℝ) -
                randProb p [] t x * (T : ℝ)|)) =
          ((BitString.uniformList (T * t)).map fun r =>
            decide (ε * (T : ℝ) ≤
              |(((BitString.listRows T t r).countP pred : ℕ) : ℝ) -
                randProb p [] t x * (T : ℝ)|)) := by
        refine Probability.PMF.map_congr_on_support _ _ _ fun r hr => ?_
        have hlen := BitString.length_of_mem_support_uniformList hr
        rw [List.take_of_length_le hlen.le]
      rw [hsupp]
      exact htail.trans htwo_exp
    have hnot_dec_le :
        (((if p.length ≤ s then
            (BitString.uniformList (T * t)).map fun r => testFn (((((x, s), t), ell), k), p) r
          else PMF.pure false).map fun ans =>
          decide (¬ DecidesMinRKT (lam : ℝ) x s t ell ans)) true).toReal ≤
          1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      by_cases hps : p.length ≤ s
      · simp only [hps, ↓reduceIte, PMF.map_comp, Function.comp_def]
        refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (PMF.map_true_mono _ fun r _ hr => ?_)).trans
          herr_le
        simp only [decide_eq_true_eq] at hr ⊢
        have hb_r : (0 : ℝ) < bDen := Nat.cast_pos.mpr hb_pos
        have hell_r : (0 : ℝ) < ((ell + 1 : ℕ) : ℝ) := by positivity
        have hT_r : (0 : ℝ) < (T : ℝ) := by positivity
        by_cases htest_val : testFn (((((x, s), t), ell), k), p) r = true
        · have hno : MinRKTNo (lam : ℝ) x s t ell := by
            by_contra hnot_no
            apply hr
            refine ⟨fun _ => htest_val, fun hno' => absurd hno' hnot_no⟩
          have hprob_lt : randProb p [] t x < (lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ) := by
            by_contra hge
            push Not at hge
            have hrk_le : rkAt ((lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ)) t x ≤ s :=
              (condRKAt_le_length hge).trans (Nat.cast_le.mpr hps)
            exact absurd hrk_le (not_le.mpr hno)
          dsimp only [testFn, pred] at htest_val
          simp only [decide_eq_true_eq] at htest_val
          have hreal_test :
              (lam : ℝ) - 3 / (4 * ((ell + 1 : ℕ) : ℝ)) ≤
                (((BitString.listRows T t (r.take (T * t))).countP pred : ℕ) : ℝ) / (T : ℝ) := by
            have h1 : ((4 * aNum * (ell + 1) * T : ℕ) : ℝ) ≤
                ((4 * bDen * (ell + 1) * ((BitString.listRows T t (r.take (T * t))).countP pred) +
                  3 * bDen * T : ℕ) : ℝ) := by exact_mod_cast htest_val
            rw [ha_eq, le_div_iff₀ hT_r, div_sub_div _ _ hb_r.ne' (by positivity),
              div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            push_cast at h1 ⊢
            linarith
          have hgap : ε * (T : ℝ) ≤
              (((BitString.listRows T t (r.take (T * t))).countP pred : ℕ) : ℝ) -
                randProb p [] t x * (T : ℝ) := by
            have h3 : ε * (T : ℝ) =
                ((lam : ℝ) - 3 / (4 * ((ell + 1 : ℕ) : ℝ))) * (T : ℝ) -
                  ((lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ)) * (T : ℝ) := by
              dsimp only [ε]; ring
            have h1 := (le_div_iff₀ hT_r).mp hreal_test
            have h2 := mul_lt_mul_of_pos_right hprob_lt hT_r
            linarith
          exact hgap.trans (le_abs_self _)
        · have htest_false : testFn (((((x, s), t), ell), k), p) r = false :=
            Bool.eq_false_iff.mpr htest_val
          have hyes : MinRKTYes (lam : ℝ) x s t ell := by
            by_contra hnot_yes
            apply hr
            refine ⟨fun hy => absurd hy hnot_yes, fun _ => htest_false⟩
          have hprob_ge : (lam : ℝ) - 1 / (2 * ((ell + 1 : ℕ) : ℝ)) ≤ randProb p [] t x := by
            convert hpW.2 using 2
            push_cast
            ring
          dsimp only [testFn, pred] at htest_false
          simp only [decide_eq_false_iff_not, not_le] at htest_false
          have hreal_test :
              (((BitString.listRows T t (r.take (T * t))).countP pred : ℕ) : ℝ) / (T : ℝ) <
                (lam : ℝ) - 3 / (4 * ((ell + 1 : ℕ) : ℝ)) := by
            have h1 : ((4 * bDen * (ell +
              1) * ((BitString.listRows T t (r.take (T * t))).countP pred) +
                3 * bDen * T : ℕ) : ℝ) < ((4 * aNum * (ell + 1) * T : ℕ) : ℝ) := by
              exact_mod_cast htest_false
            rw [ha_eq, div_lt_iff₀ hT_r, div_sub_div _ _ hb_r.ne' (by positivity),
              div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
            push_cast at h1 ⊢
            linarith
          have hgap : ε * (T : ℝ) ≤
              randProb p [] t x * (T : ℝ) -
                (((BitString.listRows T t (r.take (T * t))).countP pred : ℕ) : ℝ) := by
            have h3 : ε * (T : ℝ) =
                ((lam : ℝ) - 1 / (2 * ((ell + 1 : ℕ) : ℝ))) * (T : ℝ) -
                  ((lam : ℝ) - 3 / (4 * ((ell + 1 : ℕ) : ℝ))) * (T : ℝ) := by
              dsimp only [ε]; ring
            have h1 := (div_lt_iff₀ hT_r).mp hreal_test
            have h2 := mul_le_mul_of_nonneg_right hprob_ge hT_r.le
            linarith
          calc ε * (T : ℝ)
              ≤ randProb p [] t x * (T : ℝ) -
                  (((BitString.listRows T t (r.take (T * t))).countP pred : ℕ) : ℝ) := hgap
            _ = -((((BitString.listRows T t (r.take (T * t))).countP pred : ℕ) : ℝ) -
                  randProb p [] t x * (T : ℝ)) := by ring
            _ ≤ _ := neg_le_abs _
      · have hnot_yes : ¬ MinRKTYes (lam : ℝ) x s t ell := fun hyes => by
          have hlen : (p.length : ℕ∞) ≤ (s : ℕ∞) := hpW.1.trans hyes
          exact hps (Nat.cast_le.mp hlen)
        have hdec : DecidesMinRKT (lam : ℝ) x s t ell false :=
          ⟨fun hy => absurd hy hnot_yes, fun _ => rfl⟩
        have hfalse :
            ((PMF.pure false).map fun ans =>
              decide (¬ DecidesMinRKT (lam : ℝ) x s t ell ans)) true = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          simp [hdec]
        simp only [hps, ↓reduceIte, hfalse, ENNReal.toReal_zero]
        positivity
    have hc := Probability.PMF.map_not_true
      (if p.length ≤ s then
        (BitString.uniformList (T * t)).map fun r => testFn (((((x, s), t), ell), k), p) r
      else PMF.pure false)
      (fun ans => decide (DecidesMinRKT (lam : ℝ) x s t ell ans))
    have hcompl :
        ((if p.length ≤ s then
          (BitString.uniformList (T * t)).map fun r => testFn (((((x, s), t), ell), k), p) r
        else PMF.pure false).map fun ans =>
          decide (¬ DecidesMinRKT (lam : ℝ) x s t ell ans)) =
        ((if p.length ≤ s then
          (BitString.uniformList (T * t)).map fun r => testFn (((((x, s), t), ell), k), p) r
        else PMF.pure false).map fun ans =>
          !decide (DecidesMinRKT (lam : ℝ) x s t ell ans)) := by
      congr 1 with ans : 1
    rw [hcompl, hc, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one] at hnot_dec_le
    linarith
  let totalFail :=
    ((D n).bind fun x =>
      (ProbComp.eval (A3 ((((x, s), t), ell), k))).map fun ans =>
        decide (¬ DecidesMinRKT (lam : ℝ) x s t ell ans))
  have hfail_split :
      (totalFail true).toReal ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    have hbound :
        totalFail true ≤
          ((D n).bind fun x =>
            (ProbComp.eval (A2 (((x, t), 2 * ell + 1), 2 * k + 1))).map fun p =>
              decide (¬ IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 + 1 : ℕ) : ℝ)) t x p)) true +
          ((D n).bind fun x =>
            (ProbComp.eval (A2 (((x, t), 2 * ell + 1), 2 * k + 1))).bind fun p =>
              if IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 + 1 : ℕ) : ℝ)) t x p then
                ((if p.length ≤ s then
                  (BitString.uniformList (T * t)).map fun r => testFn (((((x, s), t), ell), k), p) r
                else PMF.pure false).map fun ans =>
                  decide (¬ DecidesMinRKT (lam : ℝ) x s t ell ans))
              else PMF.pure false) true := by
      dsimp only [totalFail, A3]
      rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
      refine tsum_le_tsum fun x => ?_
      rw [← mul_add]
      gcongr
      simp_rw [ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply, PMF.map_apply]
      rw [← tsum_add]
      refine tsum_le_tsum fun p => ?_
      by_cases hpW : IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 + 1 : ℕ) : ℝ)) t x p
      · simp only [hpW, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte, zero_add]
        gcongr
        rw [PMF.map_apply]
        by_cases hps : p.length ≤ s
        · simp only [hps, ↓reduceIte, ProbComp.eval_map, BitString.eval_sampleList, T]
          rfl
        · simp only [hps, ↓reduceIte, ProbComp.eval_pure]
          rfl
      · rw [decide_eq_true hpW, ite_eq_right_iff.mpr (fun h => absurd h hpW), PMF.pure_apply]
        simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero]
        calc _ ≤ ProbComp.eval (A2 (((x, t), 2 * ell + 1), 2 * k + 1)) p *
              ∑' a : Bool,
                ProbComp.eval (if p.length ≤ s then
                  (fun x_1 => testFn (((((x, s), t), ell), k), p) x_1) <$>
                    BitString.sampleList (512 * (ell + 1) ^ 2 * (k + 5) * t)
                else pure false) a := by
              gcongr with a
              by_cases ha : DecidesMinRKT (lam : ℝ) x s t ell a <;> simp [ha]
          _ = _ := by rw [PMF.tsum_coe, mul_one]
    have h1_err :
        (((D n).bind fun x =>
          (ProbComp.eval (A2 (((x, t), 2 * ell + 1), 2 * k + 1))).map fun p =>
            decide (¬ IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 + 1 : ℕ) : ℝ)) t x p)) true).toReal ≤
          1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      have hc :
          ((D n).bind fun x =>
            (ProbComp.eval (A2 (((x, t), 2 * ell + 1), 2 * k + 1))).map fun p =>
              decide (¬ IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 + 1 : ℕ) : ℝ)) t x p)) =
          ((D n).bind fun x =>
            (ProbComp.eval (A2 (((x, t), 2 * ell + 1), 2 * k + 1))).map fun p =>
              decide (IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 +
                1 : ℕ) : ℝ)) t x p)).map Bool.not := by
        rw [PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
        rw [PMF.map_comp]
        congr 1 with p : 1
      rw [hc, Probability.PMF.map_not_true,
        ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
      simp only [show (fun a : Bool => a) = id from rfl, PMF.map_id]
      have h2k_eq : ((2 * k + 1 + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h2k_eq] at h2_good
      linarith
    have h2_err :
        (((D n).bind fun x =>
          (ProbComp.eval (A2 (((x, t), 2 * ell + 1), 2 * k + 1))).bind fun p =>
            if IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 + 1 : ℕ) : ℝ)) t x p then
              ((if p.length ≤ s then
                (BitString.uniformList (T * t)).map fun r => testFn (((((x, s), t), ell), k), p) r
              else PMF.pure false).map fun ans =>
                decide (¬ DecidesMinRKT (lam : ℝ) x s t ell ans))
            else PMF.pure false) true).toReal ≤
          1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      have hconst_le :
          ((D n).bind fun x =>
            (ProbComp.eval (A2 (((x, t), 2 * ell + 1), 2 * k + 1))).bind fun p =>
              if IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 + 1 : ℕ) : ℝ)) t x p then
                ((if p.length ≤ s then
                  (BitString.uniformList (T * t)).map fun r => testFn (((((x, s), t), ell), k), p) r
                else PMF.pure false).map fun ans =>
                  decide (¬ DecidesMinRKT (lam : ℝ) x s t ell ans))
              else PMF.pure false) true ≤
          ENNReal.ofReal (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
        rw [PMF.bind_apply]
        calc ∑' x, D n x * _
            ≤ ∑' x, D n x * ENNReal.ofReal (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
              refine tsum_le_tsum fun x => ?_
              gcongr
              rw [PMF.bind_apply]
              calc ∑' p, _
                  ≤ ∑' p, ProbComp.eval (A2 (((x, t), 2 * ell + 1), 2 * k + 1)) p *
                      ENNReal.ofReal (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
                    refine tsum_le_tsum fun p => ?_
                    gcongr
                    by_cases hpW : IsRKWitness (lam : ℝ) (1 / ((2 * ell + 1 + 1 : ℕ) : ℝ)) t x p
                    · simp only [hpW, ↓reduceIte]
                      have hgood_r := htest_good x p hpW
                      have hnot_r :
                          (((if p.length ≤ s then
                              (BitString.uniformList (T * t)).map fun r =>
                                testFn (((((x, s), t), ell), k), p) r
                            else PMF.pure false).map fun ans =>
                              decide (¬ DecidesMinRKT (lam : ℝ) x s t ell ans)) true).toReal ≤
                            1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
                        have hc := Probability.PMF.map_not_true
                          (if p.length ≤ s then
                            (BitString.uniformList (T * t)).map fun r =>
                              testFn (((((x, s), t), ell), k), p) r
                          else PMF.pure false)
                          (fun ans => decide (DecidesMinRKT (lam : ℝ) x s t ell ans))
                        have hcompl :
                            ((if p.length ≤ s then
                              (BitString.uniformList (T * t)).map fun r =>
                                testFn (((((x, s), t), ell), k), p) r
                            else PMF.pure false).map fun ans =>
                              decide (¬ DecidesMinRKT (lam : ℝ) x s t ell ans)) =
                            ((if p.length ≤ s then
                              (BitString.uniformList (T * t)).map fun r =>
                                testFn (((((x, s), t), ell), k), p) r
                            else PMF.pure false).map fun ans =>
                              !decide (DecidesMinRKT (lam : ℝ) x s t ell ans)) := by
                          congr 1 with ans : 1
                        rw [hcompl, hc,
                          ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
                          ENNReal.toReal_one]
                        linarith
                      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
                      exact ENNReal.ofReal_le_ofReal hnot_r
                    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpW), PMF.pure_apply]
                      simp
                _ = 1 * ENNReal.ofReal (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
                    rw [ENNReal.tsum_mul_right, PMF.tsum_coe]
                _ = ENNReal.ofReal (1 / (2 * ((k + 1 : ℕ) : ℝ))) := one_mul _
          _ = 1 * ENNReal.ofReal (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe]
          _ = ENNReal.ofReal (1 / (2 * ((k + 1 : ℕ) : ℝ))) := one_mul _
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hconst_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hbound
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hto
    have hsum_k : 1 / (2 * ((k + 1 : ℕ) : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ)) =
        1 / ((k + 1 : ℕ) : ℝ) := by ring
    linarith
  have hc :
      totalFail =
        ((D n).bind fun x =>
          (ProbComp.eval (A3 ((((x, s), t), ell), k))).map fun ans =>
            decide (DecidesMinRKT (lam : ℝ) x s t ell ans)).map Bool.not := by
    dsimp only [totalFail]
    rw [PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    rw [PMF.map_comp]
    congr 1 with ans : 1
  rw [hc, Probability.PMF.map_not_true,
    ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
    ENNReal.toReal_one] at hfail_split
  simp only [show (fun a : Bool => a) = id from rfl, PMF.map_id] at hfail_split
  linarith

/-- **Theorem (`t:owf-rKt-formal`, `main.tex:294-314`)**:
characterization of the nonexistence of infinitely-often one-way functions via average-case
easiness of `λ-Search-MINrKT` and `λ-MINrKT` over polynomial-time samplable distributions,
and over the uniform distribution at `λ = 2 / 3` (M2a polynomial-threshold form, with the
intended `λ ∈ [0, 1)` domain for item (2)). -/
theorem thm_owfRkt :
    List.TFAE
      [ ¬ ∃ F : List Bool → List Bool, IOOneWay F
      , ∀ (lam : ℚ), 0 ≤ lam → lam < 1 → ∀ {D : ℕ → PMF (List Bool)}, PolySamplable D id →
          ∃ (c d : ℕ) (A : ((List Bool × ℕ) × ℕ) × ℕ → ProbComp (List Bool)),
            IsPPTOn (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encBits A ∧
            ∀ n ell k t : ℕ, c * (n + k + 2) ^ d ≤ t →
              1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
                (((D n).bind fun x =>
                  (ProbComp.eval (A (((x, t), ell), k))).map fun p =>
                    @decide (IsRKWitness (lam : ℝ) (1 / ((ell + 1 : ℕ) : ℝ)) t x p)
                      (Classical.propDecidable _)) true).toReal
      , ∀ (lam : ℚ), 0 ≤ lam → lam < 1 → ∀ {D : ℕ → PMF (List Bool)}, PolySamplable D id →
          ∃ (c d : ℕ) (A : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ → ProbComp Bool),
            IsPPTOn
              (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encUnary)
              encBool A ∧
            ∀ n s ell k t : ℕ, c * (n + k + 2) ^ d ≤ t →
              1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
                (((D n).bind fun x =>
                  (ProbComp.eval (A ((((x, s), t), ell), k))).map fun ans =>
                    @decide (DecidesMinRKT (lam : ℝ) x s t ell ans)
                      (Classical.propDecidable _)) true).toReal
      , ∃ (c d : ℕ) (A : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ → ProbComp Bool),
          IsPPTOn
            (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encUnary)
            encBool A ∧
          ∀ n s ell k t : ℕ, c * (n + k + 2) ^ d ≤ t →
            1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
              (((BitString.uniformList n).bind fun x =>
                (ProbComp.eval (A ((((x, s), t), ell), k))).map fun ans =>
                  @decide (DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t ell ans)
                    (Classical.propDecidable _)) true).toReal ] := by
  classical
  tfae_have 1 → 2 := owfRkt_one_to_two
  tfae_have 2 → 3 := owfRkt_two_to_three
  tfae_have 3 → 4 := by
    intro h3
    obtain ⟨c, d, A, hA_ppt, hA_acc⟩ :=
      @h3 ((2 : ℚ) / 3) (by norm_num) (by norm_num) BitString.uniformList polySamplable_uniformList
    refine ⟨c, d, A, hA_ppt, fun n s ell k t ht => ?_⟩
    simpa [Rat.cast_div] using hA_acc n s ell k t ht
  tfae_have 4 → 1 := lemma_liuPassMinRKT
  tfae_finish

end Papers.arxiv_2409_12744
