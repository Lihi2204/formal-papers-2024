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

public import Papers.arxiv_2409_12744.ArithmeticCoding
public import Papers.arxiv_2409_12744.NextBitExtrapolation
import Papers.arxiv_2409_12744.ChernoffHash
import Papers.arxiv_2409_12744.NBPCoding
import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Conditional Optimal Coding Theorems (`sec_codingthm.tex:246-305`)

This module formalizes Section 3.2.1 (`sec:condit-coding`) of Hirahara–Lu–Nanashima:
* `lemma_aeExtToNBA` (`lemma:ae-ext-to-nba`, `sec_codingthm.tex:246`):
  under `¬ ∃ F, OneWay F`, any polytime-samplable distribution `D` is next-bits-predictable on
  a subset `S ⊆ supp(D)` carrying weight `≥ 1 - 1 / s(n)` infinitely often.
* `lemma_ioExtToNBA` (`lemma:io-ext-to-nba`, `sec_codingthm.tex:255`):
  under `¬ ∃ F, IOOneWay F`, the same holds for **all** `n ∈ ℕ`.
* `thm_optimalCodingIO` (`optimal coding-io`, `sec_codingthm.tex:263`, `main.tex:196`):
  infinitely-often average-case conditional coding for `rK^{p(n)}(x | y)` and efficient encoder
  `ProgEnc` under `¬ ∃ F, OneWay F`.
* `thm_optimalCodingAE` (`optimal coding-ae`, `sec_codingthm.tex:294`, `main.tex:234`):
  almost-everywhere average-case conditional coding for `rK^{p(n, k)}(x | y)` and efficient
  encoder `ProgEnc` under `¬ ∃ F, IOOneWay F`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Kolmogorov Cslib.Probability Cslib.Probability.PMF Cslib.BitString
  Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Empirical next-bits predictor from next-bit extrapolator -/

private lemma prefixCondProb_eq_nextBitDist_toReal {D : PMF (List Bool)} {m : ℕ}
    (hD_len : ∀ z ∈ D.support, z.length = m) {x : List Bool} (hx : x ∈ D.support)
    {i : ℕ} (hi : i < m) (b : Bool) :
    prefixCondProb D [b] (x.take i) = ((nextBitDist D (x.take i)) b).toReal := by
  have hx_len : x.length = m := hD_len x hx
  have htake_len : (x.take i).length = i := by rw [List.length_take]; omega
  have hpref_pos : 0 < prefixProb D (x.take i) := by
    have htake : x.take (x.take i).length = x.take i := by rw [htake_len]
    have hle : D x ≤ (D.map fun z => decide (z.take (x.take i).length = x.take i)) true := by
      rw [PMF.map_apply]
      have h1 : D x = @ite ℝ≥0∞ (true = decide (x.take (x.take i).length = x.take i))
          (Classical.propDecidable _) (D x) 0 := by
        rw [ite_eq_left (decide_eq_true htake).symm]
      exact h1 ▸ le_tsum (fun z => @ite ℝ≥0∞ (true = decide (z.take (x.take i).length = x.take i))
        (Classical.propDecidable _) (D z) 0) x
    have hpos_enn : 0 < (D.map fun z => decide (z.take (x.take i).length = x.take i)) true :=
      lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hx)) hle
    exact ENNReal.toReal_pos hpos_enn.ne' (PMF.apply_ne_top _ _)
  have hcond_nn : 0 ≤ prefixCondProb D [true] (x.take i) :=
    div_nonneg (prefixProb_nonneg _ _) hpref_pos.le
  have hcond_le1 : prefixCondProb D [true] (x.take i) ≤ 1 := by
    rw [prefixCondProb_eq]
    rw [div_le_one hpref_pos]
    exact prefixProb_append_le D (x.take i) [true]
  have htrue : ((nextBitDist D (x.take i)) true).toReal = prefixCondProb D [true] (x.take i) := by
    rw [nextBitDist_toReal_true_of_pos hpref_pos]
  cases b
  · have hsum_bits :
        prefixCondProb D [false] (x.take i) + prefixCondProb D [true] (x.take i) = 1 :=
      prefixCondProb_add_bits D (x.take i) hpref_pos fun z hz => by
        rw [hD_len z hz, htake_len]; exact hi
    have hsum_pmf := PMF.sum_toReal (nextBitDist D (x.take i))
    rw [Fintype.sum_bool] at hsum_pmf
    linarith
  · exact htrue.symm

private lemma abs_toReal_bool_sub_le_dist (p q : PMF Bool) (b : Bool) :
    |(p b).toReal - (q b).toReal| ≤ dist p q := by
  rw [PMF.dist_bool]
  cases b
  · have hp := PMF.sum_toReal p
    have hq := PMF.sum_toReal q
    rw [Fintype.sum_bool] at hp hq
    have hsub : (p false).toReal - (q false).toReal = -((p true).toReal - (q true).toReal) := by
      linarith
    rw [hsub, abs_neg]
  · exact le_rfl

private lemma empPredictor_of_ext {Ext : List Bool × ℕ → ProbComp Bool}
    (hExt_ppt : IsPPTOn (encPair encBits encUnary) encBool Ext)
    {q : Polynomial ℕ} (hq_pos : ∀ n, 0 < q.eval n) :
    ∃ P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ),
      IsPPTOn (encPair (encPair encBits encBool) encUnary) (encPair encNat encNat) P ∧
      ∀ {D : PMF (List Bool)} {m : ℕ}, (∀ z ∈ D.support, z.length = m) →
        ∀ {x : List Bool}, x ∈ D.support → ∀ {n i : ℕ}, i < m → ∀ b : Bool,
          dist (ProbComp.eval (Ext (x.take i, n))) (nextBitDist D (x.take i)) ≤
            1 / (2 * ((q.eval n : ℕ) : ℝ)) →
          1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
            (((ProbComp.eval (P ((x.take i, b), n))).map fun v =>
              decide (|ratOfPair v - prefixCondProb D [b] (x.take i)| ≤
                1 / ((q.eval n : ℕ) : ℝ))) true).toReal := by
  obtain ⟨cE, dE, evalE, hevalE, _, hlawE⟩ := hExt_ppt.exists_total_seeded_evaluator
  let rowW : List Bool × ℕ → ℕ := fun p => cE * ((encPair encBits encUnary p).length + 1) ^ dE
  let T : ℕ → ℕ := fun n => 64 * q.eval n ^ 3
  let P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ) := fun a =>
    (fun coins =>
      ((BitString.listRows (T a.2) (rowW (a.1.1, a.2)) coins).countP
        (fun r => evalE (a.1.1, a.2) r == a.1.2), T a.2 - 1)) <$>
      BitString.sampleList (T a.2 * rowW (a.1.1, a.2))
  have hP_ppt : IsPPTOn (encPair (encPair encBits encBool) encUnary) (encPair encNat encNat) P := by
    let encIn := encPair (encPair encBits encBool) encUnary
    have ha_u : ComputableInPolyTime (fun a : (List Bool × Bool) × ℕ => a.1.1) encIn encBits := by
      fun_prop
    have ha_b : ComputableInPolyTime (fun a : (List Bool × Bool) × ℕ => a.1.2) encIn encBool := by
      fun_prop
    have ha_n : ComputableInPolyTime (fun a : (List Bool × Bool) × ℕ => a.2) encIn encUnary := by
      fun_prop
    have hT : ComputableInPolyTime (fun a : (List Bool × Bool) × ℕ => T a.2) encIn encUnary := by
      dsimp only [T]
      have hq_u := (ComputableInPolyTime.unary_eval q).comp ha_n
      exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64)
        ((ComputableInPolyTime.unary_pow 3).comp hq_u)
    have hlenUN : ComputableInPolyTime
        (fun a : (List Bool × Bool) × ℕ => (encPair encBits encUnary (a.1.1, a.2)).length)
        encIn encUnary :=
      (ComputableInPolyTime.encoding_length (encPair encBits encUnary)).comp (ha_u.prod ha_n)
    have hrowW : ComputableInPolyTime (fun a : (List Bool × Bool) × ℕ => rowW (a.1.1, a.2))
        encIn encUnary := by
      dsimp only [rowW]
      exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cE)
        ((ComputableInPolyTime.unary_pow dE).comp
          (ComputableInPolyTime.unary_add' hlenUN (ComputableInPolyTime.const 1)))
    have hseedLen : ComputableInPolyTime
        (fun a : (List Bool × Bool) × ℕ => T a.2 * rowW (a.1.1, a.2)) encIn encUnary :=
      ComputableInPolyTime.unary_mul.comp (hT.prod hrowW)
    let encQ := encPair encIn encBits
    have hq_T : ComputableInPolyTime (fun q : ((List Bool × Bool) × ℕ) × List Bool => T q.1.2)
        encQ encUnary := hT.comp (ComputableInPolyTime.fst encIn encBits)
    have hq_rowW : ComputableInPolyTime
        (fun q : ((List Bool × Bool) × ℕ) × List Bool => rowW (q.1.1.1, q.1.2))
        encQ encUnary := hrowW.comp (ComputableInPolyTime.fst encIn encBits)
    have hq_coins : ComputableInPolyTime
        (fun q : ((List Bool × Bool) × ℕ) × List Bool => q.2) encQ encBits :=
      ComputableInPolyTime.snd encIn encBits
    have hrows : ComputableInPolyTime
        (fun q : ((List Bool × Bool) × ℕ) × List Bool =>
          BitString.listRows (T q.1.2) (rowW (q.1.1.1, q.1.2)) q.2)
        encQ (encList encBits) := by fun_prop
    let testFn : ((List Bool × Bool) × ℕ) × List Bool → List Bool → Bool := fun q r =>
      evalE (q.1.1.1, q.1.2) r == q.1.1.2
    have htest : ComputableInPolyTime
        (fun rx : (((List Bool × Bool) × ℕ) × List Bool) × List Bool => testFn rx.1 rx.2)
        (encPair encQ encBits) encBool := by
      let encR := encPair encQ encBits
      have r_u : ComputableInPolyTime
          (fun rx : (((List Bool × Bool) × ℕ) × List Bool) × List Bool => rx.1.1.1.1)
          encR encBits := by fun_prop
      have r_n : ComputableInPolyTime
          (fun rx : (((List Bool × Bool) × ℕ) × List Bool) × List Bool => rx.1.1.2)
          encR encUnary := by fun_prop
      have r_b : ComputableInPolyTime
          (fun rx : (((List Bool × Bool) × ℕ) × List Bool) × List Bool => rx.1.1.1.2)
          encR encBool := by fun_prop
      have r_r : ComputableInPolyTime
          (fun rx : (((List Bool × Bool) × ℕ) × List Bool) × List Bool => rx.2)
          encR encBits := by fun_prop
      have hev := hevalE.comp ((r_u.prod r_n).prod r_r)
      exact ComputableInPolyTime.beq hev r_b
    have hcnt : ComputableInPolyTime
        (fun q : ((List Bool × Bool) × ℕ) × List Bool =>
          ((BitString.listRows (T q.1.2) (rowW (q.1.1.1, q.1.2)) q.2).countP
            (fun r => evalE (q.1.1.1, q.1.2) r == q.1.1.2)))
        encQ encUnary :=
      ComputableInPolyTime.countPWithInput (test := testFn) hrows htest
    have hcnt_nat := ComputableInPolyTime.unary_to_binary.comp hcnt
    have hden_nat : ComputableInPolyTime
        (fun q : ((List Bool × Bool) × ℕ) × List Bool => T q.1.2 - 1) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_sub' hq_T (ComputableInPolyTime.const 1))
    refine IsPPTOn.of_seeded hseedLen (hcnt_nat.prod hden_nat)
  refine ⟨P, hP_ppt, fun {D m} hD_len {x} hxD {n i} hi b hdist => ?_⟩
  let u := x.take i
  let rwLen := rowW (u, n)
  let Tn := T n
  have hTn_ge : 64 ≤ Tn := by
    have hq1 : 1 ≤ q.eval n := hq_pos n
    have hq3 : 1 ≤ q.eval n ^ 3 := Nat.one_le_pow 3 _ hq1
    dsimp only [Tn, T]
    omega
  have hTn_pos : (0 : ℝ) < (Tn : ℝ) := by exact_mod_cast (by omega : 0 < Tn)
  have hlaw := hlawE (u, n) rwLen le_rfl
  let pred : List Bool → Bool := fun r => evalE (u, n) r == b
  let pExt : ℝ := (((BitString.uniformList rwLen).map pred) true).toReal
  have hpExt_eq : pExt = ((ProbComp.eval (Ext (u, n))) b).toReal := by
    dsimp only [pExt]
    rw [hlaw, PMF.map_apply, PMF.map_apply]
    congr 1
    refine tsum_congr fun r => ?_
    dsimp only [pred]
    by_cases h : evalE (u, n) r = b
    · simp [h]
    · simp [h, Ne.symm h]
  have hp_true : prefixCondProb D [b] u = ((nextBitDist D u) b).toReal :=
    prefixCondProb_eq_nextBitDist_toReal hD_len hxD hi b
  have hpExt_close : |pExt - prefixCondProb D [b] u| ≤ 1 / (2 * ((q.eval n : ℕ) : ℝ)) := by
    rw [hpExt_eq, hp_true]
    exact (abs_toReal_bool_sub_le_dist _ _ b).trans hdist
  let ε : ℝ := 1 / (2 * ((q.eval n : ℕ) : ℝ))
  have hε0 : 0 < ε := by
    have : 0 < q.eval n := hq_pos n
    positivity
  have hε1 : ε ≤ 1 := by
    have hq1 : (1 : ℝ) ≤ (q.eval n : ℕ) := by exact_mod_cast hq_pos n
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith
  have htail := listRows_additive_tail Tn rwLen pred hε0 hε1
  change (((BitString.uniformList (Tn * rwLen)).map fun w =>
    decide (ε * (Tn : ℝ) ≤
      |(((BitString.listRows Tn rwLen w).countP pred : ℕ) : ℝ) - pExt * (Tn : ℝ)|)) true).toReal ≤
      2 * Real.exp (-((Tn : ℝ) * ε ^ 2 / 8)) at htail
  have hexp_bd : 2 * Real.exp (-((Tn : ℝ) * ε ^ 2 / 8)) ≤ 1 / ((q.eval n : ℕ) : ℝ) := by
    have hq_pos_r : (0 : ℝ) < (q.eval n : ℕ) := by exact_mod_cast hq_pos n
    have harg : (Tn : ℝ) * ε ^ 2 / 8 = 2 * ((q.eval n : ℕ) : ℝ) := by
      have hT_r : (Tn : ℝ) = 64 * ((q.eval n : ℕ) : ℝ) ^ 3 := by
        dsimp only [Tn, T]; push_cast; ring
      dsimp only [ε]
      rw [hT_r]
      field_simp [hq_pos_r.ne']
      ring
    rw [harg, Real.exp_neg]
    have h1 : 2 * ((q.eval n : ℕ) : ℝ) + 1 ≤ Real.exp (2 * ((q.eval n : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (2 * ((q.eval n : ℕ) : ℝ))]
    have hpos1 : (0 : ℝ) < 2 * ((q.eval n : ℕ) : ℝ) + 1 := by positivity
    calc 2 * (Real.exp (2 * ((q.eval n : ℕ) : ℝ)))⁻¹
        ≤ 2 * (2 * ((q.eval n : ℕ) : ℝ) + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hpos1 h1) (by norm_num)
      _ = 2 / (2 * ((q.eval n : ℕ) : ℝ) + 1) := by rw [div_eq_mul_inv]
      _ ≤ 1 / ((q.eval n : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hpos1 hq_pos_r]
          linarith
  let goodPred : List Bool → Bool := fun w =>
    decide (|ratOfPair ((BitString.listRows Tn rwLen w).countP pred, Tn - 1) -
      prefixCondProb D [b] u| ≤ 1 / ((q.eval n : ℕ) : ℝ))
  have hP_eval : ProbComp.eval (P ((u, b), n)) =
      (BitString.uniformList (Tn * rwLen)).map fun w =>
        ((BitString.listRows Tn rwLen w).countP pred, Tn - 1) := by
    dsimp only [P]
    rw [ProbComp.eval_map, BitString.eval_sampleList]
  rw [hP_eval, PMF.map_comp]
  have hbad_sub :
      (((BitString.uniformList (Tn * rwLen)).map fun w => !goodPred w) true).toReal ≤
        1 / ((q.eval n : ℕ) : ℝ) := by
    refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_).trans (htail.trans hexp_bd)
    refine PMF.map_true_mono _ fun w _ hw => ?_
    simp only [Bool.not_eq_true', goodPred, decide_eq_false_iff_not, not_le,
      decide_eq_true_eq] at hw ⊢
    by_contra hlt
    push Not at hlt
    apply hw.not_ge
    have hrat : ratOfPair ((BitString.listRows Tn rwLen w).countP pred, Tn - 1) =
        (((BitString.listRows Tn rwLen w).countP pred : ℕ) : ℝ) / (Tn : ℝ) := by
      rw [ratOfPair_eq]
      have heq : (Tn - 1) + 1 = Tn := by omega
      rw [heq]
    have hdiv : |ratOfPair ((BitString.listRows Tn rwLen w).countP pred, Tn - 1) - pExt| ≤ ε := by
      rw [hrat]
      have heq : (((BitString.listRows Tn rwLen w).countP pred : ℕ) : ℝ) / (Tn : ℝ) - pExt =
          ((((BitString.listRows Tn rwLen w).countP pred : ℕ) : ℝ) - pExt * (Tn : ℝ)) /
            (Tn : ℝ) := by
        field_simp [hTn_pos.ne']
      rw [heq, abs_div, abs_of_pos hTn_pos, div_le_iff₀ hTn_pos]
      exact hlt.le
    have htri := abs_sub_le (ratOfPair ((BitString.listRows Tn rwLen w).countP pred, Tn - 1))
      pExt (prefixCondProb D [b] u)
    have hsum_eps : ε + 1 / (2 * ((q.eval n : ℕ) : ℝ)) = 1 / ((q.eval n : ℕ) : ℝ) := by
      dsimp only [ε]
      have hq_ne : ((q.eval n : ℕ) : ℝ) ≠ 0 := (by exact_mod_cast (hq_pos n).ne')
      field_simp [hq_ne]
      ring
    linarith
  have hcomp := Probability.PMF.map_not_true (BitString.uniformList (Tn * rwLen)) goodPred
  have hcomp_real :
      (((BitString.uniformList (Tn * rwLen)).map fun w => !goodPred w) true).toReal =
        1 - (((BitString.uniformList (Tn * rwLen)).map goodPred) true).toReal := by
    rw [hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  rw [hcomp_real] at hbad_sub
  change 1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
    (((BitString.uniformList (Tn * rwLen)).map goodPred) true).toReal
  linarith

/-! ### Section 2: `lemma:ae-ext-to-nba` and `lemma:io-ext-to-nba` (`sec_codingthm.tex:246,255`) -/

/-- **Lemma (`lemma:ae-ext-to-nba`, `sec_codingthm.tex:246`)**:
if standard (a.e.) one-way functions do not exist, then for every `PolySamplable D ℓ` and
positive polynomials `q, s`, there exists a subset `S ⊆ supp(D)` such that `D` is
next-bits-predictable on `S` with error parameter `q` and `Pr_{x ~ D_n}[x ∈ S_n] ≥ 1 - 1 / s(n)`
for infinitely many `n`. -/
theorem lemma_aeExtToNBA
    (hnoOWF : ¬ ∃ F : List Bool → List Bool, OneWay F)
    {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ} (hD : PolySamplable D ℓ)
    {q s : Polynomial ℕ} (hq : ∀ n, 0 < q.eval n) (hs : ∀ n, 0 < s.eval n) :
    ∃ S : ℕ → Set (List Bool),
      (∀ n, S n ⊆ (D n).support) ∧
      NextBitsPredictable D S (fun n => q.eval n) ∧
      ∃ᶠ n in atTop, 1 - 1 / ((s.eval n : ℕ) : ℝ) ≤ ((D n).toOuterMeasure (S n)).toReal := by
  let pErr : Polynomial ℕ := Polynomial.C 2 * q * s
  have hpErr : ∀ n, 0 < pErr.eval n := fun n => by
    have := hq n; have := hs n
    simp only [pErr, Polynomial.eval_mul, Polynomial.eval_C]
    positivity
  obtain ⟨Ext, hExt_ppt, hfreq⟩ := thm_nextBitExtrapolation_io hnoOWF hD hpErr
  obtain ⟨P, hP_ppt, hP_acc⟩ := empPredictor_of_ext hExt_ppt hq
  let S : ℕ → Set (List Bool) := fun n =>
    {x ∈ (D n).support | ∀ i < ℓ n,
      dist (ProbComp.eval (Ext (x.take i, n))) (nextBitDist (D n) (x.take i)) ≤
        1 / (2 * ((q.eval n : ℕ) : ℝ))}
  refine ⟨S, fun _ _ hx => hx.1, ⟨P, hP_ppt, fun n x hxS hxD i hi b => ?_⟩, ?_⟩
  · have hxlen : x.length = ℓ n := hD.support_len n x hxD
    exact hP_acc (hD.support_len n) hxD (by omega : i < ℓ n) b (hxS.2 i (by omega))
  · refine hfreq.mono fun n hn => ?_
    have hp_ge_s : s.eval n ≤ pErr.eval n := by
      have := hq n
      simp only [pErr, Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith
    have hp_ge_2q : 2 * q.eval n ≤ pErr.eval n := by
      have := hs n
      simp only [pErr, Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith
    have hs_inv : 1 / ((pErr.eval n : ℕ) : ℝ) ≤ 1 / ((s.eval n : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hs n) (by exact_mod_cast hp_ge_s)
    have hq_inv : 1 / ((pErr.eval n : ℕ) : ℝ) ≤ 1 / (2 * ((q.eval n : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos (by omega : 0 < 2) (hq n))
        (by exact_mod_cast hp_ge_2q)
    have hm_le :
        ((D n).map fun x =>
          decide (∀ i < ℓ n,
            dist (ProbComp.eval (Ext (x.take i, n))) (nextBitDist (D n) (x.take i)) ≤
              1 / ((pErr.eval n : ℕ) : ℝ))) true ≤ (D n).toOuterMeasure (S n) := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun x => ?_
      split_ifs with hif
      · by_cases hxD : x ∈ (D n).support
        · have hxS : x ∈ S n := ⟨hxD, fun i hi => by
            have hcond := of_decide_eq_true hif.symm
            simpa [one_div] using (hcond i hi).trans (by simpa [one_div] using hq_inv)⟩
          rw [Set.indicator_of_mem hxS]
        · have h0 : D n x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hxD
          rw [h0]
          exact zero_le
      · exact zero_le
    have hto := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top (D n) (S n)) hm_le
    linarith

/-- **Lemma (`lemma:io-ext-to-nba`, `sec_codingthm.tex:255`)**:
if infinitely-often one-way functions do not exist, then for every `PolySamplable D ℓ` and
positive polynomials `q, s`, there exists a subset `S ⊆ supp(D)` such that `D` is
next-bits-predictable on `S` with error parameter `q` and `Pr_{x ~ D_n}[x ∈ S_n] ≥ 1 - 1 / s(n)`
for **all** `n ∈ ℕ`. -/
theorem lemma_ioExtToNBA
    (hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F)
    {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ} (hD : PolySamplable D ℓ)
    {q s : Polynomial ℕ} (hq : ∀ n, 0 < q.eval n) (hs : ∀ n, 0 < s.eval n) :
    ∃ S : ℕ → Set (List Bool),
      (∀ n, S n ⊆ (D n).support) ∧
      NextBitsPredictable D S (fun n => q.eval n) ∧
      ∀ n : ℕ, 1 - 1 / ((s.eval n : ℕ) : ℝ) ≤ ((D n).toOuterMeasure (S n)).toReal := by
  let pErr : Polynomial ℕ := Polynomial.C 2 * q * s
  have hpErr : ∀ n, 0 < pErr.eval n := fun n => by
    have := hq n; have := hs n
    simp only [pErr, Polynomial.eval_mul, Polynomial.eval_C]
    positivity
  obtain ⟨Ext, hExt_ppt, hall⟩ := thm_nextBitExtrapolation_ae hnoIO hD hpErr
  obtain ⟨P, hP_ppt, hP_acc⟩ := empPredictor_of_ext hExt_ppt hq
  let S : ℕ → Set (List Bool) := fun n =>
    {x ∈ (D n).support | ∀ i < ℓ n,
      dist (ProbComp.eval (Ext (x.take i, n))) (nextBitDist (D n) (x.take i)) ≤
        1 / (2 * ((q.eval n : ℕ) : ℝ))}
  refine ⟨S, fun _ _ hx => hx.1, ⟨P, hP_ppt, fun n x hxS hxD i hi b => ?_⟩, fun n => ?_⟩
  · have hxlen : x.length = ℓ n := hD.support_len n x hxD
    exact hP_acc (hD.support_len n) hxD (by omega : i < ℓ n) b (hxS.2 i (by omega))
  · have hn := hall n
    have hp_ge_s : s.eval n ≤ pErr.eval n := by
      have := hq n
      simp only [pErr, Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith
    have hp_ge_2q : 2 * q.eval n ≤ pErr.eval n := by
      have := hs n
      simp only [pErr, Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith
    have hs_inv : 1 / ((pErr.eval n : ℕ) : ℝ) ≤ 1 / ((s.eval n : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hs n) (by exact_mod_cast hp_ge_s)
    have hq_inv : 1 / ((pErr.eval n : ℕ) : ℝ) ≤ 1 / (2 * ((q.eval n : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos (by omega : 0 < 2) (hq n))
        (by exact_mod_cast hp_ge_2q)
    have hm_le :
        ((D n).map fun x =>
          decide (∀ i < ℓ n,
            dist (ProbComp.eval (Ext (x.take i, n))) (nextBitDist (D n) (x.take i)) ≤
              1 / ((pErr.eval n : ℕ) : ℝ))) true ≤ (D n).toOuterMeasure (S n) := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun x => ?_
      split_ifs with hif
      · by_cases hxD : x ∈ (D n).support
        · have hxS : x ∈ S n := ⟨hxD, fun i hi => by
            have hcond := of_decide_eq_true hif.symm
            simpa [one_div] using (hcond i hi).trans (by simpa [one_div] using hq_inv)⟩
          rw [Set.indicator_of_mem hxS]
        · have h0 : D n x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hxD
          rw [h0]
          exact zero_le
      · exact zero_le
    have hto := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top (D n) (S n)) hm_le
    linarith

/-! ### Section 3: Conditional coding theorems (`optimal coding-io`, `optimal coding-ae`) -/

private lemma prefixCondProb_swapD_eq_pairCondProb {D : PMF (List Bool × List Bool)} {n : ℕ}
    (hD_len : ∀ xy ∈ D.support, xy.1.length = n ∧ xy.2.length = n)
    {x y : List Bool} (hxlen : x.length = n) (hylen : y.length = n) :
    prefixCondProb (D.map fun ab => ab.2 ++ ab.1) x y = pairCondProb D x y := by
  let swapD : PMF (List Bool) := D.map fun ab => ab.2 ++ ab.1
  have hnum : prefixProb swapD (y ++ x) = (D (x, y)).toReal := by
    rw [prefixProb_eq]
    rw [PMF.map_comp, PMF.map_apply]
    simp only [Function.comp_def]
    congr 1
    rw [tsum_eq_single (x, y)]
    · simp only [List.take_length, decide_true, ↓reduceIte]
    · rintro ⟨x', y'⟩ hne
      by_cases hmem : (x', y') ∈ D.support
      · have hl := hD_len (x', y') hmem
        have hne_app : y' ++ x' ≠ y ++ x := fun h => by
          have hy_eq : y' = y := by
            have := congrArg (List.take n) h
            simpa [hl.2, hylen] using this
          have hx_eq : x' = x := by
            have := congrArg (List.drop n) h
            simpa [hl.2, hylen] using this
          exact hne (Prod.ext hx_eq hy_eq)
        have hlen12 : (y' ++ x').length = (y ++ x).length := by
          simp [hl.1, hl.2, hxlen, hylen]
        have htake_eq : (y' ++ x').take (y ++ x).length = y' ++ x' := by
          rw [← hlen12, List.take_length]
        simp only [htake_eq, hne_app, decide_false, Bool.true_eq_false, ↓reduceIte]
      · have h0 : D (x', y') = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
        simp [h0]
  have hden : prefixProb swapD y = ((D.map Prod.snd) y).toReal := by
    rw [prefixProb_eq]
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
    simp only [Function.comp_def]
    congr 1
    refine tsum_congr fun ab => ?_
    by_cases hmem : ab ∈ D.support
    · have hl := hD_len ab hmem
      have htake : (ab.2 ++ ab.1).take y.length = ab.2 := by
        rw [hylen, ← hl.2, List.take_left]
      simp only [htake]
      by_cases hy : ab.2 = y
      · simp [hy]
      · simp [hy, Ne.symm hy]
    · have h0 : D ab = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
      simp [h0]
  rw [prefixCondProb_eq, pairCondProb_eq]
  rw [hnum, hden]

/-- **Theorem (`optimal coding-io`, `sec_codingthm.tex:263`, `main.tex:196`)**:
if standard (a.e.) one-way functions do not exist, then for every `PolySamplablePair D` and
every positive polynomial `q`, there exist a monotone polynomial `p` (`≥ 2`) and a uniform strict
PPT program encoder `ProgEnc` such that for infinitely many `n`, BOTH:
1. `Pr_{(x, y) ~ D_n}[rK^{p(n)}(x | y) ≤ -log₂ D_n(x | y) + log₂ p(n)] ≥ 1 - 1 / q(n)`;
2. `Pr_{(x, y) ~ D_n, π ~ ProgEnc((x, y), n)}[|π| ≤ -log₂ D_n(x | y) + log₂ p(n) ∧
     2/3 ≤ randProb π y (p(n)) x] ≥ 1 - 1 / q(n)`. -/
theorem thm_optimalCodingIO
    (hnoOWF : ¬ ∃ F : List Bool → List Bool, OneWay F)
    {D : ℕ → PMF (List Bool × List Bool)} (hD : PolySamplablePair D)
    {q : Polynomial ℕ} (hq : ∀ n, 0 < q.eval n) :
    ∃ (p : Polynomial ℕ) (ProgEnc : (List Bool × List Bool) × ℕ → ProbComp (List Bool)),
      (∀ n, 2 ≤ p.eval n) ∧ Monotone p.eval ∧
      IsPPTOn (encPair (encPair encBits encBits) encUnary) encBits ProgEnc ∧
      ∃ᶠ n in atTop,
        1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
          (((D n).map fun xy =>
            decide (condRK (p.eval n) xy.1 xy.2 ≠ ⊤ ∧
              ((condRK (p.eval n) xy.1 xy.2).toNat : ℝ) ≤
                -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                  Real.logb 2 ((p.eval n : ℕ) : ℝ))) true).toReal ∧
        1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
          (((D n).bind fun xy =>
            (ProbComp.eval (ProgEnc (xy, n))).map fun π =>
              decide ((π.length : ℝ) ≤
                -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                  Real.logb 2 ((p.eval n : ℕ) : ℝ) ∧
                2 / 3 ≤ randProb π xy.2 (p.eval n) xy.1)) true).toReal := by
  classical
  let swapD : ℕ → PMF (List Bool) := fun n => (D n).map fun xy => xy.2 ++ xy.1
  let ℓ : ℕ → ℕ := fun n => 2 * n
  have hℓ : ComputableInPolyTime ℓ encUnary encUnary := by dsimp [ℓ]; fun_prop
  have hswapD_len : ∀ n z, z ∈ (swapD n).support → z.length = ℓ n := by
    intro n z hz
    rw [PMF.mem_support_map_iff] at hz
    rcases hz with ⟨xy, hxy, rfl⟩
    have hl := hD.support_len n xy hxy
    simp [ℓ, hl.1, hl.2]; omega
  have hswapD : PolySamplable swapD ℓ := by
    refine ⟨hℓ, hswapD_len, ?_⟩
    obtain ⟨sample, hs_ppt, hs_eval⟩ := hD.exists_sampler
    refine ⟨fun n => (fun xy => xy.2 ++ xy.1) <$> sample n, ?_, fun n => by
      simp [swapD, ProbComp.eval_map, hs_eval n]⟩
    exact hs_ppt.map (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.snd encBits encBits) (ComputableInPolyTime.fst encBits encBits))
  let q' : Polynomial ℕ := Polynomial.C 8 * q * (Polynomial.X + Polynomial.C 1)
  have hq' : ∀ n, 0 < q'.eval n := fun n => by
    have := hq n
    simp only [q', Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    positivity
  obtain ⟨pReq, hpReq_pos, hnbp⟩ := thm_nbpToCoding hℓ hswapD_len hq'
  let s : Polynomial ℕ := Polynomial.C 4 * q
  have hs : ∀ n, 0 < s.eval n := fun n => by
    have := hq n; simp only [s, Polynomial.eval_mul, Polynomial.eval_C]; positivity
  obtain ⟨S, hS_sub, hNBP_S, hfreq⟩ := lemma_aeExtToNBA hnoOWF hswapD hpReq_pos hs
  obtain ⟨p₀, ProgEnc₀, C₀, hProg₀_ppt, hp₀_ge, _, hspec⟩ := hnbp hNBP_S
  obtain ⟨pLog, hpLog_ge2, _, hpLog_spec⟩ := exists_poly_logb_ge_arithOverhead hℓ q' C₀
  let p : Polynomial ℕ := p₀ + pLog
  let ProgEnc : (List Bool × List Bool) × ℕ → ProbComp (List Bool) := fun a =>
    ProgEnc₀ ((a.1.2 ++ a.1.1, a.2), a.2)
  have hProg_ppt : IsPPTOn (encPair (encPair encBits encBits) encUnary) encBits ProgEnc := by
    let EIn := encPair (encPair encBits encBits) encUnary
    have hx : ComputableInPolyTime (fun a : (List Bool × List Bool) × ℕ => a.1.1) EIn encBits := by
      fun_prop
    have hy : ComputableInPolyTime (fun a : (List Bool × List Bool) × ℕ => a.1.2) EIn encBits := by
      fun_prop
    have hn : ComputableInPolyTime (fun a : (List Bool × List Bool) × ℕ => a.2) EIn encUnary := by
      fun_prop
    exact hProg₀_ppt.preprocess (((ComputableInPolyTime.bitsAppend hy hx).prod hn).prod hn)
  refine ⟨p, ProgEnc, fun n => by have := hpLog_ge2 n; simp [p]; omega,
    fun a b hab => p.monotone_eval hab, hProg_ppt, ?_⟩
  refine hfreq.mono fun n hn => ?_
  have hS_prob : 1 - 1 / (4 * ((q.eval n : ℕ) : ℝ)) ≤
      (((D n).map fun xy => decide (xy.2 ++ xy.1 ∈ S n)) true).toReal := by
    have hs_eval : ((s.eval n : ℕ) : ℝ) = 4 * ((q.eval n : ℕ) : ℝ) := by
      simp [s, Polynomial.eval_mul, Nat.cast_mul]
    rw [← hs_eval]
    refine hn.trans (le_of_eq ?_)
    rw [← pmf_map_decide_true_eq_toOuterMeasure]
    simp [swapD, PMF.map_comp, Function.comp_def]
  have hlight_prob :
      (((D n).map fun xy =>
        decide (HasLightNextBit (swapD n) (1 / ((q'.eval n : ℕ) : ℝ))
          (xy.2 ++ xy.1))) true).toReal ≤
        1 / (4 * ((q.eval n : ℕ) : ℝ)) := by
    have hq'_pos : (0 : ℝ) < (q'.eval n : ℕ) := by exact_mod_cast hq' n
    have hq'_eq : ((q'.eval n : ℕ) : ℝ) = 8 * ((q.eval n : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      simp only [q', Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      push_cast; ring
    have hhalf : 1 / ((q'.eval n : ℕ) : ℝ) < 1 / 2 := by
      have hge8 : 8 ≤ q'.eval n := by
        have hqn : 1 ≤ q.eval n := hq n
        have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
        simp only [q', Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X]
        nlinarith
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
        (by exact_mod_cast hge8)).trans_lt (by norm_num)
    have hbd := prob_hasLightNextBit_le (swapD n) (ℓ n) (hswapD_len n) (by positivity) hhalf
    rw [← pmf_map_decide_true_eq_toOuterMeasure] at hbd
    have hmap_eq :
        ((D n).map fun xy =>
          decide (HasLightNextBit (swapD n) (1 / ((q'.eval n : ℕ) : ℝ)) (xy.2 ++ xy.1))) =
        ((swapD n).map fun z =>
          decide (HasLightNextBit (swapD n) (1 / ((q'.eval n : ℕ) : ℝ)) z)) := by
      simp [swapD, PMF.map_comp, Function.comp_def]
    rw [hmap_eq]
    refine hbd.trans ?_
    have hℓ_le : (ℓ n : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      dsimp [ℓ]; push_cast; linarith
    have hq_pos_r : (0 : ℝ) < (q.eval n : ℕ) := by exact_mod_cast hq n
    calc (ℓ n : ℝ) * (1 / ((q'.eval n : ℕ) : ℝ))
        ≤ (2 * ((n + 1 : ℕ) : ℝ)) * (1 / (8 * ((q.eval n : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
          rw [hq'_eq]
          exact mul_le_mul_of_nonneg_right hℓ_le (by positivity)
      _ = 1 / (4 * ((q.eval n : ℕ) : ℝ)) := by
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hq_pos_r.ne', hn1]; ring
  let goodXY : List Bool × List Bool → Prop := fun xy =>
    xy ∈ (D n).support ∧
    xy.2 ++ xy.1 ∈ S n ∧
    ¬ HasLightNextBit (swapD n) (1 / ((q'.eval n : ℕ) : ℝ)) (xy.2 ++ xy.1)
  have hgoodXY_prob : 1 - 1 / (2 * ((q.eval n : ℕ) : ℝ)) ≤
      (((D n).map fun xy => decide (goodXY xy)) true).toReal := by
    have hbad_le :
        (((D n).map fun xy => decide (¬ goodXY xy)) true).toReal ≤
          1 / (4 * ((q.eval n : ℕ) : ℝ)) + 1 / (4 * ((q.eval n : ℕ) : ℝ)) := by
      have henn :
          ((D n).map fun xy => decide (¬ goodXY xy)) true ≤
          ((D n).map fun xy => decide (xy.2 ++ xy.1 ∉ S n)) true +
          ((D n).map fun xy =>
            decide (HasLightNextBit (swapD n) (1 / ((q'.eval n : ℕ) : ℝ))
              (xy.2 ++ xy.1))) true := by
        simp_rw [PMF.map_apply]
        rw [← tsum_add]
        refine tsum_le_tsum fun xy => ?_
        by_cases h1 : goodXY xy
        · simp [h1]
        · by_cases h2 : xy.2 ++ xy.1 ∈ S n
          · by_cases h3 :
              HasLightNextBit (swapD n) (1 / ((q'.eval n : ℕ) : ℝ)) (xy.2 ++ xy.1)
            · have h3' := h3
              simp only [one_div] at h3'
              simp [h1, h2, h3']
            · have hmem : xy ∉ (D n).support := fun hm => h1 ⟨hm, h2, h3⟩
              have h0 : D n xy = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
              simp [h1, h2, h0]
          · simp [h1, h2]
      have hnotS :
          (((D n).map fun xy => decide (xy.2 ++ xy.1 ∉ S n)) true).toReal ≤
            1 / (4 * ((q.eval n : ℕ) : ℝ)) := by
        have hcomp := Probability.PMF.map_not_true (D n) fun xy => decide (xy.2 ++ xy.1 ∈ S n)
        have hcomp' :
            ((D n).map fun xy => decide (xy.2 ++ xy.1 ∉ S n)) =
            ((D n).map fun xy => !decide (xy.2 ++ xy.1 ∈ S n)) :=
          congrArg (D n).map (funext fun _ => decide_not)
        rw [hcomp', hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
          ENNReal.toReal_one]
        linarith
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) henn
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hto
      linarith
    have hcomp := Probability.PMF.map_not_true (D n) fun xy => decide (goodXY xy)
    have hcomp' :
        ((D n).map fun xy => decide (¬ goodXY xy)) =
        ((D n).map fun xy => !decide (goodXY xy)) :=
      congrArg (D n).map (funext fun _ => decide_not)
    rw [hcomp', hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one] at hbad_le
    have hsum_q : 1 / (4 * ((q.eval n : ℕ) : ℝ)) + 1 / (4 * ((q.eval n : ℕ) : ℝ)) =
        1 / (2 * ((q.eval n : ℕ) : ℝ)) := by
      have hq_ne : ((q.eval n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hq n).ne'
      field_simp [hq_ne]; ring
    linarith
  have hgood_props : ∀ xy : List Bool × List Bool, goodXY xy →
      (condRK (p.eval n) xy.1 xy.2 ≠ ⊤ ∧
        ((condRK (p.eval n) xy.1 xy.2).toNat : ℝ) ≤
          -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) + Real.logb 2 ((p.eval n : ℕ) : ℝ)) ∧
      1 - 1 / (2 * ((q.eval n : ℕ) : ℝ)) ≤
        (((ProbComp.eval (ProgEnc (xy, n))).map fun π =>
          decide ((π.length : ℝ) ≤
            -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) + Real.logb 2 ((p.eval n : ℕ) : ℝ) ∧
            2 / 3 ≤ randProb π xy.2 (p.eval n) xy.1)) true).toReal := by
    rintro ⟨x, y⟩ ⟨hxy_D, hS, hnoL⟩
    have hl := hD.support_len n (x, y) hxy_D
    have hyx_D : y ++ x ∈ (swapD n).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(x, y), hxy_D, rfl⟩
    obtain ⟨hrk_ne₀, hrk_le₀, hprog₀⟩ := hspec n (y ++ x) hS hyx_D n (by dsimp [ℓ]; omega)
    have hdrop : (y ++ x).drop n = x := by simp [hl.2]
    have htake : (y ++ x).take n = y := by simp [hl.2]
    have hlight0 : lightCountRange (swapD n) (1 / ((q'.eval n : ℕ) : ℝ)) (y ++ x) n (ℓ n) = 0 := by
      have hzero_all :
          lightCountRange (swapD n) (1 / ((q'.eval n : ℕ) : ℝ)) (y ++ x) 0 (ℓ n) = 0 :=
        lightCountRange_eq_zero_of_not_hasLightNextBit hnoL (ℓ n)
      rw [lightCountRange_eq] at hzero_all ⊢
      refine Nat.eq_zero_of_le_zero ((Finset.card_le_card ?_).trans_eq hzero_all)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
      exact ⟨⟨Nat.zero_le _, hi.1.2⟩, hi.2⟩
    have hpc : prefixCondProb (swapD n) x y = pairCondProb (D n) x y :=
      prefixCondProb_swapD_eq_pairCondProb (hD.support_len n) hl.1 hl.2
    rw [hdrop, htake] at hrk_ne₀ hrk_le₀ hprog₀
    rw [hlight0, hpc] at hrk_le₀ hprog₀
    have hlog_mono : Real.logb 2 ((pLog.eval n : ℕ) : ℝ) ≤ Real.logb 2 ((p.eval n : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num)
        (by exact_mod_cast (by have := hpLog_ge2 n; omega : 0 < pLog.eval n))
        (by exact_mod_cast (by simp [p] : pLog.eval n ≤ p.eval n))
    have hover := hpLog_spec n
    have hbound_le :
        (-Real.logb 2 (pairCondProb (D n) x y) +
          ((0 : ℕ) : ℝ) * (8 * ((max (ℓ n) 1).size : ℝ) + 10) +
          (2 * ((2 * max (ℓ n) 1 * arithQ' ℓ (fun m => q'.eval m) n).size : ℝ) +
            2 * ((max (ℓ n) 1).size : ℝ) + 2 * (n.size : ℝ) + (C₀ : ℝ))) ≤
        -Real.logb 2 (pairCondProb (D n) x y) + Real.logb 2 ((p.eval n : ℕ) : ℝ) := by
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith
    have hp_ge_p₀ : p₀.eval n ≤ p.eval n := by simp [p]
    have hrk_mono : condRK (p.eval n) x y ≤ condRK (p₀.eval n) x y :=
      condRKAt_anti_time (2 / 3) x y hp_ge_p₀
    have hrk_ne : condRK (p.eval n) x y ≠ ⊤ := ne_top_of_le_ne_top hrk_ne₀ hrk_mono
    have hrk_toNat : ((condRK (p.eval n) x y).toNat : ℝ) ≤
        -Real.logb 2 (pairCondProb (D n) x y) + Real.logb 2 ((p.eval n : ℕ) : ℝ) := by
      have h1 : (condRK (p.eval n) x y).toNat ≤ (condRK (p₀.eval n) x y).toNat := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrk_ne, ENat.natCast_toNat hrk_ne₀]
        exact hrk_mono
      have h1r : ((condRK (p.eval n) x y).toNat : ℝ) ≤ ((condRK (p₀.eval n) x y).toNat : ℝ) := by
        exact_mod_cast h1
      linarith
    have hq'_ge : 2 * q.eval n ≤ q'.eval n := by
      simp only [q', Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
    have hinv_q : 1 / ((q'.eval n : ℕ) : ℝ) ≤ 1 / (2 * ((q.eval n : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos (by omega : 0 < 2) (hq n))
        (by exact_mod_cast hq'_ge)
    have hprog :
        1 - 1 / (2 * ((q.eval n : ℕ) : ℝ)) ≤
          (((ProbComp.eval (ProgEnc ((x, y), n))).map fun π =>
            decide ((π.length : ℝ) ≤
              -Real.logb 2 (pairCondProb (D n) x y) + Real.logb 2 ((p.eval n : ℕ) : ℝ) ∧
              2 / 3 ≤ randProb π y (p.eval n) x)) true).toReal := by
      dsimp only [ProgEnc]
      refine (by linarith : 1 - 1 / (2 * ((q.eval n : ℕ) : ℝ)) ≤
        1 - 1 / ((q'.eval n : ℕ) : ℝ)).trans (hprog₀.trans
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_))
      refine PMF.map_true_mono _ fun π _ hπ => ?_
      simp only [decide_eq_true_eq] at hπ ⊢
      exact ⟨hπ.1.trans hbound_le,
        hπ.2.trans (randProb_mono_time π y x hp_ge_p₀)⟩
    exact ⟨⟨hrk_ne, hrk_toNat⟩, hprog⟩
  refine ⟨?_, ?_⟩
  · have hq_inv : 1 / (2 * ((q.eval n : ℕ) : ℝ)) ≤ 1 / ((q.eval n : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hq n) (by
        have : q.eval n ≤ 2 * q.eval n := by omega
        exact_mod_cast this)
    refine (by linarith : 1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
      1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))).trans (hgoodXY_prob.trans
        (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_))
    refine PMF.map_true_mono _ fun xy _ hxy => ?_
    simp only [decide_eq_true_eq] at hxy ⊢
    exact (hgood_props xy hxy).1
  · let inner : List Bool × List Bool → ℝ≥0∞ := fun xy =>
      ((ProbComp.eval (ProgEnc (xy, n))).map fun π =>
        decide ((π.length : ℝ) ≤
          -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) + Real.logb 2 ((p.eval n : ℕ) : ℝ) ∧
          2 / 3 ≤ randProb π xy.2 (p.eval n) xy.1)) true
    have hbind :
        (((D n).bind fun xy =>
          (ProbComp.eval (ProgEnc (xy, n))).map fun π =>
            decide ((π.length : ℝ) ≤
              -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) + Real.logb 2 ((p.eval n : ℕ) : ℝ) ∧
              2 / 3 ≤ randProb π xy.2 (p.eval n) xy.1)) true).toReal =
        ∑' xy : List Bool × List Bool, (D n xy).toReal * (inner xy).toReal := by
      rw [PMF.bind_apply,
        ENNReal.tsum_toReal_eq (fun xy => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      exact tsum_congr fun xy => ENNReal.toReal_mul
    rw [hbind]
    have hgood_lb :
        (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) *
          (((D n).map fun xy => decide (goodXY xy)) true).toReal ≤
        ∑' xy : List Bool × List Bool, (D n xy).toReal * (inner xy).toReal := by
      have htsum_good :
          (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) *
            (((D n).map fun xy => decide (goodXY xy)) true).toReal =
          ∑' xy : List Bool × List Bool,
            if goodXY xy then (D n xy).toReal * (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) else 0 := by
        rw [PMF.map_apply,
          ENNReal.tsum_toReal_eq (fun _ => by
            split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top),
          ← tsum_mul_left]
        refine tsum_congr fun xy => ?_
        by_cases hg : goodXY xy
        · simp [hg, mul_comm]
        · simp [hg]
      rw [htsum_good]
      refine Summable.tsum_le_tsum (fun xy => ?_) ?_ ?_
      · by_cases hg : goodXY xy
        · simp only [hg, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hgood_props xy hg).2 ENNReal.toReal_nonneg
        · simp only [hg, ↓reduceIte]
          exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · refine Summable.of_nonneg_of_le
          (fun xy => by
            split_ifs
            · exact mul_nonneg ENNReal.toReal_nonneg
                (by have : 1 / (2 * ((q.eval n : ℕ) : ℝ)) ≤ 1 := by
                      have hq1 : (1 : ℝ) ≤ (q.eval n : ℕ) := by exact_mod_cast hq n
                      rw [div_le_one (by positivity)]; linarith
                    linarith)
            · exact le_rfl)
          (fun xy => by
            split_ifs
            · exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity))
                ENNReal.toReal_nonneg).trans_eq (mul_one _)
            · exact ENNReal.toReal_nonneg)
          (Cslib.Probability.PMF.summable_toReal (D n))
      · refine Summable.of_nonneg_of_le
          (fun xy => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (fun xy => (mul_le_mul_of_nonneg_left (PMF.toReal_apply_le_one _ _)
            ENNReal.toReal_nonneg).trans_eq (mul_one _))
          (Cslib.Probability.PMF.summable_toReal (D n))
    have hprod_lb :
        (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) * (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) ≤
        (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) *
          (((D n).map fun xy => decide (goodXY xy)) true).toReal :=
      mul_le_mul_of_nonneg_left hgoodXY_prob (by
        have hq1 : (1 : ℝ) ≤ (q.eval n : ℕ) := by exact_mod_cast hq n
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith)
    have hsq_lb :
        1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
          (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) * (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) := by
      have hq_pos_r : (0 : ℝ) < (q.eval n : ℕ) := by exact_mod_cast hq n
      have heq : (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) * (1 - 1 / (2 * ((q.eval n : ℕ) : ℝ))) =
          1 - 1 / ((q.eval n : ℕ) : ℝ) + (1 / (2 * ((q.eval n : ℕ) : ℝ))) ^ 2 := by
        field_simp [hq_pos_r.ne']; ring
      rw [heq]
      linarith [sq_nonneg (1 / (2 * ((q.eval n : ℕ) : ℝ)))]
    exact hsq_lb.trans (hprod_lb.trans hgood_lb)

/-- **Theorem (`optimal coding-ae`, `sec_codingthm.tex:294`, `main.tex:234`)**:
if infinitely-often one-way functions do not exist, then for every `PolySamplablePair D`,
there exist a bivariate polynomial `p(n, k) = c * (n + k + 2) ^ d` (`c > 0`, `p n k ≥ 2`) and a
uniform strict PPT program encoder `ProgEnc` such that for **all** `n, k : ℕ`, BOTH:
1. `Pr_{(x, y) ~ D_n}[rK^{p(n, k)}(x | y) ≤ -log₂ D_n(x | y) + log₂ p(n, k)] ≥ 1 - 1 / (k + 1)`;
2. `Pr_{(x, y) ~ D_n, π ~ ProgEnc(((x, y), n), k)}[|π| ≤ -log₂ D_n(x | y) + log₂ p(n, k) ∧
     2/3 ≤ randProb π y (p(n, k)) x] ≥ 1 - 1 / (k + 1)`. -/
theorem thm_optimalCodingAE
    (hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F)
    {D : ℕ → PMF (List Bool × List Bool)} (hD : PolySamplablePair D) :
    ∃ (c d : ℕ) (ProgEnc : ((List Bool × List Bool) × ℕ) × ℕ → ProbComp (List Bool)),
      0 < c ∧
      IsPPTOn (encPair (encPair (encPair encBits encBits) encUnary) encUnary) encBits ProgEnc ∧
      let p : ℕ → ℕ → ℕ := fun n k => c * (n + k + 2) ^ d
      (∀ n k, 2 ≤ p n k) ∧
      ∀ n k : ℕ,
        1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
          (((D n).map fun xy =>
            decide (condRK (p n k) xy.1 xy.2 ≠ ⊤ ∧
              ((condRK (p n k) xy.1 xy.2).toNat : ℝ) ≤
                -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                  Real.logb 2 ((p n k : ℕ) : ℝ))) true).toReal ∧
        1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
          (((D n).bind fun xy =>
            (ProbComp.eval (ProgEnc ((xy, n), k))).map fun π =>
              decide ((π.length : ℝ) ≤
                -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                  Real.logb 2 ((p n k : ℕ) : ℝ) ∧
                2 / 3 ≤ randProb π xy.2 (p n k) xy.1)) true).toReal := by
  classical
  let D' : ℕ → PMF (List Bool) := fun M => (D M.unpair.1).map fun xy => xy.2 ++ xy.1
  let ℓ' : ℕ → ℕ := fun M => 2 * M.unpair.1
  have hℓ' : ComputableInPolyTime ℓ' encUnary encUnary := by dsimp [ℓ']; fun_prop
  have hD'_len : ∀ M z, z ∈ (D' M).support → z.length = ℓ' M := by
    intro M z hz
    rw [PMF.mem_support_map_iff] at hz
    rcases hz with ⟨xy, hxy, rfl⟩
    have hl := hD.support_len M.unpair.1 xy hxy
    simp [ℓ', hl.1, hl.2]; omega
  have hD' : PolySamplable D' ℓ' := by
    obtain ⟨sample, hs_ppt, hs_eval⟩ := hD.exists_sampler
    refine ⟨hℓ', hD'_len, ⟨fun M => (fun xy => xy.2 ++ xy.1) <$> sample M.unpair.1, ?_, fun M => by
      simp [D', ProbComp.eval_map, hs_eval M.unpair.1]⟩⟩
    exact (hs_ppt.preprocess
      ((ComputableInPolyTime.fst encUnary encUnary).comp ComputableInPolyTime.unary_unpair)).map
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.snd encBits encBits) (ComputableInPolyTime.fst encBits encBits))
  let q' : Polynomial ℕ := Polynomial.C 8 * (Polynomial.X + Polynomial.C 1) ^ 2
  have hq' : ∀ M, 0 < q'.eval M := fun M => by
    simp only [q', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    positivity
  obtain ⟨pReq, hpReq_pos, hnbp⟩ := thm_nbpToCoding hℓ' hD'_len hq'
  let s : Polynomial ℕ := Polynomial.C 4 * (Polynomial.X + Polynomial.C 1)
  have hs : ∀ M, 0 < s.eval M := fun M => by
    simp only [s, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    positivity
  obtain ⟨S, _, hNBP_S, hall⟩ := lemma_ioExtToNBA hnoIO hD' hpReq_pos hs
  obtain ⟨p₀, ProgEnc₀, C₀, hProg₀_ppt, _, _, hspec⟩ := hnbp hNBP_S
  obtain ⟨pLog, hpLog_ge2, _, hpLog_spec⟩ := exists_poly_logb_ge_arithOverhead hℓ' q' C₀
  let pUni : Polynomial ℕ := p₀ + pLog
  obtain ⟨cp, dp, hpUni_bd⟩ := (ComputableInPolyTime.unary_eval pUni).polyBounded.exists_le
  let c : ℕ := max cp 2
  let d : ℕ := 2 * dp
  have hc_pos : 0 < c := by omega
  have hpUni_le : ∀ n k, pUni.eval (Nat.pair n k) ≤ c * (n + k + 2) ^ d := by
    intro n k
    have h1 : pUni.eval (Nat.pair n k) ≤ cp * (Nat.pair n k + 1) ^ dp := by
      simpa [encUnary_apply] using hpUni_bd (Nat.pair n k)
    have hpair_le : Nat.pair n k ≤ (n + k + 1) ^ 2 := by
      unfold Nat.pair
      split_ifs <;> nlinarith
    have hbase : Nat.pair n k + 1 ≤ (n + k + 2) ^ 2 := by
      have hsq : (n + k + 1) ^ 2 + 1 ≤ (n + k + 2) ^ 2 := by
        simp only [Nat.pow_two]; nlinarith
      omega
    have hpow : (Nat.pair n k + 1) ^ dp ≤ (n + k + 2) ^ d := by
      dsimp only [d]
      rw [pow_mul]
      exact Nat.pow_le_pow_left hbase dp
    exact h1.trans (Nat.mul_le_mul (le_max_left cp 2) hpow)
  let ProgEnc : ((List Bool × List Bool) × ℕ) × ℕ → ProbComp (List Bool) := fun a =>
    ProgEnc₀ ((a.1.1.2 ++ a.1.1.1, Nat.pair a.1.2 a.2), a.1.2)
  have hProg_ppt :
      IsPPTOn (encPair (encPair (encPair encBits encBits) encUnary) encUnary) encBits ProgEnc := by
    let EIn := encPair (encPair (encPair encBits encBits) encUnary) encUnary
    have hx : ComputableInPolyTime (fun a : ((List Bool × List Bool) × ℕ) × ℕ => a.1.1.1)
        EIn encBits := by fun_prop
    have hy : ComputableInPolyTime (fun a : ((List Bool × List Bool) × ℕ) × ℕ => a.1.1.2)
        EIn encBits := by fun_prop
    have hn : ComputableInPolyTime (fun a : ((List Bool × List Bool) × ℕ) × ℕ => a.1.2)
        EIn encUnary := by fun_prop
    have hk : ComputableInPolyTime (fun a : ((List Bool × List Bool) × ℕ) × ℕ => a.2)
        EIn encUnary := by fun_prop
    have hpair : ComputableInPolyTime
        (fun a : ((List Bool × List Bool) × ℕ) × ℕ => Nat.pair a.1.2 a.2) EIn encUnary := by
      unfold Nat.pair
      exact (ComputableInPolyTime.unary_lt' hn hk).ite_decide
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk hk) hn)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hn hn) hn) hk)
    exact hProg₀_ppt.preprocess (((ComputableInPolyTime.bitsAppend hy hx).prod hpair).prod hn)
  refine ⟨c, d, ProgEnc, hc_pos, hProg_ppt, fun n k => ?_, fun n k => ?_⟩
  · have h2 : 2 ≤ c := le_max_right cp 2
    have hpow : 1 ≤ (n + k + 2) ^ d := Nat.one_le_pow d _ (by omega)
    nlinarith
  · let M := Nat.pair n k
    have hM_unpair : M.unpair.1 = n := by simp [M, Nat.unpair_pair]
    have hk_le_M : k ≤ M := Nat.right_le_pair n k
    have hn_le_M : n ≤ M := Nat.left_le_pair n k
    have hD'_eq : D' M = (D n).map fun xy => xy.2 ++ xy.1 := by simp [D', hM_unpair]
    have hℓ'_eq : ℓ' M = 2 * n := by simp [ℓ', hM_unpair]
    have hS_prob : 1 - 1 / (4 * ((M + 1 : ℕ) : ℝ)) ≤
        (((D n).map fun xy => decide (xy.2 ++ xy.1 ∈ S M)) true).toReal := by
      have hs_eval : ((s.eval M : ℕ) : ℝ) = 4 * ((M + 1 : ℕ) : ℝ) := by
        simp [s, Polynomial.eval_mul, Polynomial.eval_add, Nat.cast_mul, Nat.cast_add]
      rw [← hs_eval]
      refine (hall M).trans (le_of_eq ?_)
      rw [← pmf_map_decide_true_eq_toOuterMeasure]
      simp [D', hM_unpair, PMF.map_comp, Function.comp_def]
    have hlight_prob :
        (((D n).map fun xy =>
          decide (HasLightNextBit (D' M) (1 / ((q'.eval M : ℕ) : ℝ)) (xy.2 ++ xy.1))) true).toReal ≤
          1 / (4 * ((M + 1 : ℕ) : ℝ)) := by
      have hq'_eq : ((q'.eval M : ℕ) : ℝ) = 8 * ((M + 1 : ℕ) : ℝ) ^ 2 := by
        simp only [q', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        push_cast; ring
      have hhalf : 1 / ((q'.eval M : ℕ) : ℝ) < 1 / 2 := by
        have hge8 : 8 ≤ q'.eval M := by
          have : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
          simp only [q', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X]
          nlinarith
        exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
          (by exact_mod_cast hge8)).trans_lt (by norm_num)
      have hbd := prob_hasLightNextBit_le (D' M) (ℓ' M) (hD'_len M) (by positivity) hhalf
      rw [← pmf_map_decide_true_eq_toOuterMeasure] at hbd
      have hmap_eq :
          ((D n).map fun xy =>
            decide (HasLightNextBit (D' M) (1 / ((q'.eval M : ℕ) : ℝ)) (xy.2 ++ xy.1))) =
          ((D' M).map fun z =>
            decide (HasLightNextBit (D' M) (1 / ((q'.eval M : ℕ) : ℝ)) z)) := by
        simp [D', hM_unpair, PMF.map_comp, Function.comp_def]
      rw [hmap_eq]
      refine hbd.trans ?_
      have hℓ'_le : (ℓ' M : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) := by
        rw [hℓ'_eq]
        exact_mod_cast (by omega : 2 * n ≤ 2 * (M + 1))
      have hM1_pos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
      calc (ℓ' M : ℝ) * (1 / ((q'.eval M : ℕ) : ℝ))
          ≤ (2 * ((M + 1 : ℕ) : ℝ)) * (1 / (8 * ((M + 1 : ℕ) : ℝ) ^ 2)) := by
            rw [hq'_eq]
            exact mul_le_mul_of_nonneg_right hℓ'_le (by positivity)
        _ = 1 / (4 * ((M + 1 : ℕ) : ℝ)) := by
            field_simp [hM1_pos.ne']; ring
    let goodXY : List Bool × List Bool → Prop := fun xy =>
      xy ∈ (D n).support ∧
      xy.2 ++ xy.1 ∈ S M ∧
      ¬ HasLightNextBit (D' M) (1 / ((q'.eval M : ℕ) : ℝ)) (xy.2 ++ xy.1)
    have hgoodXY_prob : 1 - 1 / (2 * ((M + 1 : ℕ) : ℝ)) ≤
        (((D n).map fun xy => decide (goodXY xy)) true).toReal := by
      have hbad_le :
          (((D n).map fun xy => decide (¬ goodXY xy)) true).toReal ≤
            1 / (4 * ((M + 1 : ℕ) : ℝ)) + 1 / (4 * ((M + 1 : ℕ) : ℝ)) := by
        have henn :
            ((D n).map fun xy => decide (¬ goodXY xy)) true ≤
            ((D n).map fun xy => decide (xy.2 ++ xy.1 ∉ S M)) true +
            ((D n).map fun xy =>
              decide (HasLightNextBit (D' M) (1 / ((q'.eval M : ℕ) : ℝ))
                (xy.2 ++ xy.1))) true := by
          simp_rw [PMF.map_apply]
          rw [← tsum_add]
          refine tsum_le_tsum fun xy => ?_
          by_cases h1 : goodXY xy
          · simp [h1]
          · by_cases h2 : xy.2 ++ xy.1 ∈ S M
            · by_cases h3 :
                HasLightNextBit (D' M) (1 / ((q'.eval M : ℕ) : ℝ)) (xy.2 ++ xy.1)
              · have h3' := h3
                simp only [one_div] at h3'
                simp [h1, h2, h3']
              · have hmem : xy ∉ (D n).support := fun hm => h1 ⟨hm, h2, h3⟩
                have h0 : D n xy = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
                simp [h1, h2, h0]
            · simp [h1, h2]
        have hnotS :
            (((D n).map fun xy => decide (xy.2 ++ xy.1 ∉ S M)) true).toReal ≤
              1 / (4 * ((M + 1 : ℕ) : ℝ)) := by
          have hcomp := Probability.PMF.map_not_true (D n) fun xy => decide (xy.2 ++ xy.1 ∈ S M)
          have hcomp' :
              ((D n).map fun xy => decide (xy.2 ++ xy.1 ∉ S M)) =
              ((D n).map fun xy => !decide (xy.2 ++ xy.1 ∈ S M)) :=
            congrArg (D n).map (funext fun _ => decide_not)
          rw [hcomp', hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
            ENNReal.toReal_one]
          linarith
        have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) henn
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hto
        linarith
      have hcomp := Probability.PMF.map_not_true (D n) fun xy => decide (goodXY xy)
      have hcomp' :
          ((D n).map fun xy => decide (¬ goodXY xy)) =
          ((D n).map fun xy => !decide (goodXY xy)) :=
        congrArg (D n).map (funext fun _ => decide_not)
      rw [hcomp', hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
        ENNReal.toReal_one] at hbad_le
      have hsum_M : 1 / (4 * ((M + 1 : ℕ) : ℝ)) + 1 / (4 * ((M + 1 : ℕ) : ℝ)) =
          1 / (2 * ((M + 1 : ℕ) : ℝ)) := by
        have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hM1]; ring
      linarith
    have hgood_props : ∀ xy : List Bool × List Bool, goodXY xy →
        (condRK (c * (n + k + 2) ^ d) xy.1 xy.2 ≠ ⊤ ∧
          ((condRK (c * (n + k + 2) ^ d) xy.1 xy.2).toNat : ℝ) ≤
            -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
              Real.logb 2 ((c * (n + k + 2) ^ d : ℕ) : ℝ)) ∧
        1 - 1 / (2 * ((M + 1 : ℕ) : ℝ)) ≤
          (((ProbComp.eval (ProgEnc ((xy, n), k))).map fun π =>
            decide ((π.length : ℝ) ≤
              -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                Real.logb 2 ((c * (n + k + 2) ^ d : ℕ) : ℝ) ∧
              2 / 3 ≤ randProb π xy.2 (c * (n + k + 2) ^ d) xy.1)) true).toReal := by
      rintro ⟨x, y⟩ ⟨hxy_D, hS, hnoL⟩
      have hl := hD.support_len n (x, y) hxy_D
      have hyx_D : y ++ x ∈ (D' M).support := by
        rw [hD'_eq, PMF.mem_support_map_iff]
        exact ⟨(x, y), hxy_D, rfl⟩
      obtain ⟨hrk_ne₀, hrk_le₀, hprog₀⟩ := hspec M (y ++ x) hS hyx_D n (by rw [hℓ'_eq]; omega)
      have hdrop : (y ++ x).drop n = x := by simp [hl.2]
      have htake : (y ++ x).take n = y := by simp [hl.2]
      have hlight0 : lightCountRange (D' M) (1 / ((q'.eval M : ℕ) : ℝ)) (y ++ x) n (ℓ' M) = 0 := by
        have hzero_all :
            lightCountRange (D' M) (1 / ((q'.eval M : ℕ) : ℝ)) (y ++ x) 0 (ℓ' M) = 0 :=
          lightCountRange_eq_zero_of_not_hasLightNextBit hnoL (ℓ' M)
        rw [lightCountRange_eq] at hzero_all ⊢
        refine Nat.eq_zero_of_le_zero ((Finset.card_le_card ?_).trans_eq hzero_all)
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
        exact ⟨⟨Nat.zero_le _, hi.1.2⟩, hi.2⟩
      have hpc : prefixCondProb (D' M) x y = pairCondProb (D n) x y := by
        rw [hD'_eq]
        exact prefixCondProb_swapD_eq_pairCondProb (hD.support_len n) hl.1 hl.2
      rw [hdrop, htake] at hrk_ne₀ hrk_le₀ hprog₀
      rw [hlight0, hpc] at hrk_le₀ hprog₀
      have hpUni_gt0 : 0 < pUni.eval M := by
        have := hpLog_ge2 M; simp only [pUni, Polynomial.eval_add]; omega
      have hlog_mono : Real.logb 2 ((pLog.eval M : ℕ) : ℝ) ≤
          Real.logb 2 ((c * (n + k + 2) ^ d : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num)
          (by exact_mod_cast (by have := hpLog_ge2 M; omega : 0 < pLog.eval M))
          (by
            have h1 : pLog.eval M ≤ pUni.eval M := by simp [pUni]
            exact_mod_cast h1.trans (hpUni_le n k))
      have hover := hpLog_spec M
      have hbound_le :
          (-Real.logb 2 (pairCondProb (D n) x y) +
            ((0 : ℕ) : ℝ) * (8 * ((max (ℓ' M) 1).size : ℝ) + 10) +
            (2 * ((2 * max (ℓ' M) 1 * arithQ' ℓ' (fun m => q'.eval m) M).size : ℝ) +
              2 * ((max (ℓ' M) 1).size : ℝ) + 2 * (M.size : ℝ) + (C₀ : ℝ))) ≤
          -Real.logb 2 (pairCondProb (D n) x y) + Real.logb 2 ((c * (n + k + 2) ^ d : ℕ) : ℝ) := by
        simp only [Nat.cast_zero, zero_mul, add_zero]
        linarith
      have hp_ge_p₀ : p₀.eval M ≤ c * (n + k + 2) ^ d := by
        have h1 : p₀.eval M ≤ pUni.eval M := by simp [pUni]
        exact h1.trans (hpUni_le n k)
      have hrk_mono : condRK (c * (n + k + 2) ^ d) x y ≤ condRK (p₀.eval M) x y :=
        condRKAt_anti_time (2 / 3) x y hp_ge_p₀
      have hrk_ne : condRK (c * (n + k + 2) ^ d) x y ≠ ⊤ :=
        ne_top_of_le_ne_top hrk_ne₀ hrk_mono
      have hrk_toNat : ((condRK (c * (n + k + 2) ^ d) x y).toNat : ℝ) ≤
          -Real.logb 2 (pairCondProb (D n) x y) +
            Real.logb 2 ((c * (n + k + 2) ^ d : ℕ) : ℝ) := by
        have h1 : (condRK (c * (n + k + 2) ^ d) x y).toNat ≤ (condRK (p₀.eval M) x y).toNat := by
          rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrk_ne, ENat.natCast_toNat hrk_ne₀]
          exact hrk_mono
        have h1r : ((condRK (c * (n + k + 2) ^ d) x y).toNat : ℝ) ≤
            ((condRK (p₀.eval M) x y).toNat : ℝ) := by exact_mod_cast h1
        linarith
      have hq'_ge : 2 * (M + 1) ≤ q'.eval M := by
        have h1 : 1 ≤ M + 1 := by omega
        have hsq : M + 1 ≤ (M + 1) ^ 2 := Nat.le_self_pow (by omega) _
        simp only [q', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        nlinarith
      have hinv_q : 1 / ((q'.eval M : ℕ) : ℝ) ≤ 1 / (2 * ((M + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq'_ge)
      have hprog :
          1 - 1 / (2 * ((M + 1 : ℕ) : ℝ)) ≤
            (((ProbComp.eval (ProgEnc (((x, y), n), k))).map fun π =>
              decide ((π.length : ℝ) ≤
                -Real.logb 2 (pairCondProb (D n) x y) +
                  Real.logb 2 ((c * (n + k + 2) ^ d : ℕ) : ℝ) ∧
                2 / 3 ≤ randProb π y (c * (n + k + 2) ^ d) x)) true).toReal := by
        dsimp only [ProgEnc, M]
        refine (by linarith : 1 - 1 / (2 * ((M + 1 : ℕ) : ℝ)) ≤
          1 - 1 / ((q'.eval M : ℕ) : ℝ)).trans (hprog₀.trans
            (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_))
        refine PMF.map_true_mono _ fun π _ hπ => ?_
        simp only [decide_eq_true_eq] at hπ ⊢
        exact ⟨hπ.1.trans hbound_le,
          hπ.2.trans (randProb_mono_time π y x hp_ge_p₀)⟩
      exact ⟨⟨hrk_ne, hrk_toNat⟩, hprog⟩
    have hM_ge_k : k + 1 ≤ M + 1 := Nat.succ_le_succ hk_le_M
    have hk_inv : 1 / ((M + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hM_ge_k)
    refine ⟨?_, ?_⟩
    · have h2M_inv : 1 / (2 * ((M + 1 : ℕ) : ℝ)) ≤ 1 / ((M + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : M + 1 ≤ 2 * (M + 1)))
      refine (by linarith : 1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
        1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))).trans (hgoodXY_prob.trans
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_))
      refine PMF.map_true_mono _ fun xy _ hxy => ?_
      simp only [decide_eq_true_eq] at hxy ⊢
      exact (hgood_props xy hxy).1
    · let inner : List Bool × List Bool → ℝ≥0∞ := fun xy =>
        ((ProbComp.eval (ProgEnc ((xy, n), k))).map fun π =>
          decide ((π.length : ℝ) ≤
            -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
              Real.logb 2 ((c * (n + k + 2) ^ d : ℕ) : ℝ) ∧
            2 / 3 ≤ randProb π xy.2 (c * (n + k + 2) ^ d) xy.1)) true
      have hbind :
          (((D n).bind fun xy =>
            (ProbComp.eval (ProgEnc ((xy, n), k))).map fun π =>
              decide ((π.length : ℝ) ≤
                -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                  Real.logb 2 ((c * (n + k + 2) ^ d : ℕ) : ℝ) ∧
                2 / 3 ≤ randProb π xy.2 (c * (n + k + 2) ^ d) xy.1)) true).toReal =
          ∑' xy : List Bool × List Bool, (D n xy).toReal * (inner xy).toReal := by
        rw [PMF.bind_apply,
          ENNReal.tsum_toReal_eq (fun xy => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        exact tsum_congr fun xy => ENNReal.toReal_mul
      rw [hbind]
      have hgood_lb :
          (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) *
            (((D n).map fun xy => decide (goodXY xy)) true).toReal ≤
          ∑' xy : List Bool × List Bool, (D n xy).toReal * (inner xy).toReal := by
        have htsum_good :
            (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) *
              (((D n).map fun xy => decide (goodXY xy)) true).toReal =
            ∑' xy : List Bool × List Bool,
              if goodXY xy then (D n xy).toReal * (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) else 0 := by
          rw [PMF.map_apply,
            ENNReal.tsum_toReal_eq (fun _ => by
              split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top),
            ← tsum_mul_left]
          refine tsum_congr fun xy => ?_
          by_cases hg : goodXY xy
          · simp [hg, mul_comm]
          · simp [hg]
        rw [htsum_good]
        refine Summable.tsum_le_tsum (fun xy => ?_) ?_ ?_
        · by_cases hg : goodXY xy
          · simp only [hg, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (hgood_props xy hg).2 ENNReal.toReal_nonneg
          · simp only [hg, ↓reduceIte]
            exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        · refine Summable.of_nonneg_of_le
            (fun xy => by
              split_ifs
              · exact mul_nonneg ENNReal.toReal_nonneg
                  (by have : 1 / (2 * ((M + 1 : ℕ) : ℝ)) ≤ 1 := by
                        rw [div_le_one (by positivity)]
                        exact_mod_cast (by omega : 1 ≤ 2 * (M + 1))
                      linarith)
              · exact le_rfl)
            (fun xy => by
              split_ifs
              · exact (mul_le_mul_of_nonneg_left
                  (sub_le_self 1 (by positivity))
                  ENNReal.toReal_nonneg).trans_eq (mul_one _)
              · exact ENNReal.toReal_nonneg)
            (Cslib.Probability.PMF.summable_toReal (D n))
        · refine Summable.of_nonneg_of_le
            (fun xy => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (fun xy => (mul_le_mul_of_nonneg_left (PMF.toReal_apply_le_one _ _)
              ENNReal.toReal_nonneg).trans_eq (mul_one _))
            (Cslib.Probability.PMF.summable_toReal (D n))
      have hprod_lb :
          (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) * (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) ≤
          (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) *
            (((D n).map fun xy => decide (goodXY xy)) true).toReal :=
        mul_le_mul_of_nonneg_left hgoodXY_prob (by
          rw [sub_nonneg, div_le_one (by positivity)]
          exact_mod_cast (by omega : 1 ≤ 2 * (M + 1)))
      have hsq_lb :
          1 - 1 / ((M + 1 : ℕ) : ℝ) ≤
            (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) * (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) := by
        have hM1_pos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
        have heq : (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) * (1 - 1 / (2 * ((M + 1 : ℕ) : ℝ))) =
            1 - 1 / ((M + 1 : ℕ) : ℝ) + (1 / (2 * ((M + 1 : ℕ) : ℝ))) ^ 2 := by
          field_simp [hM1_pos.ne']; ring
        rw [heq]
        linarith [sq_nonneg (1 / (2 * ((M + 1 : ℕ) : ℝ)))]
      exact (by linarith : 1 - 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 - 1 / ((M + 1 : ℕ) : ℝ)).trans
        (hsq_lb.trans (hprod_lb.trans hgood_lb))

end Papers.arxiv_2409_12744
