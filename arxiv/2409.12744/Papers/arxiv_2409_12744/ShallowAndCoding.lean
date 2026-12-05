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

public import Papers.arxiv_2409_12744.BinaryParamBridge
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Kolmogorov.LevinCoding
import CslibFrontier.Computability.Kolmogorov.Partrec
import CslibFrontier.Computability.Kolmogorov.PrefixFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Probability.BitString.AffineHash.Word
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PairwiseIndependentHash.Retention
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Computability.Primrec.List

/-!
# Success Amplification, `pK` Coding, Computational Shallowness, and Levin Coding

This file formalizes the remaining core tools of Section 2 (`sec_preliminaries.tex`) of
arXiv:2409.12744:

* `Papers.arxiv_2409_12744.condRK_success_amplification` and
  `Papers.arxiv_2409_12744.rk_success_amplification`: Lemma `l:success_amp` (success
  amplification for `rK^t` from `2/3` to `1 - 1/q` via majority voting and Chernoff bounds,
  using `BinaryParamBridge` to encode `(t, M)` in `O(log t + log log q)` bits).
* `Papers.arxiv_2409_12744.pk_coding_theorem`: probabilistic time-bounded Kolmogorov coding
  `pK^t(x) ≤ ⌈-log₂ D_n(x)⌉ + O(log n)` for every polynomial-time samplable distribution family
  `D`, proved via pairwise-independent affine hashing (`wordAffineHash` + `Retention`).
* `Papers.arxiv_2409_12744.incompressible_kPlain` and
  `Papers.arxiv_2409_12744.random_string_computationally_shallow`: Lemma
  `lemma:random string is computationally shallow` (`Pr[cd^t(x) > α] ≤ 2^{-α + O(log n)}`).
* `Papers.arxiv_2409_12744.levin_coding_computable`,
  `Papers.arxiv_2409_12744.levin_coding_computablePair_cond`,
  `Papers.arxiv_2409_12744.levin_coding_computablePair_joint`, and
  `Papers.arxiv_2409_12744.levin_coding_computablePair_snd`: Theorem `t:coding` (Levin's coding
  theorem for computable distributions and computable pair distributions).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Cslib.BitString.LinearHash Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Success amplification for `rK^t` (`l:success_amp`) -/

private lemma pmf_bool_true_add_false (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  have h1 : p true + p false = 1 := by
    have := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at this
    exact this
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]

private lemma mem_support_uniformList_len {n : ℕ} {u : List Bool}
    (hu : u ∈ (BitString.uniformList n).support) : u.length = n := by
  by_contra hne
  have hzero : BitString.uniformList n u = 0 := by
    rw [BitString.uniformList, PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun v => by
      have hneq : u ≠ List.ofFn v := fun h => hne (by rw [h, List.length_ofFn])
      simp [hneq]
  exact Function.mem_support.mp hu hzero

/-- Majority finder over a list of `Option (List Bool)`: returns the first `some z` whose count
strictly exceeds `outs.length / 2`, or `[]` if none exists. -/
private def majorityOption (outs : List (Option (List Bool))) : List Bool :=
  (outs.find? (fun o =>
      o.elim false (fun z => decide (outs.length < 2 * outs.count (some z))))).elim []
    (fun o => o.elim [] id)

private lemma majorityOption_eq_of_strict_majority {outs : List (Option (List Bool))}
    {x : List Bool} (h : outs.length / 2 < outs.count (some x)) :
    majorityOption outs = x := by
  unfold majorityOption
  set pred : Option (List Bool) → Bool := fun o =>
    o.elim false (fun z => decide (outs.length < 2 * outs.count (some z)))
  have hex : ∃ o ∈ outs, pred o = true := by
    have hpos : 0 < outs.count (some x) := by omega
    refine ⟨some x, List.count_pos_iff.mp hpos, ?_⟩
    simp only [pred, Option.elim_some, decide_eq_true_eq]
    omega
  have hne : outs.find? pred ≠ none := by
    intro hnone
    rcases hex with ⟨o, ho, hpred⟩
    exact absurd (List.find?_eq_none.mp hnone o ho) (by simp [hpred])
  rcases Option.ne_none_iff_exists'.mp hne with ⟨o, ho⟩
  change (outs.find? pred).elim [] (fun o => o.elim [] id) = x
  rw [ho]
  have hpred_o : pred o = true := List.find?_some ho
  cases o with
  | none => simp [pred] at hpred_o
  | some z =>
    simp only [pred, Option.elim_some, decide_eq_true_eq] at hpred_o
    simp only [Option.elim_some, id_eq]
    by_contra hzx
    have hsum : outs.count (some x) + outs.count (some z) ≤ outs.length := by
      have hfilt : (outs.filter (fun a => a == some x || a == some z)).length ≤ outs.length :=
        List.length_filter_le _ _
      have hadd : ∀ l : List (Option (List Bool)),
          l.count (some x) + l.count (some z) =
            (l.filter (fun a => a == some x || a == some z)).length := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.count_cons, List.count_cons, List.filter_cons]
          by_cases hax : a = some x
          · subst hax
            have hne' : (some x == some z) = false :=
              beq_false_of_ne (fun heq => hzx (Option.some.inj heq).symm)
            simp only [beq_self_eq_true, hne', Bool.true_or, ite_true, List.length_cons,
              Bool.false_eq_true, ite_false]
            omega
          · by_cases haz : a = some z
            · subst haz
              have hne' : (some z == some x) = false :=
                beq_false_of_ne (fun heq => hzx (Option.some.inj heq))
              simp only [beq_self_eq_true, hne', Bool.or_true, ite_true, List.length_cons,
                Bool.false_eq_true, ite_false]
              omega
            · have h1 : (a == some x) = false := beq_false_of_ne hax
              have h2 : (a == some z) = false := beq_false_of_ne haz
              simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ite_false]
              omega
      have := hadd outs
      omega
    omega

private lemma computableInPolyTime_majorityOption :
    ComputableInPolyTime majorityOption (encList (encOption encBits)) encBits := by
  let encO := encOption encBits
  let encL := encList encO
  have hlen : ComputableInPolyTime (fun outs : List (Option (List Bool)) => outs.length)
      encL encUnary := ComputableInPolyTime.length encO
  have hpred : ComputableInPolyTime
      (fun po : List (Option (List Bool)) × Option (List Bool) =>
        po.2.elim false (fun z => decide (po.1.length < 2 * po.1.count (some z))))
      (encPair encL encO) encBool := by
    let g : List (Option (List Bool)) × List Bool → Bool :=
      fun pz => decide (pz.1.length < 2 * pz.1.count (some pz.2))
    have hg : ComputableInPolyTime g (encPair encL encBits) encBool := by
      have h1 : ComputableInPolyTime
          (fun pz : List (Option (List Bool)) × List Bool => pz.1.length)
          (encPair encL encBits) encUnary :=
        hlen.comp (ComputableInPolyTime.fst encL encBits)
      have h2 : ComputableInPolyTime
          (fun pz : List (Option (List Bool)) × List Bool => 2 * pz.1.count (some pz.2))
          (encPair encL encBits) encUnary := by
        have hlist : ComputableInPolyTime
            (fun pz : List (Option (List Bool)) × List Bool => pz.1)
            (encPair encL encBits) encL := ComputableInPolyTime.fst encL encBits
        have hval : ComputableInPolyTime
            (fun pz : List (Option (List Bool)) × List Bool => (some pz.2 : Option (List Bool)))
            (encPair encL encBits) encO :=
          (ComputableInPolyTime.optionSome encBits).comp (ComputableInPolyTime.snd encL encBits)
        have hcnt := ComputableInPolyTime.countWithInput hlist hval
        exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hcnt
      exact ComputableInPolyTime.unary_lt' h1 h2
    exact ComputableInPolyTime.optionElimWithInput
      (ComputableInPolyTime.snd encL encO)
      (ComputableInPolyTime.const false)
      (hg.comp (ComputableInPolyTime.pair
        ((ComputableInPolyTime.fst encL encO).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)))
  have hfind : ComputableInPolyTime
      (fun outs : List (Option (List Bool)) =>
        outs.find? (fun o =>
          o.elim false (fun z => decide (outs.length < 2 * outs.count (some z)))))
      encL (encOption encO) :=
    ComputableInPolyTime.findWithInput ComputableInPolyTime.id' hpred
  have hinner : ComputableInPolyTime
      (fun o : Option (List Bool) => o.elim ([] : List Bool) id)
      encO encBits :=
    ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const []) (ComputableInPolyTime.snd encO encBits)
  exact ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const [])
    (hinner.comp (ComputableInPolyTime.snd encL encO))

private lemma exp_neg_clog_le {q : ℕ} (hq : 1 ≤ q) :
    Real.exp (-((Nat.clog 2 q + 1 : ℕ) : ℝ)) ≤ 1 / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hle : (q : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 q) := by
    exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) q
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : (2 : ℝ) ^ (Nat.clog 2 q) ≤ Real.exp ((Nat.clog 2 q : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (Nat.clog 2 q)
        ≤ (Real.exp 1) ^ (Nat.clog 2 q) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp ((Nat.clog 2 q : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
  have hle_exp : (q : ℝ) ≤ Real.exp ((Nat.clog 2 q + 1 : ℕ) : ℝ) := by
    calc (q : ℝ) ≤ Real.exp ((Nat.clog 2 q : ℕ) : ℝ) := hle.trans hpow
      _ ≤ Real.exp ((Nat.clog 2 q + 1 : ℕ) : ℝ) :=
        Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ _)
  rw [Real.exp_neg, le_div_iff₀ hqpos]
  calc (Real.exp ((Nat.clog 2 q + 1 : ℕ) : ℝ))⁻¹ * (q : ℝ)
      ≤ (Real.exp ((Nat.clog 2 q + 1 : ℕ) : ℝ))⁻¹ *
          Real.exp ((Nat.clog 2 q + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hle_exp (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'

private lemma chernoff_majority_bound (M t : ℕ) (p y x : List Bool)
    (hp_prob : (2 / 3 : ℝ) ≤ randProb p y t x) :
    (((PMF.uniformOfFintype (Fin M → BitString t)).map fun blocks =>
      decide (majorityOption (List.ofFn fun i : Fin M =>
        condRandRunFor p y (List.ofFn (blocks i)) t) = x)) false).toReal ≤
      Real.exp (-((1 / 4 : ℝ) ^ 2 * ((2 / 3 : ℝ) * (M : ℝ)) / 2)) := by
  let decBlocks : (Fin M → BitString t) → Bool := fun blocks =>
    decide (majorityOption (List.ofFn fun i : Fin M =>
      condRandRunFor p y (List.ofFn (blocks i)) t) = x)
  let qbit : PMF (BitString t) := PMF.uniformOfFintype (BitString t)
  have hpi_eq : PMF.uniformOfFintype (Fin M → BitString t) =
      PMF.pi (fun _ : Fin M => qbit) := by
    ext blocks
    simp only [qbit, PMF.uniformOfFintype_apply, PMF.pi_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  let score : ∀ _ : Fin M, BitString t → ℝ := fun _ r =>
    if condRandRunFor p y (List.ofFn r) t = some x then 1 else 0
  have hscore_icc : ∀ (i : Fin M) (r : BitString t), r ∈ qbit.support →
      score i r ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ r _; dsimp only [score]; split_ifs <;> simp
  have hmean_one : ∀ i : Fin M, ∑ r : BitString t, (qbit r).toReal * score i r =
      randProb p y t x := by
    intro i
    rw [randProb_eq]
    have h1 : (BitString.uniformList t).map (fun r => decide (condRandRunFor p y r t = some x)) =
        qbit.map (fun r => decide (condRandRunFor p y (List.ofFn r) t = some x)) := by
      simp [BitString.uniformList, qbit, PMF.map_comp, Function.comp_def]
    rw [h1, PMF.map_apply]
    rw [ENNReal.tsum_toReal_eq (fun r => by
      by_cases h : true = decide (condRandRunFor p y (List.ofFn r) t = some x) <;>
        simp [h, PMF.apply_ne_top])]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [score]
    by_cases h : condRandRunFor p y (List.ofFn r) t = some x <;> simp [h]
  have hmean_sum : (2 / 3 : ℝ) * (M : ℝ) ≤
      ∑ i : Fin M, ∑ r : BitString t, (qbit r).toReal * score i r := by
    calc (2 / 3 : ℝ) * (M : ℝ)
        ≤ (M : ℝ) * randProb p y t x := by nlinarith
      _ = ∑ _i : Fin M, randProb p y t x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ i : Fin M, ∑ r : BitString t, (qbit r).toReal * score i r :=
          Finset.sum_congr rfl fun i _ => (hmean_one i).symm
  have hchernoff := PMF.pi_sum_le_one_sub_mul (fun _ : Fin M => qbit) score hscore_icc
    (μ := (2 / 3 : ℝ) * (M : ℝ)) (δ := (1 / 4 : ℝ)) hmean_sum (by norm_num)
  have hbad_sub : {blocks : Fin M → BitString t | decBlocks blocks = false} ⊆
      {blocks : Fin M → BitString t |
        ∑ i : Fin M, score i (blocks i) ≤ (1 - (1 / 4 : ℝ)) * ((2 / 3 : ℝ) * (M : ℝ))} := by
    intro blocks hfalse
    simp only [Set.mem_ofPred] at hfalse ⊢
    have hnot_maj : ¬ (M / 2 < (List.ofFn fun i : Fin M =>
        condRandRunFor p y (List.ofFn (blocks i)) t).count (some x)) := by
      intro hmaj
      have hlen_ofFn : (List.ofFn fun i : Fin M =>
          condRandRunFor p y (List.ofFn (blocks i)) t).length = M := List.length_ofFn
      have heq := majorityOption_eq_of_strict_majority (by rw [hlen_ofFn]; exact hmaj)
      simp [decBlocks, heq] at hfalse
    have hcount_eq : ∑ i : Fin M, score i (blocks i) =
        (((List.ofFn fun i : Fin M =>
          condRandRunFor p y (List.ofFn (blocks i)) t).count (some x) : ℕ) : ℝ) := by
      have hcard : (List.ofFn fun i : Fin M =>
          condRandRunFor p y (List.ofFn (blocks i)) t).count (some x) =
          (Finset.univ.filter fun i : Fin M =>
            condRandRunFor p y (List.ofFn (blocks i)) t = some x).card := by
        rw [List.count_eq_countP, List.countP_ofFn]
        simp only [Fin.sum_univ_def, Finset.card_filter, beq_iff_eq]
      rw [hcard, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [score]; split_ifs <;> simp
    rw [hcount_eq]
    have hle_nat : (List.ofFn fun i : Fin M =>
        condRandRunFor p y (List.ofFn (blocks i)) t).count (some x) ≤ M / 2 := by omega
    have hdiv_le : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
      have : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
      have : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    have h1 : (((List.ofFn fun i : Fin M =>
        condRandRunFor p y (List.ofFn (blocks i)) t).count (some x) : ℕ) : ℝ) ≤
        (M : ℝ) / 2 := le_trans (by exact_mod_cast hle_nat) hdiv_le
    linarith
  have hmeas : ((PMF.uniformOfFintype (Fin M → BitString t)).map decBlocks) false =
      (PMF.pi (fun _ : Fin M => qbit)).toOuterMeasure {blocks | decBlocks blocks = false} := by
    rw [hpi_eq, PMF.toOuterMeasure_apply, PMF.map_apply]
    refine tsum_congr fun blocks => ?_
    by_cases h : decBlocks blocks = false
    · rw [Set.indicator_of_mem h, h]; simp
    · rw [Set.indicator_of_notMem h]; split_ifs with heq
      · exact absurd heq.symm h
      · rfl
  change (((PMF.uniformOfFintype (Fin M → BitString t)).map decBlocks) false).toReal ≤ _
  rw [hmeas]
  have htop : (PMF.pi (fun _ : Fin M => qbit)).toOuterMeasure
        {blocks | ∑ i : Fin M, score i (blocks i) ≤
          (1 - (1 / 4 : ℝ)) * ((2 / 3 : ℝ) * (M : ℝ))} ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    rw [PMF.toOuterMeasure_apply, ← (PMF.pi (fun _ : Fin M => qbit)).tsum_coe]
    exact tsum_le_tsum fun b => Set.indicator_le_self _ _ b
  have hmono : ((PMF.pi (fun _ : Fin M => qbit)).toOuterMeasure
        {blocks | decBlocks blocks = false}).toReal ≤
      ((PMF.pi (fun _ : Fin M => qbit)).toOuterMeasure
        {blocks | ∑ i : Fin M, score i (blocks i) ≤
          (1 - (1 / 4 : ℝ)) * ((2 / 3 : ℝ) * (M : ℝ))}).toReal :=
    ENNReal.toReal_mono htop ((PMF.pi (fun _ : Fin M => qbit)).toOuterMeasure.mono hbad_sub)
  exact hmono.trans hchernoff

/-- **Conditional success amplification for `rK^t`** (`l:success_amp`, `sec_preliminaries.tex:43`):
for any `x, y`, time bound `t`, and `q ≥ 1`, if `condRK t x y ≤ k` then boosting by majority vote
over `M = 48 * (⌈log₂ q⌉ + 1) + 1` independent trials achieves success probability at least
`1 - 1 / q` in time `poly(t + ⌈log₂ q⌉ + k + |y|)` with overhead `O(log t + log log q)` bits. -/
theorem condRK_success_amplification :
    ∃ (pAmp : Polynomial ℕ) (c : ℕ),
      ∀ (x y : List Bool) (t q k : ℕ), 1 ≤ q →
        condRK t x y ≤ k →
        condRKAt (1 - 1 / (q : ℝ)) (pAmp.eval (t + Nat.clog 2 q + k + y.length)) x y ≤
          k + c * (Nat.clog 2 (t + 2) + Nat.clog 2 (Nat.clog 2 q + 2) + 1) := by
  let encUn := encPair (encPair encUnary encBits) encBits
  let getM : (ℕ × List Bool) × List Bool → ℕ :=
    fun a => Cslib.BitString.boundedBinaryValue a.1.1 (unframe a.1.2).reverse
  let getT : (ℕ × List Bool) × List Bool → ℕ := fun a => a.1.1 - getM a
  let getP : (ℕ × List Bool) × List Bool → List Bool := fun a => dropFrame a.1.2
  have hgetM : ComputableInPolyTime getM encUn encUnary := by
    have hbound : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.1)
        encUn encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hw : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2)
        encUn encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hrev : ComputableInPolyTime
        (fun a : (ℕ × List Bool) × List Bool => (unframe a.1.2).reverse)
        encUn encBits :=
      ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.unframe.comp hw)
    exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hbound hrev
  have hgetT : ComputableInPolyTime getT encUn encUnary := by
    have h1 : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.1)
        encUn encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    exact ComputableInPolyTime.unary_sub' h1 hgetM
  have hgetP : ComputableInPolyTime getP encUn encBits := by
    have hw : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2)
        encUn encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    exact ComputableInPolyTime.dropFrame.comp hw
  let cap : (ℕ × List Bool) × List Bool → ℕ := fun a => getM a * getT a
  have hcap : ComputableInPolyTime cap encUn encUnary :=
    ComputableInPolyTime.unary_mul' hgetM hgetT
  let F : ((ℕ × List Bool) × List Bool) × List Bool → List Bool := fun ar =>
    let a := ar.1
    let r := ar.2
    let M := getM a
    let t := getT a
    let p := getP a
    let y := a.2
    let outs := (List.range M).map fun i =>
      condRandRunFor p y ((r.drop (i * t)).take t) t
    majorityOption outs
  have hF : ComputableInPolyTime F (encPair encUn encBits) encBits := by
    have ha : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.1)
        (encPair encUn encBits) encUn := ComputableInPolyTime.fst encUn encBits
    have hr : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.2)
        (encPair encUn encBits) encBits := ComputableInPolyTime.snd encUn encBits
    have hrange : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => List.range (getM ar.1))
        (encPair encUn encBits) (encList encUnary) :=
      ComputableInPolyTime.range.comp (hgetM.comp ha)
    have hbody : ComputableInPolyTime
        (fun ari : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ =>
          condRandRunFor (getP ari.1.1) ari.1.1.2
            ((ari.1.2.drop (ari.2 * getT ari.1.1)).take (getT ari.1.1)) (getT ari.1.1))
        (encPair (encPair encUn encBits) encUnary) (encOption encBits) := by
      let encArg := encPair (encPair encUn encBits) encUnary
      have har : ComputableInPolyTime
          (fun ari : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ => ari.1)
          encArg (encPair encUn encBits) :=
        ComputableInPolyTime.fst (encPair encUn encBits) encUnary
      have ha' := ha.comp har
      have hr' := hr.comp har
      have hi : ComputableInPolyTime
          (fun ari : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ => ari.2)
          encArg encUnary :=
        ComputableInPolyTime.snd (encPair encUn encBits) encUnary
      have hP' := hgetP.comp ha'
      have hY' : ComputableInPolyTime
          (fun ari : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ => ari.1.1.2)
          encArg encBits :=
        (ComputableInPolyTime.snd (encPair encUnary encBits) encBits).comp ha'
      have hT' := hgetT.comp ha'
      have hoff : ComputableInPolyTime
          (fun ari : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ => ari.2 * getT ari.1.1)
          encArg encUnary := ComputableInPolyTime.unary_mul' hi hT'
      have hdrop : ComputableInPolyTime
          (fun ari : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ =>
            ari.1.2.drop (ari.2 * getT ari.1.1))
          encArg encBits :=
        ComputableInPolyTime.bitsDropWithInput hr' hoff
      have hslice : ComputableInPolyTime
          (fun ari : (((ℕ × List Bool) × List Bool) × List Bool) × ℕ =>
            (ari.1.2.drop (ari.2 * getT ari.1.1)).take (getT ari.1.1))
          encArg encBits :=
        ComputableInPolyTime.bitsTakeWithInput hdrop hT'
      convert computableInPolyTime_condRandRunFor.comp
        (ComputableInPolyTime.prod
          (ComputableInPolyTime.prod (ComputableInPolyTime.prod hP' hY') hslice) hT') using 1
      funext ari; rfl
    have houts : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool =>
          (List.range (getM ar.1)).map fun i =>
            condRandRunFor (getP ar.1) ar.1.2
              ((ar.2.drop (i * getT ar.1)).take (getT ar.1)) (getT ar.1))
        (encPair encUn encBits) (encList (encOption encBits)) :=
      ComputableInPolyTime.mapWithInput hrange hbody
    convert computableInPolyTime_majorityOption.comp houts using 1
    funext ar; rfl
  have hagree : ∀ a (r : List Bool), F (a, r) = F (a, r.take (cap a + 1)) := by
    intro a r
    dsimp only [F, cap]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    have hle : i * getT a + getT a ≤ getM a * getT a + 1 := by
      have h1 : (i + 1) * getT a ≤ getM a * getT a :=
        Nat.mul_le_mul_right (getT a) (Nat.succ_le_of_lt hi)
      have h2 : (i + 1) * getT a = i * getT a + getT a := by ring
      omega
    have hslice : ((r.take (getM a * getT a + 1)).drop (i * getT a)).take (getT a) =
        (r.drop (i * getT a)).take (getT a) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hslice]
  obtain ⟨pF, hdr, hpF_ge, hpF_mono, hpF_run⟩ :=
    exists_condRandRunFor_of_binaryParam_boundedPrefix hcap hF hagree
  -- Build a polynomial `pAmp` dominating `pF` and `M * t` in `t + clog 2 q + k + |y|`.
  let pIn : Polynomial ℕ := Polynomial.C 200 * Polynomial.X + Polynomial.C 200
  let pAmp : Polynomial ℕ := pF.comp pIn + pIn * pIn
  let c : ℕ := hdr.length + 100
  refine ⟨pAmp, c, fun x y t q k hq hcond => ?_⟩
  rw [condRK_eq, condRKAt_le_natCast_iff] at hcond
  rcases hcond with ⟨p, hp_len, hp_prob⟩
  set M : ℕ := 48 * (Nat.clog 2 q + 1) + 1 with hM_def
  let w : List Bool := encPair encNat encBits (M, p)
  let prog : List Bool := hdr ++ encPair encNat encBits (t + M, w)
  let t' : ℕ := pAmp.eval (t + Nat.clog 2 q + k + y.length)
  have hgetM_eq : getM ((t + M, w), y) = M := by
    simp only [getM, w, unframe_encPair, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits]
    omega
  have hgetT_eq : getT ((t + M, w), y) = t := by
    simp only [getT, hgetM_eq]; omega
  have hgetP_eq : getP ((t + M, w), y) = p := by
    simp [getP, w]
  have hw_len : w.length ≤ k + 2 * Nat.clog 2 (M + 2) + 1 := by
    have h1 := length_encPair_encNat_bits M p
    dsimp only [w]
    omega
  have hM_le_pIn : M ≤ 48 * Nat.clog 2 q + 49 := by omega
  have hclogM_le : Nat.clog 2 (M + 2) ≤ Nat.clog 2 (Nat.clog 2 q + 2) + 6 := by
    have h1 : M + 2 ≤ 64 * (Nat.clog 2 q + 2) := by omega
    calc Nat.clog 2 (M + 2)
        ≤ Nat.clog 2 (64 * (Nat.clog 2 q + 2)) := Nat.clog_mono_right 2 h1
      _ = Nat.clog 2 (2 ^ 6 * (Nat.clog 2 q + 2)) := by norm_num
      _ ≤ 6 + Nat.clog 2 (Nat.clog 2 q + 2) := by
          refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
          rw [pow_add]
          exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by omega) _)
      _ = Nat.clog 2 (Nat.clog 2 q + 2) + 6 := by omega
  have hclogTM_le : Nat.clog 2 (t + M + 2) ≤
      Nat.clog 2 (t + 2) + Nat.clog 2 (Nat.clog 2 q + 2) + 8 := by
    have h1 : t + M + 2 ≤ 128 * ((t + 2) * (Nat.clog 2 q + 2)) := by
      have h2 : t + M + 2 ≤ 50 * (t + 2) + 50 * (Nat.clog 2 q + 2) := by omega
      have h3 : t + 2 ≤ (t + 2) * (Nat.clog 2 q + 2) := Nat.le_mul_of_pos_right _ (by omega)
      have h4 : Nat.clog 2 q + 2 ≤ (t + 2) * (Nat.clog 2 q + 2) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc Nat.clog 2 (t + M + 2)
        ≤ Nat.clog 2 (2 ^ 7 * ((t + 2) * (Nat.clog 2 q + 2))) :=
          Nat.clog_mono_right 2 (by simpa using h1)
      _ ≤ 7 + (Nat.clog 2 (t + 2) + Nat.clog 2 (Nat.clog 2 q + 2)) := by
          refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
          have hpow1 := Nat.le_pow_clog (by omega : 1 < 2) (t + 2)
          have hpow2 := Nat.le_pow_clog (by omega : 1 < 2) (Nat.clog 2 q + 2)
          rw [pow_add, pow_add]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hpow1 hpow2)
      _ ≤ Nat.clog 2 (t + 2) + Nat.clog 2 (Nat.clog 2 q + 2) + 8 := by omega
  have harg_le : (t + M) + w.length + y.length ≤ pIn.eval (t + Nat.clog 2 q + k + y.length) := by
    have hclog_le_val : Nat.clog 2 (M + 2) ≤ M + 2 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (Nat.lt_two_pow_self.le)
    simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have ht'_ge_pF : pF.eval ((t + M) + w.length + y.length) ≤ t' := by
    have h1 : pF.eval ((t + M) + w.length + y.length) ≤
        pF.eval (pIn.eval (t + Nat.clog 2 q + k + y.length)) := hpF_mono harg_le
    have h2 : pF.eval (pIn.eval (t + Nat.clog 2 q + k + y.length)) ≤ t' := by
      simp only [t', pAmp, Polynomial.eval_add, Polynomial.eval_comp]
      omega
    exact h1.trans h2
  have hMt_le : M * t ≤ t' := by
    have h1 : M ≤ pIn.eval (t + Nat.clog 2 q + k + y.length) := by
      simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
    have h2 : t ≤ pIn.eval (t + Nat.clog 2 q + k + y.length) := by
      simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
    have h3 : M * t ≤ (pIn.eval (t + Nat.clog 2 q + k + y.length)) *
        (pIn.eval (t + Nat.clog 2 q + k + y.length)) := Nat.mul_le_mul h1 h2
    simp only [t', pAmp, Polynomial.eval_add, Polynomial.eval_mul]
    omega
  have hprog_len : prog.length ≤
      k + c * (Nat.clog 2 (t + 2) + Nat.clog 2 (Nat.clog 2 q + 2) + 1) := by
    have h1 := length_encPair_encNat_bits (t + M) w
    have h2 : prog.length = hdr.length + (encPair encNat encBits (t + M, w)).length :=
      List.length_append
    have h3 : prog.length ≤ hdr.length + k + 2 * Nat.clog 2 (M + 2) +
        2 * Nat.clog 2 (t + M + 2) + 2 := by omega
    have h4 : 2 * Nat.clog 2 (M + 2) + 2 * Nat.clog 2 (t + M + 2) + 2 ≤
        4 * Nat.clog 2 (t + 2) + 4 * Nat.clog 2 (Nat.clog 2 q + 2) + 30 := by omega
    have hc_mul : c * (Nat.clog 2 (t + 2) + Nat.clog 2 (Nat.clog 2 q + 2) + 1) =
        c * Nat.clog 2 (t + 2) + c * Nat.clog 2 (Nat.clog 2 q + 2) + c := by ring
    have hc1 : 4 * Nat.clog 2 (t + 2) ≤ c * Nat.clog 2 (t + 2) :=
      Nat.mul_le_mul_right _ (by dsimp only [c]; omega)
    have hc2 : 4 * Nat.clog 2 (Nat.clog 2 q + 2) ≤ c * Nat.clog 2 (Nat.clog 2 q + 2) :=
      Nat.mul_le_mul_right _ (by dsimp only [c]; omega)
    dsimp only [c] at hc_mul hc1 hc2 ⊢
    omega
  -- Now lower-bound `randProb prog y t' x ≥ 1 - 1 / q` via Chernoff on the `M` blocks.
  have hprob_ge : 1 - 1 / (q : ℝ) ≤ randProb prog y t' x := by
    rw [randProb_eq]
    -- On any `r` of length `t'`, `condRandRunFor prog y r t' = some (F (((t + M, w), y), r))`.
    have hrun_eq : ∀ r : List Bool,
        condRandRunFor prog y r t' = some (F (((t + M, w), y), r)) :=
      fun r => hpF_run (t + M) w y r t' ht'_ge_pF
    -- Moreover `F` depends only on `r.take (M * t)`.
    have htake_eq : ∀ r : List Bool,
        F (((t + M, w), y), r) =
          majorityOption ((List.range M).map fun i =>
            condRandRunFor p y (((r.take (M * t)).drop (i * t)).take t) t) := by
      intro r
      dsimp only [F]
      rw [hgetM_eq, hgetT_eq, hgetP_eq]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      have hle : i * t + t ≤ M * t := by
        have h1 : (i + 1) * t ≤ M * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hi)
        have h2 : (i + 1) * t = i * t + t := by ring
        omega
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    -- Use `List.ofFn` directly on `Fin M`!
    have hrange_eq_ofFn : ∀ u : List Bool, u.length = M * t →
        ((List.range M).map fun i => condRandRunFor p y ((u.drop (i * t)).take t) t) =
        List.ofFn (fun i : Fin M => condRandRunFor p y (List.ofFn (block (ofList (M * t) u) i)) t)
          := by
      intro u hu
      refine List.ext_getElem
        (by simp only [List.length_map, List.length_range, List.length_ofFn]) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hi : i < M := by simpa only [List.length_map, List.length_range] using h1
      have hrow : List.ofFn (block (ofList (M * t) u) ⟨i, hi⟩) = listRow t i u :=
        (listRow_eq_ofFn t ⟨i, hi⟩ u).symm
      rw [hrow]
      congr 1
      have hmul_le : i * t + t ≤ M * t := by
        have h1' : (i + 1) * t ≤ M * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hi)
        have h2' : (i + 1) * t = i * t + t := by ring
        omega
      have hlen_drop : t ≤ (u.drop (i * t)).length := by rw [List.length_drop, hu]; omega
      simp only [listRow, List.take_append_of_le_length hlen_drop]
    -- Push `uniformList t'` to `uniformList (M * t)` and then to `uniformOfFintype (Fin M →
    -- BitString t)`.
    let decBlocks : (Fin M → BitString t) → Bool := fun blocks =>
      decide (majorityOption (List.ofFn fun i : Fin M =>
        condRandRunFor p y (List.ofFn (blocks i)) t) = x)
    have hmap_eq :
        ((BitString.uniformList t').map fun r => decide (condRandRunFor prog y r t' = some x)) =
        (PMF.uniformOfFintype (Fin M → BitString t)).map decBlocks := by
      have h1 : ((BitString.uniformList t').map fun r =>
          decide (condRandRunFor prog y r t' = some x)) =
          ((BitString.uniformList t').map (List.take (M * t))).map (fun u =>
            decide (majorityOption ((List.range M).map fun i =>
              condRandRunFor p y ((u.drop (i * t)).take t) t) = x)) := by
        rw [PMF.map_comp]
        congr 1; funext r
        simp only [Function.comp_apply, hrun_eq, Option.some.injEq, htake_eq]
      rw [h1, BitString.uniformList_take hMt_le, ← BitString.uniformList_blocks M t, PMF.map_comp]
      ext b
      simp only [PMF.map_apply]
      refine tsum_congr fun u => ?_
      by_cases hu : u ∈ (BitString.uniformList (M * t)).support
      · have hlen_u : u.length = M * t := mem_support_uniformList_len hu
        rw [Function.comp_apply]
        dsimp only [decBlocks]
        rw [hrange_eq_ofFn u hlen_u]
      · have h0 : BitString.uniformList (M * t) u = 0 := Function.notMem_support.mp hu
        simp [h0]
    rw [hmap_eq]
    have hfalse_le : (((PMF.uniformOfFintype (Fin M → BitString t)).map decBlocks) false).toReal ≤
        1 / (q : ℝ) := by
      refine (chernoff_majority_bound M t p y x hp_prob).trans ?_
      have hexp_le : Real.exp (-((1 / 4 : ℝ) ^ 2 * ((2 / 3 : ℝ) * (M : ℝ)) / 2)) ≤
          Real.exp (-((Nat.clog 2 q + 1 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hM_cast : (M : ℝ) = 48 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) + 1 := by
          rw [hM_def]; push_cast; ring
        rw [hM_cast]; linarith
      exact hexp_le.trans (exp_neg_clog_le hq)
    have hsum_bool := pmf_bool_true_add_false
      ((PMF.uniformOfFintype (Fin M → BitString t)).map decBlocks)
    linarith
  exact (condRKAt_le_length hprob_ge).trans (Nat.cast_le.mpr hprog_len)

/-- **Lemma (`l:success_amp`, `sec_preliminaries.tex:43`)**:
unconditional success amplification for `rK^t`. -/
theorem rk_success_amplification :
    ∃ (pAmp : Polynomial ℕ) (c : ℕ),
      ∀ (x : List Bool) (t q k : ℕ), 1 ≤ q →
        rk t x ≤ k →
        rkAt (1 - 1 / (q : ℝ)) (pAmp.eval (t + Nat.clog 2 q + k)) x ≤
          k + c * (Nat.clog 2 (t + 2) + Nat.clog 2 (Nat.clog 2 q + 2) + 1) := by
  obtain ⟨pAmp, c, h⟩ := condRK_success_amplification
  refine ⟨pAmp, c, fun x t q k hq hrk => ?_⟩
  simpa [rk_eq, rkAt_eq] using h x [] t q k hq hrk

/-! ### Section 2: `pK` coding theorem and computational shallowness -/

/-- **Probabilistic time-bounded Kolmogorov coding theorem (`pK^t` coding)**:
for every polynomial-time samplable distribution family `D`, there exist a polynomial `ρ` and a
constant `c` such that for all `n`, all `t ≥ ρ(n)`, and all `x ∈ supp(D_n)`,
$$\mathsf{pK}^t(x) \le \lceil -\log_2 D_n(x) \rceil + c \cdot (\lceil \log_2(n + 2) \rceil +
  1).$$ -/
theorem pk_coding_theorem {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ}
    (hD : PolySamplable D ℓ) :
    ∃ (ρ : Polynomial ℕ) (c : ℕ),
      ∀ (n t : ℕ), ρ.eval n ≤ t → ∀ x ∈ (D n).support,
        pkAt t x ≤ ⌈-Real.logb 2 (D n x).toReal⌉₊ + c * (Nat.clog 2 (n + 2) + 1) := by
  obtain ⟨sample, hsamplePPT, hsample_eq⟩ := hD.exists_sampler
  obtain ⟨cS, dS, evalS, hevalS, _, hlaw⟩ := hsamplePPT.exists_total_seeded_evaluator
  let mLen : ℕ → ℕ := fun n => cS * (n + 1) ^ dS
  have hmLen_eq : ∀ n, mLen n = cS * ((encUnary n).length + 1) ^ dS := fun n => by
    simp [mLen]
  have hmLen_poly : ComputableInPolyTime mLen encUnary encUnary := by
    dsimp only [mLen]; fun_prop
  let encUn := encPair (encPair encUnary encBits) encBits
  let cap : (ℕ × List Bool) × List Bool → ℕ := fun a => mLen a.1.1 * a.1.2.length + mLen a.1.1
  have hcap : ComputableInPolyTime cap encUn encUnary := by
    have hn : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.1) encUn encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hz : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2) encUn encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
    have hm := hmLen_poly.comp hn
    have hzl : ComputableInPolyTime (fun a : (ℕ × List Bool) × List Bool => a.1.2.length)
        encUn encUnary := (ComputableInPolyTime.length encBool).comp hz
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hm hzl) hm
  let F : ((ℕ × List Bool) × List Bool) × List Bool → List Bool := fun ar =>
    let n := ar.1.1.1
    let z := ar.1.1.2
    let seed := ar.2.take (mLen n * z.length + mLen n)
    evalS n (wordAffineHash (mLen n) seed z)
  have hF : ComputableInPolyTime F (encPair encUn encBits) encBits := by
    have ha : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.1)
        (encPair encUn encBits) encUn := ComputableInPolyTime.fst encUn encBits
    have hr : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.2)
        (encPair encUn encBits) encBits := ComputableInPolyTime.snd encUn encBits
    have hn : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.1.1.1)
        (encPair encUn encBits) encUnary :=
      ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)).comp ha
    have hz : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.1.1.2)
        (encPair encUn encBits) encBits :=
      ((ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)).comp ha
    have hm := hmLen_poly.comp hn
    have hseed : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool =>
          ar.2.take (mLen ar.1.1.1 * ar.1.1.2.length + mLen ar.1.1.1))
        (encPair encUn encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hr (hcap.comp ha)
    have hhash := computableInPolyTime_wordAffineHash hm hseed hz
    exact hevalS.comp (ComputableInPolyTime.pair hn hhash)
  have hagree : ∀ a (r : List Bool), F (a, r) = F (a, r.take (cap a + 1)) := by
    intro a r
    dsimp only [F, cap]
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
  obtain ⟨pF, hdr, hpF_ge, hpF_mono, hpF_run⟩ :=
    exists_condRandRunFor_of_binaryParam_boundedPrefix hcap hF hagree
  -- Define polynomial `ρ(n)` covering both `pF(n + (mLen n + 4) + 0)` and `mLen n * (mLen n + 4) +
  -- mLen n`.
  let pM : Polynomial ℕ := Polynomial.C cS * (Polynomial.X + Polynomial.C 1) ^ dS
  let ρ : Polynomial ℕ :=
    pF.comp (Polynomial.X + pM + Polynomial.C 4) + pM * (pM + Polynomial.C 5)
  let c : ℕ := hdr.length + 10
  refine ⟨ρ, c, fun n t ht x hx => ?_⟩
  have hD_eq : D n = (BitString.uniformList (mLen n)).map (evalS n) := by
    rw [← hsample_eq n, hmLen_eq n, ← hlaw n _ le_rfl]
  have hD_pos : 0 < (D n x).toReal :=
    ENNReal.toReal_pos (Function.mem_support.mp hx) (PMF.apply_ne_top _ _)
  -- Count preimages `B ⊆ BitString (mLen n)` of `x` under `evalS n`.
  let B : Finset (BitString (mLen n)) :=
    Finset.univ.filter fun u : BitString (mLen n) => evalS n (List.ofFn u) = x
  have hB_prob : ((B.card : ℝ) / (2 : ℝ) ^ (mLen n)) = (D n x).toReal := by
    rw [hD_eq, BitString.uniformList_map_apply]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow]
    simp [B]
  have hB_pos : 0 < B.card := by
    by_contra h0
    have hcard0 : B.card = 0 := by omega
    rw [hcard0, Nat.cast_zero, zero_div] at hB_prob
    linarith
  -- Since `B.card ≥ 1`, `(D n x).toReal ≥ 2^(-mLen n)`, so `⌈-log₂ D_n(x)⌉ ≤ mLen n`.
  let k : ℕ := ⌈-Real.logb 2 (D n x).toReal⌉₊
  have hk_le_mLen : k ≤ mLen n := by
    have h1 : (2 : ℝ) ^ (-(mLen n : ℝ)) ≤ (D n x).toReal := by
      rw [← hB_prob, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hB_pos) (by positivity)
    have h2 : -(mLen n : ℝ) ≤ Real.logb 2 (D n x).toReal := by
      calc -(mLen n : ℝ) = Real.logb 2 ((2 : ℝ) ^ (-(mLen n : ℝ))) := by
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
        _ ≤ Real.logb 2 (D n x).toReal :=
            Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) h1
    exact Nat.ceil_le.mpr (by linarith)
  let L : ℕ := k + 4
  have hL_le : L ≤ mLen n + 4 := by omega
  have hpM_eval : pM.eval n = mLen n := by
    simp [pM, mLen, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
  have hseedLen_le : mLen n * L + mLen n ≤ t := by
    have h1 : mLen n * L + mLen n ≤ mLen n * (mLen n + 5) := by
      have : mLen n * (L + 1) ≤ mLen n * (mLen n + 5) := Nat.mul_le_mul_left _ (by omega)
      linarith
    have h2 : mLen n * (mLen n + 5) ≤ ρ.eval n := by
      simp only [ρ, Polynomial.eval_add, Polynomial.eval_mul, hpM_eval, Polynomial.eval_C]
      omega
    exact (h1.trans h2).trans ht
  have ht_ge_pF : ∀ z : List Bool, z.length = L →
    pF.eval (n + z.length + ([] : List Bool).length) ≤ t := by
    intro z hz
    have h1 : n + z.length + ([] : List Bool).length ≤ n + mLen n + 4 := by simp [hz]; omega
    have h2 : pF.eval (n + z.length + ([] : List Bool).length) ≤ pF.eval (n + mLen n + 4) :=
      hpF_mono h1
    have h3 : pF.eval (n + mLen n + 4) ≤ ρ.eval n := by
      simp only [ρ, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C,
        hpM_eval]
      omega
    exact (h2.trans h3).trans ht
  -- Apply `Retention.dens_two_mul_card_filter_apply_mem_lt_le` to `LinearHash.affineHash`.
  let S : Finset (BitString L) := Finset.univ
  have hexp_ge : (16 : ℝ) ≤
    (S.card : ℝ) * ((B.card : ℝ) / (Fintype.card (BitString (mLen n)) : ℝ)) := by
    have hScard : (S.card : ℝ) = (2 : ℝ) ^ L := by
      simp [S]
    have hYcard : (Fintype.card (BitString (mLen n)) : ℝ) = (2 : ℝ) ^ (mLen n) := by
      simp
    rw [hScard, hYcard, hB_prob]
    have h2k : (2 : ℝ) ^ (-(k : ℝ)) ≤ (D n x).toReal := by
      have hle_ceil : -Real.logb 2 (D n x).toReal ≤ (k : ℝ) := Nat.le_ceil _
      calc (2 : ℝ) ^ (-(k : ℝ))
          ≤ (2 : ℝ) ^ (Real.logb 2 (D n x).toReal) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (D n x).toReal := Real.rpow_logb (by norm_num) (by norm_num) hD_pos
    have h2L : (2 : ℝ) ^ L * (2 : ℝ) ^ (-(k : ℝ)) = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : (L : ℝ) + -(k : ℝ) = 4 := by dsimp only [L]; push_cast; ring
      rw [hexp]; norm_num
    calc (16 : ℝ) = (2 : ℝ) ^ L * (2 : ℝ) ^ (-(k : ℝ)) := h2L.symm
      _ ≤ (2 : ℝ) ^ L * (D n x).toReal := mul_le_mul_of_nonneg_left h2k (by positivity)
  have hret :=
    (isPairwiseIndependentHash_affineHash (mLen n) L).dens_two_mul_card_filter_apply_mem_lt_le
    (𝕜 := ℝ) S B (by linarith)
  -- Translate the density bound into `condPKAt_le_iff`.
  let bound : ℕ := k + c * (Nat.clog 2 (n + 2) + 1)
  have hcast : (⌈-Real.logb 2 (D n x).toReal⌉₊ : ℕ∞) +
      (c : ℕ∞) * ((Nat.clog 2 (n + 2) : ℕ∞) + 1) = (bound : ℕ∞) := by
    simp [bound, k]
  rw [pkAt_eq, hcast, condPKAt_le_iff]
  have hprog_le : ∀ z : List Bool, z.length = L →
      (hdr ++ encPair encNat encBits (n, z)).length ≤ bound := by
    intro z hz
    have h1 := length_encPair_encNat_bits n z
    have h2 : (hdr ++ encPair encNat encBits (n, z)).length =
        hdr.length + (encPair encNat encBits (n, z)).length := List.length_append
    have hc_mul : c * (Nat.clog 2 (n + 2) + 1) = c * Nat.clog 2 (n + 2) + c := by ring
    have hc1 : 2 * Nat.clog 2 (n + 2) ≤ c * Nat.clog 2 (n + 2) :=
      Nat.mul_le_mul_right _ (by dsimp only [c]; omega)
    dsimp only [bound, c, L] at hc_mul hc1 ⊢
    omega
  -- Whenever `seed` hits `B`, `(condRandTM [] r).etimeBoundedComplexity t x ≤ bound`.
  let seedLen : ℕ := mLen n * L + mLen n
  let hitSeed : BitString seedLen → Bool := fun sr =>
    decide (∃ z : BitString L, LinearHash.affineHash (affineSeedEquiv (mLen n) L sr) z ∈ B)
  have hhit_implies' : ∀ r : List Bool, r.length = t →
      hitSeed (ofList seedLen (r.take seedLen)) = true →
      (condRandTM [] r).etimeBoundedComplexity t x ≤ bound := by
    intro r hrlen hhit
    simp only [hitSeed, decide_eq_true_eq] at hhit
    rcases hhit with ⟨z, hzB⟩
    let prog : List Bool := hdr ++ encPair encNat encBits (n, List.ofFn z)
    have hlen_take : (r.take seedLen).length = seedLen := by
      rw [List.length_take, hrlen, Nat.min_eq_left hseedLen_le]
    have hrun : condRandRunFor prog [] r t = some x := by
      rw [hpF_run n (List.ofFn z) [] r t (ht_ge_pF (List.ofFn z) List.length_ofFn)]
      dsimp only [F]
      rw [List.length_ofFn]
      have htake_eq : r.take seedLen = List.ofFn (ofList seedLen (r.take seedLen)) :=
        (ofFn_ofList hlen_take).symm
      rw [htake_eq, wordAffineHash_eq_ofFn, ← affineSeedEquiv_apply]
      have heval : evalS n (List.ofFn (LinearHash.affineHash (affineSeedEquiv (mLen n) L
          (ofList seedLen (r.take seedLen))) z)) = x := (Finset.mem_filter.mp hzB).2
      rw [heval]
    have hmem : x ∈ ((condRandTM [] r).run prog).runFor t := by
      rw [condRandTM_runFor, hrun]; exact Option.mem_some_self x
    exact (etimeBoundedComplexity_le_length hmem).trans
      (Nat.cast_le.mpr (hprog_le (List.ofFn z) List.length_ofFn))
  -- Lower bound probability of `hitSeed` over `BitString.uniformList t`.
  have hprob_mono : (((BitString.uniformList t).map (fun r =>
        hitSeed (ofList seedLen (r.take seedLen)))) true).toReal ≤
      (((BitString.uniformList t).map fun r =>
        decide ((condRandTM [] r).etimeBoundedComplexity t x ≤ bound)) true).toReal := by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.map_true_mono _ fun r hr hhit => ?_)
    have hrlen : r.length = t := mem_support_uniformList_len hr
    simp only [decide_eq_true_eq]
    exact hhit_implies' r hrlen hhit
  refine le_trans ?_ hprob_mono
  have hlaw_hit : (BitString.uniformList t).map (fun r =>
        hitSeed (ofList seedLen (r.take seedLen))) =
      (PMF.uniformOfFintype ((Fin (mLen n) → BitString L) × BitString (mLen n))).map
        (fun s => decide (∃ z : BitString L, LinearHash.affineHash s z ∈ B)) := by
    have h1 : (BitString.uniformList t).map (fun r =>
          hitSeed (ofList seedLen (r.take seedLen))) =
        ((BitString.uniformList t).map (List.take seedLen)).map (fun u =>
          hitSeed (ofList seedLen u)) := by
      rw [PMF.map_comp]; rfl
    rw [h1, BitString.uniformList_take hseedLen_le]
    have h2 : (BitString.uniformList seedLen).map (fun u => hitSeed (ofList seedLen u)) =
        ((BitString.uniformList seedLen).map (ofList seedLen)).map hitSeed := by
      rw [PMF.map_comp]; rfl
    rw [h2, BitString.uniformList_ofList,
      ← PMF.uniformOfFintype_map_equiv (affineSeedEquiv (mLen n) L),
      PMF.map_comp]
    congr 1
  rw [hlaw_hit]
  -- Compare with `Finset.dens` of the failing seeds.
  have hfail_le :
      (((PMF.uniformOfFintype ((Fin (mLen n) → BitString L) × BitString (mLen n))).map
        (fun s => decide (∃ z : BitString L, LinearHash.affineHash s z ∈ B))) false).toReal ≤
          1 / 4 := by
    classical
    let failSet : Finset ((Fin (mLen n) → BitString L) × BitString (mLen n)) :=
      Finset.univ.filter fun s => ¬ ∃ z : BitString L, LinearHash.affineHash s z ∈ B
    let badSet : Finset ((Fin (mLen n) → BitString L) × BitString (mLen n)) :=
      Finset.univ.filter fun s =>
        2 * ((Finset.filter (fun z => LinearHash.affineHash s z ∈ B) S).card : ℝ) <
          (S.card : ℝ) * ((B.card : ℝ) / (Fintype.card (BitString (mLen n)) : ℝ))
    have h1 : (((PMF.uniformOfFintype ((Fin (mLen n) → BitString L) × BitString (mLen n))).map
          (fun s => decide (∃ z : BitString L, LinearHash.affineHash s z ∈ B))) false).toReal =
        (failSet.dens : ℝ) := by
      rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun s => by
        by_cases h : false = decide (∃ z : BitString L, LinearHash.affineHash s z ∈ B) <;>
          simp [h])]
      rw [tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Finset.dens, failSet]
      push_cast
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : ∃ z : BitString L, LinearHash.affineHash s z ∈ B <;>
        simp [h, ENNReal.toReal_inv, div_eq_mul_inv]
    rw [h1]
    have hsub : failSet ⊆ badSet := by
      intro s hs
      simp only [failSet, badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hcard0 : (Finset.filter (fun z => LinearHash.affineHash s z ∈ B) S).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z _ hz
        exact hs ⟨z, hz⟩
      rw [hcard0]; linarith
    have hdens_mono : (failSet.dens : ℝ) ≤ (badSet.dens : ℝ) := by
      simp only [Finset.dens]
      push_cast
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_card hsub
    refine hdens_mono.trans ?_
    have hret' : (badSet.dens : ℝ) ≤
        4 / ((S.card : ℝ) * ((B.card : ℝ) / (Fintype.card (BitString (mLen n)) : ℝ))) := by
      convert hret using 2
    refine hret'.trans ?_
    have h4 : 4 / ((S.card : ℝ) * ((B.card : ℝ) / (Fintype.card (BitString (mLen n)) : ℝ))) ≤
        4 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp_ge
    linarith
  have hsum_bool := pmf_bool_true_add_false
    ((PMF.uniformOfFintype ((Fin (mLen n) → BitString L) × BitString (mLen n))).map
      (fun s => decide (∃ z : BitString L, LinearHash.affineHash s z ∈ B)))
  linarith

/-- Unconditional incompressibility for plain Kolmogorov complexity `K(x)`. -/
theorem incompressible_kPlain :
    ∃ b : ℕ, ∀ (m : ℕ) (D : PMF (List Bool))
      (_hlen : ∀ x ∈ D.support, x.length = m) (α : ℝ),
      (((D.map fun x => decide (((kPlain x).toNat : ℝ) < -Real.logb 2 (D x).toReal - α))
        true).toReal) ≤ ((m + 2 : ℕ) : ℝ) ^ b / (2 : ℝ) ^ α := by
  -- First note `kPlain x ≤ x.length + c₀`.
  obtain ⟨c₀, hc₀⟩ := exists_condKPlain_le_length_add
  have hk_le : ∃ c₁ : ℕ, ∀ x : List Bool, kPlain x ≤ (x.length + c₁ : ℕ) := by
    have hpart : Partrec (fun p : List Bool => Part.some (Encodable.encode p)) :=
      (Computable.encode.comp Computable.id).partrec
    obtain ⟨c₁, hc₁⟩ := DescriptionMethod.exists_ecomplexity_universal_le_of_partrec hpart
    refine ⟨c₁, fun x => ?_⟩
    simpa [kPlain_eq] using hc₁ x (Encodable.encode x) (Part.mem_some _)
  obtain ⟨c₁, hc₁⟩ := hk_le
  refine ⟨c₁ + 3, fun m D hlen α => ?_⟩
  let S : Finset (List Bool) :=
    (Finset.univ : Finset (BitString m)).image List.ofFn
  have hmemS : ∀ x ∈ D.support, x ∈ S := fun x hx => by
    have hxlen := hlen x hx
    refine Finset.mem_image.mpr ⟨ofList m x, Finset.mem_univ _, ofFn_ofList hxlen⟩
  have hprob_eq : (((D.map fun x =>
        decide (((kPlain x).toNat : ℝ) < -Real.logb 2 (D x).toReal - α)) true).toReal) =
      ∑ x ∈ S, if ((kPlain x).toNat : ℝ) < -Real.logb 2 (D x).toReal - α ∧ 0 < (D x).toReal then
        (D x).toReal else 0 := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun x => by
      by_cases h : true = decide (((kPlain x).toNat : ℝ) < -Real.logb 2 (D x).toReal - α) <;>
        simp [h, PMF.apply_ne_top])]
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hpos : 0 < (D x).toReal
      · by_cases hlt : ((kPlain x).toNat : ℝ) < -Real.logb 2 (D x).toReal - α <;>
          simp [hpos, hlt]
      · have h0 : (D x).toReal = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
        have hD0 : D x = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (PMF.apply_ne_top _ _)
        simp [hD0]
    · intro x hx
      have hnot : x ∉ D.support := fun h => hx (hmemS x h)
      have h0 : D x = 0 := (PMF.apply_eq_zero_iff D x).mpr hnot
      simp [h0]
  rw [hprob_eq]
  have hK_leS : ∀ x ∈ S, kPlain x ≤ (m + c₁ : ℕ) := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    simpa [List.length_ofFn] using hc₁ (List.ofFn u)
  have hpart : (∑ x ∈ S,
      if ((kPlain x).toNat : ℝ) < -Real.logb 2 (D x).toReal - α ∧ 0 < (D x).toReal then
        (D x).toReal else 0) ≤
      ∑ k ∈ Finset.range (m + c₁ + 1),
        ∑ x ∈ S.filter (fun x => (kPlain x).toNat = k),
          if ((kPlain x).toNat : ℝ) < -Real.logb 2 (D x).toReal - α ∧ 0 < (D x).toReal then
            (D x).toReal else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => (kPlain x).toNat)
      (t := Finset.range (m + c₁ + 1))]
    intro x hx
    rw [Finset.mem_range]
    have hle := hK_leS x hx
    have hne : kPlain x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    have htoNat : (kPlain x).toNat ≤ m + c₁ := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hle
    omega
  refine hpart.trans ?_
  have hper_k : ∀ k ∈ Finset.range (m + c₁ + 1),
      (∑ x ∈ S.filter (fun x => (kPlain x).toNat = k),
        if ((kPlain x).toNat : ℝ) < -Real.logb 2 (D x).toReal - α ∧ 0 < (D x).toReal then
          (D x).toReal else 0) ≤ 2 / (2 : ℝ) ^ α := by
    intro k _
    have hcard : (S.filter (fun x => (kPlain x).toNat = k)).card ≤ 2 ^ (k + 1) := by
      have hsub : (S.filter (fun x => (kPlain x).toNat = k) : Set (List Bool)) ⊆
          {x : List Bool | DescriptionMethod.universal.ecomplexity (Encodable.encode x) ≤ k} := by
        intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter] at hx
        have hne : kPlain x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hK_leS x hx.1)
        change kPlain x ≤ k
        rw [← ENat.natCast_toNat hne, hx.2]
      have henc := DescriptionMethod.universal.encard_setOf_ecomplexity_le_lt
        (Encodable.encode_injective (α := List Bool)) k
      have hcard_lt : ((S.filter (fun x => (kPlain x).toNat = k)).card : ENat) <
          (2 ^ (k + 1) : ℕ) := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact lt_of_le_of_lt (Set.encard_le_encard hsub) (by simpa using henc)
      exact (Nat.cast_lt.mp hcard_lt).le
    have hterm : ∀ x ∈ S.filter (fun x => (kPlain x).toNat = k),
        (if ((kPlain x).toNat : ℝ) < -Real.logb 2 (D x).toReal - α ∧ 0 < (D x).toReal then
          (D x).toReal else 0) ≤ ((2 : ℝ) ^ k * (2 : ℝ) ^ α)⁻¹ := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      split_ifs with hcond
      · rcases hcond with ⟨hlt, hpos⟩
        rw [hx.2] at hlt
        have hlog : Real.logb 2 (D x).toReal < -((k : ℝ) + α) := by linarith
        have hrpow : (D x).toReal < (2 : ℝ) ^ (-((k : ℝ) + α)) := by
          rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog
        refine hrpow.le.trans (le_of_eq ?_)
        rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast]
      · positivity
    calc ∑ x ∈ S.filter (fun x => (kPlain x).toNat = k), _
        ≤ ∑ _x ∈ S.filter (fun x => (kPlain x).toNat = k),
            ((2 : ℝ) ^ k * (2 : ℝ) ^ α)⁻¹ := Finset.sum_le_sum hterm
      _ = ((S.filter (fun x => (kPlain x).toNat = k)).card : ℝ) *
            ((2 : ℝ) ^ k * (2 : ℝ) ^ α)⁻¹ := by simp
      _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ α)⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 / (2 : ℝ) ^ α := by
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            have h2a : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
            push_cast; rw [pow_succ']; field_simp [h2k, h2a]
  calc ∑ k ∈ Finset.range (m + c₁ + 1), _
      ≤ ∑ _k ∈ Finset.range (m + c₁ + 1), (2 / (2 : ℝ) ^ α) := Finset.sum_le_sum hper_k
    _ = ((2 * (m + c₁ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ α := by simp; ring
    _ ≤ ((m + 2 : ℕ) : ℝ) ^ (c₁ + 3) / (2 : ℝ) ^ α := by
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos (by norm_num) α).le
          have hnat : 2 * (m + c₁ + 1) ≤ (m + 2) ^ (c₁ + 3) := by
            have h1 : 2 ^ (c₁ + 2) ≤ (m + 2) ^ (c₁ + 2) := Nat.pow_le_pow_left (by omega) _
            have h2 : c₁ + 2 ≤ 2 ^ (c₁ + 2) := by
              have := Nat.lt_two_pow_self (n := c₁ + 2); omega
            calc 2 * (m + c₁ + 1) ≤ (m + 2) * (c₁ + 2) := by nlinarith
              _ ≤ (m + 2) * (m + 2) ^ (c₁ + 2) := Nat.mul_le_mul_left _ (h2.trans h1)
              _ = (m + 2) ^ (c₁ + 3) := by rw [← pow_succ']
          exact_mod_cast hnat

/-- **Lemma (`lemma:random string is computationally shallow`, `sec_preliminaries.tex:52`)**:
for every polynomial-time samplable distribution family `D`, there exist a polynomial `ρ` and a
constant `c` such that for every `n`, every `t ≥ ρ(n)`, and every `α : ℕ`,
$$\Pr_{x \sim D_n}[\mathsf{cd}^t(x) > \alpha] \le 2^{-\alpha + c \cdot (\lceil \log_2(n +
  2) \rceil + 1)}.$$ -/
theorem random_string_computationally_shallow {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ}
    (hD : PolySamplable D ℓ) :
    ∃ (ρ : Polynomial ℕ) (c : ℕ),
      ∀ (n t : ℕ), ρ.eval n ≤ t → ∀ α : ℕ,
        (((D n).map fun x => decide ((α : ℕ∞) < compDepth t x)) true).toReal ≤
          (2 : ℝ) ^ (-(α : ℝ) + ((c * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ)) := by
  obtain ⟨ρ, cPK, hPK⟩ := pk_coding_theorem hD
  obtain ⟨b, hb⟩ := incompressible_kPlain
  -- Since `ℓ` is polytime in `encUnary`, `ℓ n ≤ cL * (n + 2) ^ dL`.
  obtain ⟨cL, dL, hL_bound⟩ : ∃ cL dL : ℕ, ∀ n, ℓ n + 2 ≤ (cL + 2) * (n + 2) ^ dL := by
    obtain ⟨c0, d0, hbd⟩ := hD.polyTime_len.polyBounded_length.exists_le
    refine ⟨c0 + 2, d0, fun n => ?_⟩
    have hℓ_le : ℓ n ≤ c0 * (n + 1) ^ d0 := by
      simpa using hbd n
    have hpow : (n + 1) ^ d0 ≤ (n + 2) ^ d0 := Nat.pow_le_pow_left (by omega) d0
    have h1 : 1 ≤ (n + 2) ^ d0 := Nat.one_le_pow _ _ (by omega)
    calc ℓ n + 2 ≤ c0 * (n + 2) ^ d0 + 2 * (n + 2) ^ d0 := by nlinarith
      _ ≤ (c0 + 2 + 2) * (n + 2) ^ d0 := by nlinarith
  let c : ℕ := cPK + b * (dL + Nat.clog 2 (cL + 2) + 2) + 4
  refine ⟨ρ, c, fun n t ht α => ?_⟩
  let shift : ℝ := ((cPK * (Nat.clog 2 (n + 2) + 1) + 2 : ℕ) : ℝ)
  have hmono : (((D n).map fun x => decide ((α : ℕ∞) < compDepth t x)) true).toReal ≤
      (((D n).map fun x =>
        decide (((kPlain x).toNat : ℝ) < -Real.logb 2 (D n x).toReal - ((α : ℝ) - shift)))
      true).toReal := by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.map_true_mono _ fun x hx hgt => ?_)
    simp only [decide_eq_true_eq] at hgt ⊢
    have hpk := hPK n t ht x hx
    have hpk_ne : pkAt t x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hpk
    have hk_ne : kPlain x ≠ ⊤ := by
      have hpart : Partrec (fun p : List Bool => Part.some (Encodable.encode p)) :=
        (Computable.encode.comp Computable.id).partrec
      obtain ⟨c1, hc1⟩ := DescriptionMethod.exists_ecomplexity_universal_le_of_partrec hpart
      have hle : kPlain x ≤ ((x.length + c1 : ℕ) : ℕ∞) := by
        simpa [kPlain_eq, Nat.cast_add] using hc1 x (Encodable.encode x) (Part.mem_some _)
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    have hdiff : α < (pkAt t x).toNat - (kPlain x).toNat := by
      have hcd : compDepth t x = (((pkAt t x).toNat - (kPlain x).toNat : ℕ) : ℕ∞) := by
        rw [compDepth_eq]
        rw [ENat.natCast_sub, ENat.natCast_toNat hpk_ne, ENat.natCast_toNat hk_ne]
      rw [hcd] at hgt
      exact Nat.cast_lt.mp hgt
    have hpk_nat : (pkAt t x).toNat ≤
        ⌈-Real.logb 2 (D n x).toReal⌉₊ + cPK * (Nat.clog 2 (n + 2) + 1) := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hpk_ne]
      simpa [Nat.cast_add, Nat.cast_mul] using hpk
    have hD_pos : 0 < (D n x).toReal :=
      ENNReal.toReal_pos (Function.mem_support.mp hx) (PMF.apply_ne_top _ _)
    have hD_le1 : (D n x).toReal ≤ 1 := PMF.toReal_apply_le_one _ _
    have hneg_nonneg : 0 ≤ -Real.logb 2 (D n x).toReal := by
      have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hD_pos.le hD_le1
      linarith
    have hceil_lt : (⌈-Real.logb 2 (D n x).toReal⌉₊ : ℝ) < -Real.logb 2 (D n x).toReal + 1 :=
      Nat.ceil_lt_add_one hneg_nonneg
    have hpk_real : ((pkAt t x).toNat : ℝ) <
        -Real.logb 2 (D n x).toReal + ((cPK * (Nat.clog 2 (n + 2) + 1) + 1 : ℕ) : ℝ) := by
      have h1 : ((pkAt t x).toNat : ℝ) ≤
          (⌈-Real.logb 2 (D n x).toReal⌉₊ : ℝ) + ((cPK * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) := by
        exact_mod_cast hpk_nat
      push_cast at h1 ⊢
      linarith
    have hsub_real : (α : ℝ) + ((kPlain x).toNat : ℝ) < ((pkAt t x).toNat : ℝ) := by
      have : α + (kPlain x).toNat < (pkAt t x).toNat := by omega
      exact_mod_cast this
    dsimp only [shift]
    push_cast at hpk_real ⊢
    linarith
  refine hmono.trans ((hb (ℓ n) (D n) (hD.support_len n) ((α : ℝ) - shift)).trans ?_)
  have hpow_ell : ((ℓ n + 2 : ℕ) : ℝ) ^ b ≤
      (2 : ℝ) ^ (((b * (dL + Nat.clog 2 (cL + 2) + 2) * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ)) := by
    have h1 : ℓ n + 2 ≤ 2 ^ (Nat.clog 2 (cL + 2)) * (2 ^ (Nat.clog 2 (n + 2))) ^ dL := by
      refine (hL_bound n).trans (Nat.mul_le_mul (Nat.le_pow_clog (by omega) _) ?_)
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) _) dL
    have h2 : ℓ n + 2 ≤ 2 ^ ((dL + Nat.clog 2 (cL + 2) + 2) * (Nat.clog 2 (n + 2) + 1)) := by
      refine h1.trans ?_
      rw [← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right (by omega) ?_
      nlinarith
    have h3 : (ℓ n + 2) ^ b ≤
        2 ^ (b * (dL + Nat.clog 2 (cL + 2) + 2) * (Nat.clog 2 (n + 2) + 1)) := by
      calc (ℓ n + 2) ^ b
          ≤ (2 ^ ((dL + Nat.clog 2 (cL + 2) + 2) * (Nat.clog 2 (n + 2) + 1))) ^ b :=
            Nat.pow_le_pow_left h2 b
        _ = 2 ^ (((dL + Nat.clog 2 (cL + 2) + 2) * (Nat.clog 2 (n + 2) + 1)) * b) := by
            rw [← pow_mul]
        _ = 2 ^ (b * (dL + Nat.clog 2 (cL + 2) + 2) * (Nat.clog 2 (n + 2) + 1)) := by ring_nf
    rw [Real.rpow_natCast]
    exact_mod_cast h3
  calc ((ℓ n + 2 : ℕ) : ℝ) ^ b / (2 : ℝ) ^ ((α : ℝ) - shift)
      ≤ (2 : ℝ) ^ (((b * (dL + Nat.clog 2 (cL + 2) + 2) * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ)) /
          (2 : ℝ) ^ ((α : ℝ) - shift) :=
        div_le_div_of_nonneg_right hpow_ell (Real.rpow_pos_of_pos (by norm_num) _).le
    _ = (2 : ℝ) ^ ((((b * (dL + Nat.clog 2 (cL + 2) + 2) * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ)) -
          ((α : ℝ) - shift)) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ (-(α : ℝ) + ((c * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        dsimp only [shift, c]
        push_cast
        nlinarith


end Papers.arxiv_2409_12744
