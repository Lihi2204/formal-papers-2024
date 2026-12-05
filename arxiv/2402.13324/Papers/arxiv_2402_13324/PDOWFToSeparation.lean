module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13324.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2402_13324.Combinators
import Papers.arxiv_2402_13324.CombinatorsRep
import Papers.arxiv_2402_13324.CombinatorsSeq
import Papers.arxiv_2402_13324.Concentration
import Papers.arxiv_2402_13324.PDOWFLanguage

/-!
# PD-OWFs Separate `PromiseBQP` from `PromiseQMA` (Proposition `pro:owf`)

Formalizes the repaired sliding-threshold separation for Section 3 (`main.tex:369-540`) of
Samuel Bouaziz--Ermann and Garazi Muguruza, *"Quantum Pseudorandomness Cannot Be Shrunk In a
Black-Box Way"* (`arXiv:2402.13324`):

## Main results

* `slidingPreimageLanguage_mem_promiseQMA`: repaired `PromiseQMA^O` membership of the
  sliding-threshold preimage promise language `ℒ^step`.
* `slidingPreimageLanguage_not_mem_promiseBQP`: repaired `PromiseBQP^O` non-membership of
  `ℒ^step` via the `b_i = a_{i+1}` off-promise-tolerant adaptive prefix search.
* `promiseBQPOracle_ne_promiseQMAOracle_of_existsPDOWF` and
  `promiseBQP_ne_promiseQMA_of_existsPDOWF`: **Proposition `pro:owf`** (`main.tex:369-372`).
-/

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Quantum Turing.MultiTapeTM
open scoped NNReal ENNReal

public section

namespace Papers.arxiv_2402_13324

private def decPreimage' : Decoder encPreimageInstance :=
  Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)

private def decLamY' : Decoder (encPair encUnary encBits) :=
  Decoder.pair Decoder.unary Decoder.bits

private def decBitsPair' : Decoder (encPair encBits encBits) :=
  Decoder.pair Decoder.bits Decoder.bits

private theorem fst_le_length_encPreimage' (p : PreimageInstance) :
    p.1 ≤ (encPreimageInstance p).length := by
  rw [length_encPair]
  have h1 : (encUnary p.1).length = p.1 := List.length_replicate
  omega

private theorem fst_le_length_encLamY' (lam : ℕ) (y : List Bool) :
    lam ≤ (encPair encUnary encBits (lam, y)).length := by
  rw [length_encPair]
  dsimp only
  have h1 : (encUnary lam).length = lam := List.length_replicate
  omega

private theorem snd_le_length_encLamY' (lam : ℕ) (y : List Bool) :
    y.length ≤ (encPair encUnary encBits (lam, y)).length := by
  rw [length_encPair]
  simp only [encBits_apply]
  omega

private theorem length_encPair_bits_ge_fst' (a b : List Bool) :
    a.length ≤ (encPair encBits encBits (a, b)).length := by
  rw [length_encPair]
  simp only [encBits_apply]
  omega

private theorem computableInPolyTime_isPrefix' {γ : Type} {encIn : γ ↪ List Bool}
    {pre word : γ → List Bool}
    (hpre : ComputableInPolyTime pre encIn encBits)
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime (fun a => decide (pre a <+: word a)) encIn encBool := by
  have hlen : ComputableInPolyTime (fun a => decide ((pre a).length ≤ (word a).length))
      encIn encBool := by fun_prop
  have htake : ComputableInPolyTime (fun a => (word a).take (pre a).length) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hword (by fun_prop)
  have heq : ComputableInPolyTime (fun a => decide ((word a).take (pre a).length = pre a))
      encIn encBool :=
    ComputableInPolyTime.decide_eq' htake hpre
  have hand : ComputableInPolyTime
      (fun a => decide ((pre a).length ≤ (word a).length) &&
        decide ((word a).take (pre a).length = pre a)) encIn encBool := by fun_prop
  refine hand.of_enc_eq fun a => ?_
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨List.IsPrefix.length_le h, (List.prefix_iff_eq_take.mp h).symm⟩
  · rintro ⟨_, h⟩
    rw [← h]
    exact List.take_prefix _ _

private theorem computableInPolyTime_encLamY' {γ : Type} {encIn : γ ↪ List Bool}
    {lam : γ → ℕ} {x : γ → List Bool}
    (hlam : ComputableInPolyTime lam encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => encPair encUnary encBits (lam a, x a)) encIn encBits :=
  (ComputableInPolyTime.of_eq (encIn := encPair encUnary encBits) (encOut := encBits)
    (f := fun p => encPair encUnary encBits p) fun _ => rfl).comp (hlam.prod hx)

private theorem computableInPolyTime_encPreimage' {γ : Type} {encIn : γ ↪ List Bool}
    {lam : γ → ℕ} {x' y : γ → List Bool}
    (hlam : ComputableInPolyTime lam encIn encUnary)
    (hx' : ComputableInPolyTime x' encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => encPreimageInstance (lam a, x' a, y a)) encIn encBits :=
  (ComputableInPolyTime.of_eq (encIn := encPreimageInstance) (encOut := encBits)
    (f := fun p => encPreimageInstance p) fun _ => rfl).comp (hlam.prod (hx'.prod hy))

private theorem pmf_map_congr_support' {α β : Type*} (p : PMF α) {f g : α → β}
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private theorem exp_neg_four_lt_one_third : Real.exp (-4 : ℝ) ≤ (1 / 3 : ℝ) := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 4) (by norm_num : (0 : ℝ) < 3)]
  have h1 := Real.add_one_le_exp (4 : ℝ)
  linarith

/-- **Repaired Lemma `lemma:linqma` for `ℒ^step`**: the sliding-threshold preimage promise
language `slidingPreimageLanguage O m ℓ F` belongs to `PromiseQMAOracle O encPreimageInstance`. -/
theorem slidingPreimageLanguage_mem_promiseQMA (O : QuantumOracle) (m ℓ : ℕ → ℕ)
    (F : QPTAlgorithm)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    slidingPreimageLanguage O m ℓ F ∈ PromiseQMAOracle O encPreimageInstance := by
  let mkQ : List Bool → List Bool := fun u =>
    let pair := decBitsPair'.decode u
    let inst := decPreimage'.decode pair.1
    encPair encUnary encBits (inst.1, pair.2.take (m inst.1))
  have hmkQ : ComputableInPolyTime mkQ encBits encBits := by
    have hdec2 : ComputableInPolyTime (fun u => (decBitsPair'.decode u).2) encBits encBits := by
      fun_prop
    have hlam : ComputableInPolyTime (fun u => (decPreimage'.decode (decBitsPair'.decode u).1).1)
        encBits encUnary := by fun_prop
    have htake := ComputableInPolyTime.bitsTakeWithInput hdec2 (hm.comp hlam)
    exact computableInPolyTime_encLamY' hlam htake
  let R : ℕ → ℕ := fun N => 128 * (maxUpTo m N) ^ 2
  let L : ℕ → ℕ := fun N => 2 * N + 1 + maxUpTo m N
  have hm_max : ComputableInPolyTime (maxUpTo m) encUnary encUnary :=
    computableInPolyTime_maxUpTo hm
  have hR : ComputableInPolyTime R encUnary encUnary := by fun_prop
  have hL : ComputableInPolyTime L encUnary encUnary := by fun_prop
  let post : List Bool × List (List Bool) → List Bool := fun q =>
    let pair := decBitsPair'.decode q.1
    let inst := decPreimage'.decode pair.1
    let lam := inst.1
    let x' := inst.2.1
    let y := inst.2.2
    let x := pair.2.take (m lam)
    let M := m lam
    let i := x'.length
    let cnt := q.2.count y
    [decide (1 ≤ M) && decide (i ≤ M) && decide (x' <+: x) &&
      decide ((4 * M - (i + 1)) * q.2.length ≤ 4 * M * cnt)]
  have hpost : ComputableInPolyTime post (encPair encBits (encList encBits)) encBits := by
    have hpair2 : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) => (decBitsPair'.decode q.1).2)
        (encPair encBits (encList encBits)) encBits := by fun_prop
    have hlam : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          (decPreimage'.decode (decBitsPair'.decode q.1).1).1)
        (encPair encBits (encList encBits)) encUnary := by fun_prop
    have hx' : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          (decPreimage'.decode (decBitsPair'.decode q.1).1).2.1)
        (encPair encBits (encList encBits)) encBits := by fun_prop
    have hy : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          (decPreimage'.decode (decBitsPair'.decode q.1).1).2.2)
        (encPair encBits (encList encBits)) encBits := by fun_prop
    have hM : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          m (decPreimage'.decode (decBitsPair'.decode q.1).1).1)
        (encPair encBits (encList encBits)) encUnary := hm.comp hlam
    have hx : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          (decBitsPair'.decode q.1).2.take (m (decPreimage'.decode (decBitsPair'.decode q.1).1).1))
        (encPair encBits (encList encBits)) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hpair2 hM
    have hpre_pt := computableInPolyTime_isPrefix' hx' hx
    have hcnt : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          q.2.count (decPreimage'.decode (decBitsPair'.decode q.1).1).2.2)
        (encPair encBits (encList encBits)) encUnary :=
      ComputableInPolyTime.countWithInput (ComputableInPolyTime.snd _ _) hy
    have hlen_outs : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) => q.2.length)
        (encPair encBits (encList encBits)) encUnary := by fun_prop
    exact (ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp (by fun_prop)
  let B := repeatCall F R L mkQ post hR hL hmkQ hpost
  let V := measureInputThenRun (maxUpTo m) hm_max B
  rw [mem_promiseQMAOracle_iff]
  refine ⟨V, fun p => ?_⟩
  let encP := encPreimageInstance p
  let W := maxUpTo m encP.length
  let M := m p.1
  let i := p.2.1.length
  have hqW : V.qWidth encP.length = W := measureInputThenRun_qWidth (maxUpTo m) hm_max B encP.length
  have hlam_le_enc : p.1 ≤ encP.length := fst_le_length_encPreimage' p
  have hm_le_W : M ≤ W := le_maxUpTo m hlam_le_enc
  have hB_bern : ∀ (w : Fin W → Bool), 1 ≤ M → i ≤ M →
      B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn w)) =
        if p.2.1 <+: (List.ofFn w).take M then
          ∑ v : Fin (R (encPair encBits encBits (encP, List.ofFn w)).length) → Bool,
            if (4 * M - (i + 1)) * R (encPair encBits encBits (encP, List.ofFn w)).length ≤
                4 * M * countTrue v then
              bernWeight (owfOutputProb O F p.1 ((List.ofFn w).take M) p.2.2) v
            else 0
        else 0 := by
    intro w hM1 hiM
    let u := encPair encBits encBits (encP, List.ofFn w)
    let x := (List.ofFn w).take M
    let r := R u.length
    have hdec_u : decBitsPair'.decode u = (encP, List.ofFn w) :=
      decBitsPair'.decode_enc (encP, List.ofFn w)
    have hdec_p : decPreimage'.decode encP = p := decPreimage'.decode_enc p
    have hlam_le_u : p.1 ≤ u.length := hlam_le_enc.trans (length_encPair_bits_ge_fst' encP _)
    have hmk_eq : mkQ u = encPair encUnary encBits (p.1, x) := by
      simp only [mkQ, hdec_u, hdec_p, x, M]
    have hmk_len : (mkQ u).length ≤ L u.length := by
      rw [hmk_eq, length_encPair]
      have h1 : (encUnary p.1).length = p.1 := List.length_replicate
      have h2 : (encBits x).length = x.length := by simp
      have hxlen : x.length ≤ M := List.length_take_le _ _
      have hm_le_u : M ≤ maxUpTo m u.length := le_maxUpTo m hlam_le_u
      dsimp only [L]
      omega
    change B.classicalAcceptProb O u = _
    rw [QPTAlgorithm.classicalAcceptProb_eq,
      B.acceptProb_eq_outputPMF_headD O u (ket fun _ => false) (norm_ket _),
      ← QPTAlgorithm.classicalOutputPMF_eq]
    have hB_pmf := classicalOutputPMF_repeatCall F R L mkQ post hR hL hmkQ hpost O u hmk_len
    rw [hB_pmf, PMF.map_comp, hmk_eq, ← evalOWF_eq]
    by_cases hpre : p.2.1 <+: x
    · rw [ite_eq_left hpre]
      have hmap_eq : (iidListPMF (evalOWF O F p.1 x) r).map
          ((fun l : List Bool => l.headD false) ∘ fun outs => post (u, outs)) =
          (iidListPMF (evalOWF O F p.1 x) r).map
            (fun outs =>
              decide ((4 * M - (i + 1)) * r ≤
                4 * M * outs.countP (fun z => decide (z = p.2.2)))) := by
        refine pmf_map_congr_support' _ fun outs houts => ?_
        have hlen := length_of_mem_support_iidListPMF _ houts
        have hfun : (fun x : List Bool => x == p.2.2) = fun z => decide (z = p.2.2) := by
          funext z; rw [Bool.eq_iff_iff]; simp
        simp only [Function.comp_apply, post, hdec_u, hdec_p, M, i, x, hM1, hiM, hpre, hlen,
          decide_true, Bool.true_and, List.headD_cons, List.count_eq_countP, hfun]
      rw [hmap_eq,
        iidListPMF_countP_toReal (P := fun c => (4 * M - (i + 1)) * r ≤ 4 * M * c)]
      have hpmap : ((evalOWF O F p.1 x).map (fun z => decide (z = p.2.2)) true).toReal =
          owfOutputProb O F p.1 x p.2.2 := by
        rw [owfOutputProb_eq, PMF.map_apply, tsum_eq_single p.2.2]
        · simp
        · intro z hz; simp [hz]
      rw [hpmap]
    · rw [ite_eq_right hpre]
      have hmap0 : ((fun l : List Bool => l.headD false) ∘ fun outs => post (u, outs)) =
          fun _ => false := by
        funext outs
        simp only [Function.comp_apply, post, hdec_u, hdec_p, M, x, hpre, decide_false,
          Bool.and_false, Bool.false_and, List.headD_cons]
      rw [hmap0, PMF.map_apply]
      simp
  constructor
  · intro hyes
    rw [mem_slidingPreimageLanguage_yes] at hyes
    rcases hyes with ⟨hM1, hiM, _, x, hpre, hprob⟩
    let w : Fin W → Bool := fun j => if h : j.val < M then x ⟨j.val, h⟩ else false
    have htake_w : (List.ofFn w).take M = List.ofFn x := by
      apply List.ext_getElem
      · simp [hm_le_W, M]
      · intro j hj₁ hj₂
        simp only [List.length_ofFn] at hj₂
        have hjM : j < M := hj₂
        simp [w, hjM]
    refine ⟨castQubits hqW.symm (ket w), by rw [LinearIsometryEquiv.norm_map, norm_ket], ?_⟩
    rw [acceptProb_measureInputThenRun (maxUpTo m) hm_max B O encP (ket w)]
    have hsum_ket : (∑ v : Fin W → Bool, ‖(ket w).ofLp v‖ ^ 2 *
          B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn v))) =
        B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn w)) := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw; simp [ket_apply, hvw]
      · simp
    rw [hsum_ket, hB_bern w hM1 hiM, htake_w, ite_eq_left hpre]
    let u := encPair encBits encBits (encP, List.ofFn w)
    let r := R u.length
    let prob := owfOutputProb O F p.1 (List.ofFn x) p.2.2
    have hp0 : 0 ≤ prob := owfOutputProb_nonneg _ _ _ _ _
    have hp1 : prob ≤ 1 := owfOutputProb_le_one _ _ _ _ _
    have hM_le_u : M ≤ maxUpTo m u.length :=
      le_maxUpTo m (hlam_le_enc.trans (length_encPair_bits_ge_fst' encP _))
    have hr_ge : 128 * M ^ 2 ≤ r :=
      Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hM_le_u 2)
    have hcomp_sum : (∑ v : Fin r → Bool,
          if (4 * M - (i + 1)) * r ≤ 4 * M * countTrue v then bernWeight prob v else 0) +
        (∑ v : Fin r → Bool with ¬ ((4 * M - (i + 1)) * r ≤ 4 * M * countTrue v),
          bernWeight prob v) = 1 := by
      rw [← Finset.sum_filter, ← sum_bernWeight (R := r) prob]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ _ (bernWeight prob)
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
    have hsub : (Finset.univ.filter fun v : Fin r → Bool =>
          ¬ ((4 * M - (i + 1)) * r ≤ 4 * M * countTrue v)) ⊆
        Finset.univ.filter fun v : Fin r → Bool =>
          (countTrue v : ℝ) ≤ (r : ℝ) * (prob - 1 / (8 * (M : ℝ))) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv ⊢
      have hi4M : i + 1 ≤ 4 * M := by omega
      have hvR : (4 * M * countTrue v : ℝ) < ((4 * M - (i + 1)) * r : ℕ) := by
        exact_mod_cast hv
      have hcast : (((4 * M - (i + 1)) * r : ℕ) : ℝ) =
          (4 * (M : ℝ) - ((i : ℝ) + 1)) * (r : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hi4M]
        push_cast
        ring
      rw [hcast] at hvR
      rw [slidingYesThreshold_eq] at hprob
      have hmid : (4 * (M : ℝ) - ((i : ℝ) + 1)) =
          4 * (M : ℝ) * (1 - ((2 * i + 1 : ℕ) : ℝ) / (8 * (M : ℝ)) - 1 / (8 * (M : ℝ))) := by
        field_simp [hM_pos.ne']
        push_cast
        ring
      have hle1 : (4 * (M : ℝ) - ((i : ℝ) + 1)) * (r : ℝ) ≤
          4 * (M : ℝ) * ((r : ℝ) * (prob - 1 / (8 * (M : ℝ)))) := by
        rw [hmid]
        have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hmr : 0 ≤ 4 * (M : ℝ) * (r : ℝ) := by positivity
        have hstep : 1 - ((2 * i + 1 : ℕ) : ℝ) / (8 * (M : ℝ)) - 1 / (8 * (M : ℝ)) ≤
            prob - 1 / (8 * (M : ℝ)) := by linarith
        calc 4 * (M : ℝ) *
              (1 - ((2 * i + 1 : ℕ) : ℝ) / (8 * (M : ℝ)) - 1 / (8 * (M : ℝ))) * (r : ℝ)
            = (4 * (M : ℝ) * (r : ℝ)) *
                (1 - ((2 * i + 1 : ℕ) : ℝ) / (8 * (M : ℝ)) - 1 / (8 * (M : ℝ))) := by ring
          _ ≤ (4 * (M : ℝ) * (r : ℝ)) * (prob - 1 / (8 * (M : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep hmr
          _ = 4 * (M : ℝ) * ((r : ℝ) * (prob - 1 / (8 * (M : ℝ)))) := by ring
      nlinarith
    have hfail : (∑ v : Fin r → Bool with ¬ ((4 * M - (i + 1)) * r ≤ 4 * M * countTrue v),
          bernWeight prob v) ≤ 1 / 3 := by
      calc ∑ v : Fin r → Bool with ¬ ((4 * M - (i + 1)) * r ≤ 4 * M * countTrue v),
              bernWeight prob v
          ≤ ∑ v : Fin r → Bool with (countTrue v : ℝ) ≤ (r : ℝ) * (prob - 1 / (8 * (M : ℝ))),
              bernWeight prob v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => bernWeight_nonneg hp0 hp1 v
        _ ≤ Real.exp (-2 * (r : ℝ) * (1 / (8 * (M : ℝ))) ^ 2) :=
            bernoulli_lower_tail_le hp0 hp1 (by positivity)
        _ ≤ Real.exp (-4) := by
            apply Real.exp_le_exp.mpr
            have hrR : 128 * (M : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr_ge
            have hsimp : -2 * (r : ℝ) * (1 / (8 * (M : ℝ))) ^ 2 =
                -(r : ℝ) / (32 * (M : ℝ) ^ 2) := by
              field_simp [hM_pos.ne']; ring
            rw [hsimp, div_le_iff₀ (by positivity : (0 : ℝ) < 32 * (M : ℝ) ^ 2)]
            linarith
        _ ≤ 1 / 3 := exp_neg_four_lt_one_third
    linarith
  · intro hno ψ hψ
    rw [mem_slidingPreimageLanguage_no] at hno
    rcases hno with ⟨hM1, hiM, _, hxno⟩
    let ψW : Qubits W := castQubits hqW ψ
    have hψW_norm : ‖ψW‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hψ]
    have hψ_back : ψ = castQubits hqW.symm ψW := by
      dsimp only [ψW]
      have hcancel : ∀ {a b : ℕ} (h : a = b) (v : Qubits a),
          castQubits h.symm (castQubits h v) = v := by
        rintro a _ rfl v; simp [castQubits_refl]
      exact (hcancel hqW ψ).symm
    rw [hψ_back, acceptProb_measureInputThenRun (maxUpTo m) hm_max B O encP ψW]
    have hpt : ∀ w : Fin W → Bool,
        B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn w)) ≤ (1 / 3 : ℝ) := by
      intro w
      rw [hB_bern w hM1 hiM]
      let x₀ : Fin M → Bool := fun j => w ⟨j.val, lt_of_lt_of_le j.isLt hm_le_W⟩
      have htake_eq : (List.ofFn w).take M = List.ofFn x₀ := by
        apply List.ext_getElem
        · simp [hm_le_W]
        · intro j hj₁ hj₂
          simp only [List.length_ofFn] at hj₂
          simp [x₀]
      rw [htake_eq]
      by_cases hpre : p.2.1 <+: List.ofFn x₀
      · rw [ite_eq_left hpre]
        rcases hxno x₀ with hnpre | hprob
        · exact (hnpre hpre).elim
        · let u := encPair encBits encBits (encP, List.ofFn w)
          let r := R u.length
          let prob := owfOutputProb O F p.1 (List.ofFn x₀) p.2.2
          have hp0 : 0 ≤ prob := owfOutputProb_nonneg _ _ _ _ _
          have hp1 : prob ≤ 1 := owfOutputProb_le_one _ _ _ _ _
          have hM_le_u : M ≤ maxUpTo m u.length :=
            le_maxUpTo m (hlam_le_enc.trans (length_encPair_bits_ge_fst' encP _))
          have hr_ge : 128 * M ^ 2 ≤ r :=
            Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hM_le_u 2)
          have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
          rw [← Finset.sum_filter]
          have hsub : (Finset.univ.filter fun v : Fin r → Bool =>
                (4 * M - (i + 1)) * r ≤ 4 * M * countTrue v) ⊆
              Finset.univ.filter fun v : Fin r → Bool =>
                (r : ℝ) * (prob + 1 / (8 * (M : ℝ))) ≤ (countTrue v : ℝ) := by
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            have hi4M : i + 1 ≤ 4 * M := by omega
            have hvR : (((4 * M - (i + 1)) * r : ℕ) : ℝ) ≤ (4 * M * countTrue v : ℝ) := by
              exact_mod_cast hv
            have hcast : (((4 * M - (i + 1)) * r : ℕ) : ℝ) =
                (4 * (M : ℝ) - ((i : ℝ) + 1)) * (r : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_sub hi4M]; push_cast; ring
            rw [hcast] at hvR
            rw [slidingNoThreshold_eq] at hprob
            have hmid : (4 * (M : ℝ) - ((i : ℝ) + 1)) =
                4 * (M : ℝ) *
                  (1 - ((2 * i + 3 : ℕ) : ℝ) / (8 * (M : ℝ)) + 1 / (8 * (M : ℝ))) := by
              field_simp [hM_pos.ne']
              push_cast
              ring
            have hle1 : 4 * (M : ℝ) * ((r : ℝ) * (prob + 1 / (8 * (M : ℝ)))) ≤
                (4 * (M : ℝ) - ((i : ℝ) + 1)) * (r : ℝ) := by
              rw [hmid]
              have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
              have hmr : 0 ≤ 4 * (M : ℝ) * (r : ℝ) := by positivity
              have hstep : prob + 1 / (8 * (M : ℝ)) ≤
                  1 - ((2 * i + 3 : ℕ) : ℝ) / (8 * (M : ℝ)) + 1 / (8 * (M : ℝ)) := by linarith
              calc 4 * (M : ℝ) * ((r : ℝ) * (prob + 1 / (8 * (M : ℝ))))
                  = (4 * (M : ℝ) * (r : ℝ)) * (prob + 1 / (8 * (M : ℝ))) := by ring
                _ ≤ (4 * (M : ℝ) * (r : ℝ)) *
                      (1 - ((2 * i + 3 : ℕ) : ℝ) / (8 * (M : ℝ)) + 1 / (8 * (M : ℝ))) :=
                    mul_le_mul_of_nonneg_left hstep hmr
                _ = 4 * (M : ℝ) *
                      (1 - ((2 * i + 3 : ℕ) : ℝ) / (8 * (M : ℝ)) + 1 / (8 * (M : ℝ))) *
                        (r : ℝ) := by ring
            nlinarith
          calc ∑ v : Fin r → Bool with (4 * M - (i + 1)) * r ≤ 4 * M * countTrue v,
                  bernWeight prob v
              ≤ ∑ v : Fin r → Bool with (r : ℝ) * (prob + 1 / (8 * (M : ℝ))) ≤ (countTrue v : ℝ),
                  bernWeight prob v :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => bernWeight_nonneg hp0 hp1 v
            _ ≤ Real.exp (-2 * (r : ℝ) * (1 / (8 * (M : ℝ))) ^ 2) :=
                bernoulli_upper_tail_le hp0 hp1 (by positivity)
            _ ≤ Real.exp (-4) := by
                apply Real.exp_le_exp.mpr
                have hrR : 128 * (M : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr_ge
                have hsimp : -2 * (r : ℝ) * (1 / (8 * (M : ℝ))) ^ 2 =
                    -(r : ℝ) / (32 * (M : ℝ) ^ 2) := by
                  field_simp [hM_pos.ne']; ring
                rw [hsimp, div_le_iff₀ (by positivity : (0 : ℝ) < 32 * (M : ℝ) ^ 2)]
                linarith
            _ ≤ 1 / 3 := exp_neg_four_lt_one_third
      · rw [ite_eq_right hpre]; norm_num
    calc ∑ w : Fin W → Bool, ‖ψW.ofLp w‖ ^ 2 *
            B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn w))
        ≤ ∑ w : Fin W → Bool, ‖ψW.ofLp w‖ ^ 2 * (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (sq_nonneg _)
      _ = (∑ w : Fin W → Bool, ‖ψW.ofLp w‖ ^ 2) * (1 / 3 : ℝ) := by rw [← Finset.sum_mul]
      _ = 1 / 3 := by rw [← EuclideanSpace.norm_sq_eq, hψW_norm, one_pow, one_mul]

private theorem tsum_iteratedBitPMF_take_ge (step : List Bool → PMF Bool)
    (g : List Bool → ENNReal) :
    ∀ {M R : ℕ}, M ≤ R →
      ∑' bs, iteratedBitPMF step R bs * g (bs.take M) =
        ∑' bs, iteratedBitPMF step M bs * g bs
  | M, R, hMR => by
    induction R with
    | zero =>
      have hM0 : M = 0 := Nat.le_zero.mp hMR
      subst hM0
      rw [tsum_iteratedBitPMF_mul step (fun bs => g (bs.take 0)) 0,
        tsum_iteratedBitPMF_mul step g 0]
      simp
    | succ r ih =>
      by_cases hMr : M ≤ r
      · rw [tsum_iteratedBitPMF_mul step (fun bs => g (bs.take M)) (r + 1)]
        have hinner : ∀ bs : List Bool,
            iteratedBitPMF step r bs * ∑' b, step bs b * g ((bs ++ [b]).take M) =
              iteratedBitPMF step r bs * g (bs.take M) := fun bs => by
          by_cases hmem : bs ∈ (iteratedBitPMF step r).support
          · have hlen := length_of_mem_support_iteratedBitPMF step hmem
            have htk : ∀ b, (bs ++ [b]).take M = bs.take M := fun b =>
              List.take_append_of_le_length (by omega)
            simp_rw [htk]
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          · rw [PMF.mem_support_iff, not_not] at hmem
            simp [hmem]
        simp_rw [hinner]
        exact ih hMr
      · have heq : M = r + 1 := by omega
        subst heq
        refine tsum_congr fun bs => ?_
        by_cases hmem : bs ∈ (iteratedBitPMF step (r + 1)).support
        · have hlen := length_of_mem_support_iteratedBitPMF step hmem
          rw [List.take_of_length_le hlen.le]
        · rw [PMF.mem_support_iff, not_not] at hmem
          simp [hmem]

private theorem prefix_snoc_either {M : ℕ} {x : Fin M → Bool} {curr : List Bool}
    (hpre : curr <+: List.ofFn x) (hlen : curr.length < M) :
    curr ++ [false] <+: List.ofFn x ∨ curr ++ [true] <+: List.ofFn x := by
  have h1 : (List.ofFn x).take (curr.length + 1) = curr ++ [x ⟨curr.length, hlen⟩] := by
    rw [List.take_add_one, List.getElem?_ofFn, dite_eq_left hlen, Option.toList_some,
      ← List.prefix_iff_eq_take.mp hpre]
  have hpref : curr ++ [x ⟨curr.length, hlen⟩] <+: List.ofFn x := by
    rw [← h1]; exact List.take_prefix _ _
  cases hb : x ⟨curr.length, hlen⟩
  · left; rwa [hb] at hpref
  · right; rwa [hb] at hpref

/-- **Repaired Lemma `lemma:lnotinbqp` for `ℒ^step`**: if `F` is a PD-OWF relative to `O`, then
`slidingPreimageLanguage O m ℓ F ∉ PromiseBQPOracle O encPreimageInstance`. -/
theorem slidingPreimageLanguage_not_mem_promiseBQP (O : QuantumOracle) (m ℓ : ℕ → ℕ)
    (μ : ℕ → ℝ) (F : QPTAlgorithm) (hF : IsPDOWF O m ℓ μ F) :
    slidingPreimageLanguage O m ℓ F ∉ PromiseBQPOracle O encPreimageInstance := by
  rw [mem_promiseBQPOracle_iff]
  rintro ⟨B, _, hB⟩
  let Bamp := amplifyBQP B (fun N => 18 * (N + 1)) (by fun_prop)
  let mkQ : List Bool × List Bool → List Bool := fun q =>
    let p := decLamY'.decode q.1
    encPreimageInstance (p.1, q.2.map (!·) ++ [false], p.2)
  have hmkQ : ComputableInPolyTime mkQ (encPair encBits encBits) encBits := by
    have hlam : ComputableInPolyTime (fun q : List Bool × List Bool => (decLamY'.decode q.1).1)
        (encPair encBits encBits) encUnary := by fun_prop
    have hy : ComputableInPolyTime (fun q : List Bool × List Bool => (decLamY'.decode q.1).2)
        (encPair encBits encBits) encBits := by fun_prop
    have hmap : ComputableInPolyTime (fun q : List Bool × List Bool => q.2.map (!·))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsMapWithInput (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.of_finite fun b : Bool => !b).comp
          (ComputableInPolyTime.snd _ _))
    have happ : ComputableInPolyTime (fun q : List Bool × List Bool => q.2.map (!·) ++ [false])
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend hmap (ComputableInPolyTime.const [false])
    exact computableInPolyTime_encPreimage' hlam happ hy
  let post : List Bool × List Bool → List Bool := fun q =>
    let p := decLamY'.decode q.1
    (q.2.map (!·)).take (m p.1)
  have hpost : ComputableInPolyTime post (encPair encBits encBits) encBits := by
    have hlam : ComputableInPolyTime (fun q : List Bool × List Bool => (decLamY'.decode q.1).1)
        (encPair encBits encBits) encUnary := by fun_prop
    have hmap : ComputableInPolyTime (fun q : List Bool × List Bool => q.2.map (!·))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsMapWithInput (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.of_finite fun b : Bool => !b).comp
          (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.bitsTakeWithInput hmap (hF.polyTime_m.comp hlam)
  have hm_max : ComputableInPolyTime (maxUpTo m) encUnary encUnary :=
    computableInPolyTime_maxUpTo hF.polyTime_m
  let L : ℕ → ℕ := fun N => 3 * N + 2 * maxUpTo m N + 4
  have hL : ComputableInPolyTime L encUnary encUnary := by fun_prop
  let A := adaptiveBitLoop Bamp (maxUpTo m) L mkQ post hm_max hL hmkQ hpost
  have hA_sec : Negligible (owfInversionProb O m F A) :=
    hF.secure A (adaptiveBitLoop_qWidth _ _ _ _ _ _ _ _ _)
  obtain ⟨ε, hε, hK⟩ := hF.pseudodet
  obtain ⟨cm, hc_pos, Cmu, _, hmu_ev⟩ := hF.mu_bound
  obtain ⟨cm_poly, dm_poly, hm_poly⟩ := hF.polyTime_m.polyBounded.exists_le
  have hm_bound : ∀ lam, m lam ≤ cm_poly * (lam + 1) ^ dm_poly := fun lam => by
    have h1 : (encUnary lam).length = lam := List.length_replicate
    simpa [h1] using hm_poly lam
  have hmu_half : ∀ᶠ lam : ℕ in Filter.atTop, μ lam ≤ (1 / 2 : ℝ) := by
    have hten : Filter.Tendsto (fun lam : ℕ => Cmu * (lam : ℝ) ^ (-cm)) Filter.atTop (nhds 0) := by
      have h0 := tendsto_rpow_neg_atTop hc_pos
      have hnat : Filter.Tendsto (fun lam : ℕ => (lam : ℝ) ^ (-cm)) Filter.atTop (nhds 0) :=
        h0.comp tendsto_natCast_atTop_atTop
      simpa using hnat.const_mul Cmu
    filter_upwards [hmu_ev, hten.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      lam h1 h2
    exact h1.2.trans h2
  have hε_small : ∀ᶠ lam : ℕ in Filter.atTop,
      (ε lam : ℝ) ≤ 1 / (8 * (m lam : ℝ)) ∧ (ε lam : ℝ) ≤ (1 / 2 : ℝ) := by
    have hε1 := negligible_eventually_le_inv_pow hε (dm_poly + 2)
    have hε2 := negligible_eventually_le_inv_pow hε 1
    filter_upwards [hε1, hε2, hF.m_pos_eventually,
      Filter.eventually_ge_atTop (max 2 (8 * (cm_poly + 1) * 2 ^ dm_poly))] with
      lam h1 h2 hm1 hbig
    have hlam_pos : (0 : ℝ) < lam := by
      have : 2 ≤ lam := le_trans (le_max_left _ _) hbig
      exact_mod_cast (show 0 < lam by omega)
    have hM_pos : (0 : ℝ) < m lam := by exact_mod_cast hm1
    constructor
    · have hm_le : (m lam : ℝ) ≤ (cm_poly : ℝ) * ((lam : ℝ) + 1) ^ dm_poly := by
        exact_mod_cast hm_bound lam
      have hlam1_le : (lam : ℝ) + 1 ≤ 2 * (lam : ℝ) := by
        have : (2 : ℝ) ≤ lam := by exact_mod_cast (le_trans (le_max_left _ _) hbig)
        linarith
      have hpow_le : ((lam : ℝ) + 1) ^ dm_poly ≤ (2 : ℝ) ^ dm_poly * (lam : ℝ) ^ dm_poly := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hlam1_le _
      have h8m : 8 * (m lam : ℝ) ≤ (lam : ℝ) ^ (dm_poly + 2) := by
        have hconst : (8 * (cm_poly + 1) * 2 ^ dm_poly : ℝ) ≤ (lam : ℝ) := by
          exact_mod_cast (le_trans (le_max_right _ _) hbig)
        have hlam_ge1 : (1 : ℝ) ≤ lam := by
          have : (2 : ℝ) ≤ lam := by exact_mod_cast (le_trans (le_max_left _ _) hbig)
          linarith
        have hpow_ge : (lam : ℝ) * (lam : ℝ) ^ dm_poly ≤ (lam : ℝ) ^ (dm_poly + 2) := by
          calc (lam : ℝ) * (lam : ℝ) ^ dm_poly
              ≤ (lam : ℝ) * (lam : ℝ) * (lam : ℝ) ^ dm_poly :=
                mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hlam_pos.le dm_poly)
            _ = (lam : ℝ) ^ (dm_poly + 2) := by rw [pow_add, pow_two]; ring
        calc 8 * (m lam : ℝ)
            ≤ 8 * ((cm_poly : ℝ) * ((2 : ℝ) ^ dm_poly * (lam : ℝ) ^ dm_poly)) := by
              have : (0 : ℝ) ≤ cm_poly := Nat.cast_nonneg _
              nlinarith
          _ ≤ (8 * ((cm_poly : ℝ) + 1) * (2 : ℝ) ^ dm_poly) * (lam : ℝ) ^ dm_poly := by
              have : (0 : ℝ) ≤ (2 : ℝ) ^ dm_poly * (lam : ℝ) ^ dm_poly := by positivity
              nlinarith
          _ ≤ (lam : ℝ) * (lam : ℝ) ^ dm_poly := by
              nlinarith [pow_nonneg hlam_pos.le dm_poly]
          _ ≤ (lam : ℝ) ^ (dm_poly + 2) := hpow_ge
      have hinv : 1 / (lam : ℝ) ^ (dm_poly + 2) ≤ 1 / (8 * (m lam : ℝ)) := by
        rw [one_div, one_div]
        exact inv_anti₀ (by positivity) h8m
      exact h1.trans hinv
    · have h2le : (2 : ℝ) ≤ lam := by exact_mod_cast (le_trans (le_max_left _ _) hbig)
      have hinv : 1 / (lam : ℝ) ^ 1 ≤ 1 / 2 := by
        rw [pow_one, one_div, one_div]
        exact inv_anti₀ (by norm_num) h2le
      exact h2.trans hinv
  have hdelta_small : ∀ᶠ lam : ℕ in Filter.atTop,
      (m lam : ℝ) * Real.exp (-(lam + 1 : ℝ)) ≤ (1 / 4 : ℝ) := by
    have hlo := (Real.isLittleO_pow_exp_atTop (n := dm_poly)).comp_tendsto
      tendsto_natCast_atTop_atTop
    have hten : Filter.Tendsto (fun lam : ℕ => ((lam : ℝ) ^ dm_poly) / Real.exp (lam : ℝ))
        Filter.atTop (nhds 0) := hlo.tendsto_div_nhds_zero
    have hten2 : Filter.Tendsto
        (fun lam : ℕ =>
          ((cm_poly + 1 : ℝ) * (2 : ℝ) ^ dm_poly) * (((lam : ℝ) ^ dm_poly) / Real.exp (lam : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hten.const_mul ((cm_poly + 1 : ℝ) * (2 : ℝ) ^ dm_poly)
    filter_upwards [hten2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      Filter.eventually_ge_atTop 1] with lam hsmall h1
    have hlam_ge1 : (1 : ℝ) ≤ lam := by exact_mod_cast h1
    have hm_le : (m lam : ℝ) ≤ (cm_poly + 1 : ℝ) * (2 : ℝ) ^ dm_poly * (lam : ℝ) ^ dm_poly := by
      have hraw : (m lam : ℝ) ≤ (cm_poly : ℝ) * ((lam : ℝ) + 1) ^ dm_poly := by
        exact_mod_cast hm_bound lam
      have hpow : ((lam : ℝ) + 1) ^ dm_poly ≤ (2 : ℝ) ^ dm_poly * (lam : ℝ) ^ dm_poly := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have : (0 : ℝ) ≤ cm_poly := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (2 : ℝ) ^ dm_poly * (lam : ℝ) ^ dm_poly := by positivity
      nlinarith
    have hexp_le : Real.exp (-(lam + 1 : ℝ)) ≤ (Real.exp (lam : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (m lam : ℝ) * Real.exp (-(lam + 1 : ℝ))
        ≤ ((cm_poly + 1 : ℝ) * (2 : ℝ) ^ dm_poly * (lam : ℝ) ^ dm_poly) *
            (Real.exp (lam : ℝ))⁻¹ :=
          mul_le_mul hm_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = ((cm_poly + 1 : ℝ) * (2 : ℝ) ^ dm_poly) *
            (((lam : ℝ) ^ dm_poly) / Real.exp (lam : ℝ)) := by ring
      _ ≤ 1 / 4 := hsmall
  have hinv_ge : ∀ᶠ lam : ℕ in Filter.atTop,
      (9 / 128 : ℝ) ≤ (owfInversionProb O m F A lam : ℝ) := by
    filter_upwards [hF.m_pos_eventually, hmu_half, hε_small, hdelta_small] with
      lam hM1 hmu hε_s hdel
    let M := m lam
    obtain ⟨K, hKcard, hKgood⟩ := hK lam
    let δ : ℝ := Real.exp (-(lam + 1 : ℝ))
    have hδ_nn : 0 ≤ δ := (Real.exp_pos _).le
    have hgood_inv : ∀ y : List Bool, y.length = ℓ lam →
        (∃ x₀ : Fin M → Bool, slidingYesThreshold M 0 ≤ owfOutputProb O F lam (List.ofFn x₀) y) →
        ENNReal.ofReal ((3 / 4 : ℝ) * (3 / 8 : ℝ)) ≤
          ((A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
            (evalOWF O F lam x').map fun y' => decide (y' = y)) true := by
      intro y hylen ⟨x₀, hx₀⟩
      let u := encPair encUnary encBits (lam, y)
      have hdec_u : decLamY'.decode u = (lam, y) := decLamY'.decode_enc (lam, y)
      have hlam_le_u : lam ≤ u.length := fst_le_length_encLamY' lam y
      have hy_le_u : y.length ≤ u.length := snd_le_length_encLamY' lam y
      have hM_le_R : M ≤ maxUpTo m u.length := le_maxUpTo m hlam_le_u
      have hLen_mk : ∀ bs : List Bool, bs.length < maxUpTo m u.length →
          (mkQ (u, bs)).length ≤ L u.length := fun bs hbs => by
        simp only [mkQ, hdec_u, L]
        rw [length_encPair, length_encPair]
        dsimp only
        have h1 : (encUnary lam).length = lam := List.length_replicate
        have h2 : (encBits (bs.map (!·) ++ [false])).length = bs.length + 1 := by simp
        have h3 : (encBits y).length = y.length := by simp
        omega
      have hA_pmf := classicalOutputPMF_adaptiveBitLoop Bamp (maxUpTo m) L mkQ post
        hm_max hL hmkQ hpost O u hLen_mk
      let stepPMF : List Bool → PMF Bool := fun bs =>
        (Bamp.classicalOutputPMF O (mkQ (u, bs))).map (fun l => l.headD false)
      let Good : ℕ → List Bool → Prop := fun k bs =>
        bs.length = k ∧ ∃ xStar : Fin M → Bool,
          bs.map (!·) <+: List.ofFn xStar ∧
          slidingNoThreshold M k ≤ owfOutputProb O F lam (List.ofFn xStar) y
      classical
      have hgood_prob : ∀ k ≤ M,
          ENNReal.ofReal (1 - (k : ℝ) * δ) ≤
            ∑' bs, iteratedBitPMF stepPMF k bs * (if Good k bs then 1 else 0) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [tsum_iteratedBitPMF_mul]
          have hg0 : Good 0 [] := by
            refine ⟨rfl, x₀, List.nil_prefix, ?_⟩
            have hgap := slidingYesThreshold_sub_noThreshold hM1 0
            have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
            have hpos : (0 : ℝ) < 1 / (4 * (M : ℝ)) := by positivity
            linarith
          simp [hg0]
        | succ k ih =>
          intro hkM
          rw [tsum_iteratedBitPMF_mul stepPMF _ (k + 1)]
          have hstep_good : ∀ bs : List Bool, Good k bs →
              ENNReal.ofReal (1 - δ) ≤
                ∑' b : Bool, stepPMF bs b * (if Good (k + 1) (bs ++ [b]) then 1 else 0) := by
            intro bs ⟨hbslen, xStar, hpreStar, hprobStar⟩
            let curr := bs.map (!·)
            let q₀ : PreimageInstance := (lam, curr ++ [false], y)
            have hcurr_len : curr.length = k := by simp [curr, hbslen]
            have hq₀_eq : mkQ (u, bs) = encPreimageInstance q₀ := by
              simp only [mkQ, hdec_u, q₀, curr]
            have hq₀_len : lam ≤ (encPreimageInstance q₀).length := fst_le_length_encPreimage' q₀
            have hδ_bound :
                Real.exp (-(18 * ((encPreimageInstance q₀).length + 1) : ℝ) / 18) ≤ δ := by
              dsimp only [δ]
              apply Real.exp_le_exp.mpr
              have : (lam : ℝ) ≤ (encPreimageInstance q₀).length := by exact_mod_cast hq₀_len
              linarith
            have hstep_true : stepPMF bs true =
                ENNReal.ofReal (Bamp.classicalAcceptProb O (encPreimageInstance q₀)) := by
              dsimp only [stepPMF]
              rw [hq₀_eq, QPTAlgorithm.classicalAcceptProb_eq,
                Bamp.acceptProb_eq_outputPMF_headD O _ (ket fun _ => false) (norm_ket _),
                ← QPTAlgorithm.classicalOutputPMF_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
            have hstep_false : stepPMF bs false =
                ENNReal.ofReal (1 - Bamp.classicalAcceptProb O (encPreimageInstance q₀)) := by
              have hsum1 : stepPMF bs true + stepPMF bs false = 1 := by
                have := (stepPMF bs).tsum_coe
                rw [tsum_fintype, Fintype.sum_bool] at this
                exact this
              have h0 : 0 ≤ Bamp.classicalAcceptProb O (encPreimageInstance q₀) := by
                rw [QPTAlgorithm.classicalAcceptProb_eq]
                exact Bamp.acceptProb_nonneg O _ _
              have hsub : stepPMF bs false = 1 - stepPMF bs true :=
                ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) (by rwa [add_comm])
              rw [hsub, hstep_true, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ h0]
            have htrue_good : q₀ ∈ (slidingPreimageLanguage O m ℓ F).yes →
                Good (k + 1) (bs ++ [true]) := by
              intro hqyes
              rw [mem_slidingPreimageLanguage_yes] at hqyes
              rcases hqyes with ⟨_, _, _, x₁, hpre₁, hprob₁⟩
              refine ⟨by simp [hbslen], x₁, ?_, ?_⟩
              · simpa [curr] using hpre₁
              · have hlenq : q₀.2.1.length = k + 1 := by simp [q₀, hcurr_len]
                rw [hlenq] at hprob₁
                have hgap := slidingYesThreshold_sub_noThreshold hM1 (k + 1)
                have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
                have : (0 : ℝ) < 1 / (4 * (M : ℝ)) := by positivity
                linarith
            have hfalse_good : q₀ ∉ (slidingPreimageLanguage O m ℓ F).yes →
                Good (k + 1) (bs ++ [false]) := by
              intro hqnyes
              have hnot_f : ¬ (curr ++ [false] <+: List.ofFn xStar) := by
                intro hpref
                apply hqnyes
                rw [mem_slidingPreimageLanguage_yes]
                refine ⟨hM1, by simp [q₀, hcurr_len]; omega, hylen, xStar, hpref, ?_⟩
                have hlenq : q₀.2.1.length = k + 1 := by simp [q₀, hcurr_len]
                rw [hlenq, ← slidingNoThreshold_eq_yesThreshold_succ]
                exact hprobStar
              have hpre_t : curr ++ [true] <+: List.ofFn xStar := by
                rcases prefix_snoc_either hpreStar (by simp [hbslen]; omega) with hf | ht
                · exact (hnot_f hf).elim
                · exact ht
              refine ⟨by simp [hbslen], xStar, by simpa [curr] using hpre_t, ?_⟩
              rw [slidingNoThreshold_eq_yesThreshold_succ] at hprobStar
              have hgap := slidingYesThreshold_sub_noThreshold hM1 (k + 1)
              have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
              have : (0 : ℝ) < 1 / (4 * (M : ℝ)) := by positivity
              linarith
            rw [tsum_fintype, Fintype.sum_bool]
            by_cases hqyes : q₀ ∈ (slidingPreimageLanguage O m ℓ F).yes
            · have hg := htrue_good hqyes
              rw [ite_eq_left hg, mul_one]
              have hacc := amplifyBQP_yes B (fun N => 18 * (N + 1)) (by fun_prop) O
                (encPreimageInstance q₀) ((hB q₀).1 hqyes)
              have hle_sum : stepPMF bs true ≤
                  stepPMF bs true + stepPMF bs false *
                    (if Good (k + 1) (bs ++ [false]) then 1 else 0) := le_self_add
              refine le_trans ?_ hle_sum
              rw [hstep_true]
              apply ENNReal.ofReal_le_ofReal
              have hcast : ((18 * ((encPreimageInstance q₀).length + 1) : ℕ) : ℝ) =
                  18 * ((encPreimageInstance q₀).length + 1 : ℝ) := by push_cast; ring
              rw [hcast] at hacc
              linarith
            · by_cases hqno : q₀ ∈ (slidingPreimageLanguage O m ℓ F).no
              · have hg := hfalse_good hqyes
                rw [ite_eq_left hg, mul_one]
                have hacc := amplifyBQP_no B (fun N => 18 * (N + 1)) (by fun_prop) O
                  (encPreimageInstance q₀) ((hB q₀).2 hqno)
                have hle_sum : stepPMF bs false ≤
                    stepPMF bs true * (if Good (k + 1) (bs ++ [true]) then 1 else 0) +
                      stepPMF bs false := le_add_self
                refine le_trans ?_ hle_sum
                rw [hstep_false]
                apply ENNReal.ofReal_le_ofReal
                have hcast : ((18 * ((encPreimageInstance q₀).length + 1) : ℕ) : ℝ) =
                    18 * ((encPreimageInstance q₀).length + 1 : ℝ) := by push_cast; ring
                rw [hcast] at hacc
                linarith
              · have hg_f := hfalse_good hqyes
                have hg_t : Good (k + 1) (bs ++ [true]) := by
                  have hnotno : ¬ (∀ x : Fin M → Bool,
                      ¬ (curr ++ [false] <+: List.ofFn x) ∨
                        owfOutputProb O F lam (List.ofFn x) y ≤
                          slidingNoThreshold M (k + 1)) := by
                    intro hall
                    apply hqno
                    rw [mem_slidingPreimageLanguage_no]
                    refine ⟨hM1, by simp [q₀, hcurr_len]; omega, hylen, ?_⟩
                    have hlenq : q₀.2.1.length = k + 1 := by simp [q₀, hcurr_len]
                    simpa [q₀, hlenq] using hall
                  push Not at hnotno
                  rcases hnotno with ⟨x₁, hpre₁, hprob₁⟩
                  exact ⟨by simp [hbslen], x₁, by simpa [curr] using hpre₁, hprob₁.le⟩
                rw [ite_eq_left hg_t, ite_eq_left hg_f, mul_one, mul_one]
                have hsum1 : stepPMF bs true + stepPMF bs false = 1 := by
                  have := (stepPMF bs).tsum_coe
                  rw [tsum_fintype, Fintype.sum_bool] at this
                  exact this
                rw [hsum1, ← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (by linarith)
          have hlower : ∑' bs, iteratedBitPMF stepPMF k bs *
                (if Good k bs then ENNReal.ofReal (1 - δ) else 0) ≤
              ∑' bs, iteratedBitPMF stepPMF k bs *
                ∑' b, stepPMF bs b * (if Good (k + 1) (bs ++ [b]) then 1 else 0) := by
            refine tsum_le_tsum fun bs => ?_
            by_cases hg : Good k bs
            · rw [ite_eq_left hg]
              exact mul_le_mul' le_rfl (hstep_good bs hg)
            · rw [ite_eq_right hg, mul_zero]; exact zero_le
          have hfact : ∑' bs, iteratedBitPMF stepPMF k bs *
                (if Good k bs then ENNReal.ofReal (1 - δ) else 0) =
              (∑' bs, iteratedBitPMF stepPMF k bs * (if Good k bs then 1 else 0)) *
                ENNReal.ofReal (1 - δ) := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun bs => ?_
            by_cases hg : Good k bs <;> simp [hg]
          rw [hfact] at hlower
          refine le_trans ?_ hlower
          have hih := ih (Nat.le_of_succ_le hkM)
          have hmul_le : ENNReal.ofReal (1 - (k : ℝ) * δ) * ENNReal.ofReal (1 - δ) ≤
              (∑' bs, iteratedBitPMF stepPMF k bs * (if Good k bs then 1 else 0)) *
                ENNReal.ofReal (1 - δ) :=
            mul_le_mul' hih le_rfl
          refine le_trans ?_ hmul_le
          by_cases hneg : 1 - ((k + 1 : ℕ) : ℝ) * δ ≤ 0
          · rw [ENNReal.ofReal_eq_zero.mpr hneg]; exact zero_le
          · push Not at hneg
            have h1 : 0 ≤ 1 - (k : ℝ) * δ := by push_cast at hneg; nlinarith
            rw [← ENNReal.ofReal_mul h1]
            apply ENNReal.ofReal_le_ofReal
            have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            push_cast
            nlinarith [mul_nonneg (mul_nonneg hk_nn hδ_nn) hδ_nn]
      have hbind_eq :
          ((A.classicalOutputPMF O u).bind fun x' =>
            (evalOWF O F lam x').map fun y' => decide (y' = y)) true =
          ∑' x', A.classicalOutputPMF O u x' * evalOWF O F lam x' y := by
        rw [PMF.bind_apply]
        refine tsum_congr fun x' => ?_
        congr 1
        rw [PMF.map_apply, tsum_eq_single y]
        · simp
        · intro y' hy'; simp [hy']
      rw [hbind_eq, hA_pmf]
      have hmap_bind : ∑' x',
            ((iteratedBitPMF stepPMF (maxUpTo m u.length)).map fun bs => post (u, bs)) x' *
              evalOWF O F lam x' y =
          ∑' bs, iteratedBitPMF stepPMF (maxUpTo m u.length) bs *
            evalOWF O F lam (post (u, bs)) y := by
        simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        refine tsum_congr fun bs => ?_
        rw [tsum_eq_single (post (u, bs))]
        · simp
        · intro x' hx'; simp [hx']
      rw [hmap_bind]
      have hpost_eq : ∀ bs : List Bool, post (u, bs) = (bs.take M).map (!·) := fun bs => by
        simp only [post, hdec_u, M, List.map_take]
      simp_rw [hpost_eq]
      rw [tsum_iteratedBitPMF_take_ge stepPMF (fun bs => evalOWF O F lam (bs.map (!·)) y) hM_le_R]
      have hge_ind : ∀ bs : List Bool, Good M bs →
          ENNReal.ofReal (3 / 8 : ℝ) ≤ evalOWF O F lam (bs.map (!·)) y := by
        rintro bs ⟨hlen, xStar, hpreStar, hprobStar⟩
        have heq_x : bs.map (!·) = List.ofFn xStar := by
          have h1 := List.prefix_iff_eq_take.mp hpreStar
          have hlen_eq : (bs.map (!·)).length = (List.ofFn xStar).length := by simp [hlen]
          rw [h1, hlen_eq, List.take_length]
        rw [heq_x, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← owfOutputProb_eq]
        exact ENNReal.ofReal_le_ofReal ((three_eighths_le_slidingNoThreshold hM1).trans hprobStar)
      have hstep1 : (∑' bs, iteratedBitPMF stepPMF M bs * (if Good M bs then 1 else 0)) *
            ENNReal.ofReal (3 / 8 : ℝ) ≤
          ∑' bs, iteratedBitPMF stepPMF M bs * evalOWF O F lam (bs.map (!·)) y := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun bs => ?_
        by_cases hg : Good M bs
        · rw [ite_eq_left hg, mul_one]
          exact mul_le_mul' le_rfl (hge_ind bs hg)
        · rw [ite_eq_right hg, mul_zero, zero_mul]; exact zero_le
      refine le_trans ?_ hstep1
      rw [ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul' ((ENNReal.ofReal_le_ofReal (by linarith)).trans (hgood_prob M le_rfl))
        le_rfl
    rw [owfInversionProb_eq]
    have hlow_enn : ENNReal.ofReal (9 / 128 : ℝ) ≤
        ((Cslib.Probability.PMF.uniformOfFintype (Fin M → Bool)).bind fun x =>
          (evalOWF O F lam (List.ofFn x)).bind fun y =>
            (A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
              (evalOWF O F lam x').map fun y' => decide (y' = y)) true := by
      rw [PMF.bind_apply, tsum_fintype]
      have hterm_K : ∀ x ∈ K,
          ENNReal.ofReal ((1 / 2 : ℝ) * ((3 / 4 : ℝ) * (3 / 8 : ℝ))) ≤
            ((evalOWF O F lam (List.ofFn x)).bind fun y =>
              (A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
                (evalOWF O F lam x').map fun y' => decide (y' = y)) true := by
        intro x hxK
        obtain ⟨yx, hyx⟩ := hKgood x hxK
        rw [PMF.bind_apply]
        have hsingle : evalOWF O F lam (List.ofFn x) (List.ofFn yx) *
              ((A.classicalOutputPMF O (encPair encUnary encBits (lam, List.ofFn yx))).bind
                fun x' => (evalOWF O F lam x').map fun y' => decide (y' = List.ofFn yx)) true ≤
            ∑' y, evalOWF O F lam (List.ofFn x) y *
              ((A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
                (evalOWF O F lam x').map fun y' => decide (y' = y)) true :=
          le_tsum
            (fun y => evalOWF O F lam (List.ofFn x) y *
              ((A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
                (evalOWF O F lam x').map fun y' => decide (y' = y)) true)
            (List.ofFn yx)
        refine le_trans ?_ hsingle
        rw [ENNReal.ofReal_mul (by norm_num)]
        refine mul_le_mul' ?_ ?_
        · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← owfOutputProb_eq]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · refine hgood_inv (List.ofFn yx) (by simp) ⟨x, ?_⟩
          rw [slidingYesThreshold_eq]
          have : ((2 * 0 + 1 : ℕ) : ℝ) / (8 * (M : ℝ)) = 1 / (8 * (M : ℝ)) := by norm_num
          rw [this]
          linarith
      have hcard_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ M ≤ (K.card : ℝ) := by
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
        nlinarith
      have hunif : ∀ x : Fin M → Bool,
          Cslib.Probability.PMF.uniformOfFintype (Fin M → Bool) x =
            ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹) := fun x => by
        rw [Cslib.Probability.PMF.uniformOfFintype_apply]
        have hcard : (Fintype.card (Fin M → Bool) : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ M) := by
          simp [Fintype.card_bool,
            ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hcard, ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
      calc ENNReal.ofReal (9 / 128 : ℝ)
          = ENNReal.ofReal ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((3 / 4 : ℝ) * (3 / 8 : ℝ)))) := by
              congr 1; norm_num
        _ ≤ ENNReal.ofReal (((K.card : ℝ) * ((2 : ℝ) ^ M)⁻¹) *
              ((1 / 2 : ℝ) * ((3 / 4 : ℝ) * (3 / 8 : ℝ)))) := by
              apply ENNReal.ofReal_le_ofReal
              have hratio : (1 / 2 : ℝ) ≤ (K.card : ℝ) * ((2 : ℝ) ^ M)⁻¹ := by
                rw [le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
                exact hcard_ge
              nlinarith
        _ = ∑ _x ∈ K, ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹) *
              ENNReal.ofReal ((1 / 2 : ℝ) * ((3 / 4 : ℝ) * (3 / 8 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 1; ring
        _ ≤ ∑ x ∈ K, Cslib.Probability.PMF.uniformOfFintype (Fin M → Bool) x *
              ((evalOWF O F lam (List.ofFn x)).bind fun y =>
                (A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
                  (evalOWF O F lam x').map fun y' => decide (y' = y)) true :=
              Finset.sum_le_sum fun x hx => by
                rw [hunif x]
                exact mul_le_mul' le_rfl (hterm_K x hx)
        _ ≤ ∑ x : Fin M → Bool, Cslib.Probability.PMF.uniformOfFintype (Fin M → Bool) x *
              ((evalOWF O F lam (List.ofFn x)).bind fun y =>
                (A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
                  (evalOWF O F lam x').map fun y' => decide (y' = y)) true :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    have hne_top : ((Cslib.Probability.PMF.uniformOfFintype (Fin M → Bool)).bind fun x =>
          (evalOWF O F lam (List.ofFn x)).bind fun y =>
            (A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
              (evalOWF O F lam x').map fun y' => decide (y' = y)) true ≠ ⊤ :=
      PMF.apply_ne_top _ _
    have hreal : (9 / 128 : ℝ) ≤
        (((Cslib.Probability.PMF.uniformOfFintype (Fin M → Bool)).bind fun x =>
          (evalOWF O F lam (List.ofFn x)).bind fun y =>
            (A.classicalOutputPMF O (encPair encUnary encBits (lam, y))).bind fun x' =>
              (evalOWF O F lam x').map fun y' => decide (y' = y)) true).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hlow_enn
    exact le_trans hreal (Real.le_coe_toNNReal _)
  have hlt_ev := negligible_eventually_le_inv_pow hA_sec 1
  have hcontra : ∀ᶠ lam : ℕ in Filter.atTop, False := by
    filter_upwards [hinv_ge, hlt_ev, Filter.eventually_ge_atTop 20] with lam hge hle h20
    have h20R : (20 : ℝ) ≤ lam := by exact_mod_cast h20
    have hinv : 1 / (lam : ℝ) ^ 1 ≤ 1 / 20 := by
      rw [pow_one, one_div, one_div]
      exact inv_anti₀ (by norm_num) h20R
    linarith
  obtain ⟨lam, hfalse⟩ := hcontra.exists
  exact hfalse

/-! ### Proposition `pro:owf`: PD-OWFs imply `PromiseBQP ≠ PromiseQMA` (`main.tex:369-372`) -/

/-- **Proposition `pro:owf` (relativized, `main.tex:369-372`)**: if a quantum pseudo-deterministic
one-way function exists relative to quantum oracle `O`, then `PromiseBQP^O ≠ PromiseQMA^O` (on
binary promise problems `PromiseProblem (List Bool)`). -/
theorem promiseBQPOracle_ne_promiseQMAOracle_of_existsPDOWF (O : QuantumOracle)
    (h : ExistsPDOWF O) :
    PromiseBQPOracle O encBits ≠ PromiseQMAOracle O encBits := by
  rw [existsPDOWF_iff] at h
  rcases h with ⟨m, ℓ, μ, F, hF⟩
  intro heq
  let Q := slidingPreimageLanguage O m ℓ F
  have hqma : pushforwardPromise encPreimageInstance Q ∈ PromiseQMAOracle O encBits :=
    (pushforwardPromise_mem_promiseQMAOracle_iff O encPreimageInstance Q).mpr
      (slidingPreimageLanguage_mem_promiseQMA O m ℓ F hF.polyTime_m)
  rw [← heq] at hqma
  have hbqp : Q ∈ PromiseBQPOracle O encPreimageInstance :=
    (pushforwardPromise_mem_promiseBQPOracle_iff O encPreimageInstance Q).mp hqma
  exact slidingPreimageLanguage_not_mem_promiseBQP O m ℓ μ F hF hbqp

/-- **Proposition `pro:owf` (unrelativized, `main.tex:369-372`)**: if a quantum
pseudo-deterministic one-way function exists, then `PromiseBQP ≠ PromiseQMA`. -/
theorem promiseBQP_ne_promiseQMA_of_existsPDOWF (h : ExistsPDOWF trivialOracle) :
    PromiseBQP encBits ≠ PromiseQMA encBits :=
  promiseBQPOracle_ne_promiseQMAOracle_of_existsPDOWF trivialOracle h

end Papers.arxiv_2402_13324
