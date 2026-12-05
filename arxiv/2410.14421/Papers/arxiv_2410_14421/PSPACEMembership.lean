module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.PSPACEInstance
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.ShortWords

/-!
# PSPACE Membership for Monotone Binary EF1-Restoration

This file proves via Savitch's theorem (`Cslib.Reachability.exists_polyBounded_space_savitch`)
that both variants of `EF1-Restoration` for explicitly represented monotone binary valuations
belong to `PSPACE encMonotoneBinaryInstance`:

* `ef1RestorationLang_mem_PSPACE` (Problem 3.4: transfers only, pointwise envy-monotonicity).
* `ef1RestorationExchangeLang_mem_PSPACE` (Section 5: transfers and exchanges, near-EF1).
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Complexity
open Cslib.BitString
open _root_.Turing.MultiTapeTM

namespace MonotoneBinaryInstance

/-! ### Polynomial-Time Certificates for the Checkers -/

private theorem range_nat_polyTime {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encNat) := by
  have h1 : ComputableInPolyTime (fun x => (List.range (f x)).map id) encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hf)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary))
  simpa only [List.map_id] using h1

private theorem checkValidOwner_polyTime :
    ComputableInPolyTime (fun p : MonotoneBinaryInstance × List ℕ =>
      p.1.checkValidOwner p.2) (encPair encMonotoneBinaryInstance (encList encNat)) encBool := by
  simp_rw [checkValidOwner_eq]
  have hlen1 : ComputableInPolyTime (fun p : MonotoneBinaryInstance × List ℕ => p.2.length)
      (encPair encMonotoneBinaryInstance (encList encNat)) encUnary := by fun_prop
  have hlen2 : ComputableInPolyTime (fun p : MonotoneBinaryInstance × List ℕ => p.1.initial.length)
      (encPair encMonotoneBinaryInstance (encList encNat)) encUnary := by fun_prop
  have hnag : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ => p.1.generators.length)
      (encPair encMonotoneBinaryInstance (encList encNat)) encUnary := by fun_prop
  have hnagB := ComputableInPolyTime.unary_to_binary.comp hnag
  have heq : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ => decide (p.2.length = p.1.initial.length))
      (encPair encMonotoneBinaryInstance (encList encNat)) encBool :=
    hlen1.decide_eq' hlen2
  have hall : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ =>
        p.2.all fun a => decide (a < p.1.generators.length))
      (encPair encMonotoneBinaryInstance (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.snd _ encNat)
      (hnagB.comp (ComputableInPolyTime.fst _ encNat))
  exact heq.bool_and' hall

private theorem checkValBundle_polyTime :
    ComputableInPolyTime (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ × ℕ =>
      q.1.1.checkValBundle q.1.2 q.2.1 q.2.2)
      (encPair (encPair encMonotoneBinaryInstance (encList encNat)) (encPair encNat encNat))
      encBool := by
  let encQ := encPair (encPair encMonotoneBinaryInstance (encList encNat)) (encPair encNat encNat)
  have hgens : ComputableInPolyTime
      (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ × ℕ => q.1.1.generators.getD q.2.1 [])
      encQ (encList (encList encNat)) :=
    ComputableInPolyTime.listGetD_binary [] (by fun_prop) (by fun_prop)
  simp_rw [checkValBundle_eq]
  refine ComputableInPolyTime.anyWithInput hgens ?_
  have hne : ComputableInPolyTime
      (fun p : ((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × List ℕ => !p.2.isEmpty)
      (encPair encQ (encList encNat)) encBool := by fun_prop
  have hall : ComputableInPolyTime
      (fun p : ((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × List ℕ =>
        p.2.all fun g => decide (g < p.1.1.2.length) && decide (p.1.1.2.getD g 0 = p.1.2.2))
      (encPair encQ (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hg : ComputableInPolyTime
        (fun r : (((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × List ℕ) × ℕ => r.2)
        (encPair (encPair encQ (encList encNat)) encNat) encNat := by fun_prop
    have hown : ComputableInPolyTime
        (fun r : (((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × List ℕ) × ℕ => r.1.1.1.2)
        (encPair (encPair encQ (encList encNat)) encNat) (encList encNat) := by fun_prop
    have hlenB : ComputableInPolyTime
        (fun r : (((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × List ℕ) × ℕ => r.1.1.1.2.length)
        (encPair (encPair encQ (encList encNat)) encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hown)
    have hget : ComputableInPolyTime
        (fun r : (((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × List ℕ) × ℕ =>
          r.1.1.1.2.getD r.2 0)
        (encPair (encPair encQ (encList encNat)) encNat) encNat :=
      ComputableInPolyTime.listGetD_binary 0 hown hg
    have hj : ComputableInPolyTime
        (fun r : (((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × List ℕ) × ℕ => r.1.1.2.2)
        (encPair (encPair encQ (encList encNat)) encNat) encNat := by fun_prop
    exact (ComputableInPolyTime.binary_lt' hg hlenB).bool_and' (hget.decide_eq' hj)
  exact hne.bool_and' hall

private theorem checkValBundleWithout_polyTime :
    ComputableInPolyTime (fun q : ((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ =>
      q.1.1.1.checkValBundleWithout q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair encMonotoneBinaryInstance (encList encNat))
        (encPair encNat encNat)) encNat) encBool := by
  let encQ := encPair (encPair (encPair encMonotoneBinaryInstance (encList encNat))
    (encPair encNat encNat)) encNat
  have hgens : ComputableInPolyTime
      (fun q : ((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ =>
        q.1.1.1.generators.getD q.1.2.1 [])
      encQ (encList (encList encNat)) :=
    ComputableInPolyTime.listGetD_binary [] (by fun_prop) (by fun_prop)
  simp_rw [checkValBundleWithout_eq]
  refine ComputableInPolyTime.anyWithInput hgens ?_
  have hne : ComputableInPolyTime
      (fun p : (((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ) × List ℕ => !p.2.isEmpty)
      (encPair encQ (encList encNat)) encBool := by fun_prop
  have hall : ComputableInPolyTime
      (fun p : (((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ) × List ℕ =>
        p.2.all fun g =>
          decide (g ≠ p.1.2) && decide (g < p.1.1.1.2.length) &&
            decide (p.1.1.1.2.getD g 0 = p.1.1.2.2))
      (encPair encQ (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hg : ComputableInPolyTime
        (fun r : ((((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ) × List ℕ) × ℕ => r.2)
        (encPair (encPair encQ (encList encNat)) encNat) encNat := by fun_prop
    have hx : ComputableInPolyTime
        (fun r : ((((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ) × List ℕ) × ℕ => r.1.1.2)
        (encPair (encPair encQ (encList encNat)) encNat) encNat := by fun_prop
    have hown : ComputableInPolyTime
        (fun r : ((((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
          r.1.1.1.1.2)
        (encPair (encPair encQ (encList encNat)) encNat) (encList encNat) := by fun_prop
    have hlenB : ComputableInPolyTime
        (fun r : ((((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
          r.1.1.1.1.2.length)
        (encPair (encPair encQ (encList encNat)) encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hown)
    have hget : ComputableInPolyTime
        (fun r : ((((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
          r.1.1.1.1.2.getD r.2 0)
        (encPair (encPair encQ (encList encNat)) encNat) encNat :=
      ComputableInPolyTime.listGetD_binary 0 hown hg
    have hj : ComputableInPolyTime
        (fun r : ((((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
          r.1.1.1.2.2)
        (encPair (encPair encQ (encList encNat)) encNat) encNat := by fun_prop
    exact ((ComputableInPolyTime.decide_ne hg hx).bool_and'
      (ComputableInPolyTime.binary_lt' hg hlenB)).bool_and' (hget.decide_eq' hj)
  exact hne.bool_and' hall

private theorem checkValMinusBest_polyTime :
    ComputableInPolyTime (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ × ℕ =>
      q.1.1.checkValMinusBest q.1.2 q.2.1 q.2.2)
      (encPair (encPair encMonotoneBinaryInstance (encList encNat)) (encPair encNat encNat))
      encBool := by
  let encQ := encPair (encPair encMonotoneBinaryInstance (encList encNat)) (encPair encNat encNat)
  have hrange : ComputableInPolyTime
      (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ × ℕ => List.range q.1.2.length)
      encQ (encList encNat) :=
    range_nat_polyTime (by fun_prop)
  simp_rw [checkValMinusBest_eq]
  have h1 : ComputableInPolyTime
      (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ × ℕ =>
        (List.range q.1.2.length).any fun x => decide (q.1.2.getD x 0 = q.2.2))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hrange ?_
    have hget : ComputableInPolyTime
        (fun r : ((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ => r.1.1.2.getD r.2 0)
        (encPair encQ encNat) encNat :=
      ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    exact hget.decide_eq' (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ × ℕ =>
        (List.range q.1.2.length).all fun x =>
          !(decide (q.1.2.getD x 0 = q.2.2)) ||
            q.1.1.checkValBundleWithout q.1.2 q.2.1 q.2.2 x)
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hget : ComputableInPolyTime
        (fun r : ((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ => r.1.1.2.getD r.2 0)
        (encPair encQ encNat) encNat :=
      ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    have hne : ComputableInPolyTime
        (fun r : ((MonotoneBinaryInstance × List ℕ) × ℕ × ℕ) × ℕ =>
          !(decide (r.1.1.2.getD r.2 0 = r.1.2.2)))
        (encPair encQ encNat) encBool :=
      ComputableInPolyTime.bool_not.comp (hget.decide_eq' (by fun_prop))
    exact hne.bool_or' checkValBundleWithout_polyTime
  exact h1.bool_and' h2

private theorem checkEF1Envies_polyTime :
    ComputableInPolyTime (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ × ℕ =>
      q.1.1.checkEF1Envies q.1.2 q.2.1 q.2.2)
      (encPair (encPair encMonotoneBinaryInstance (encList encNat)) (encPair encNat encNat))
      encBool := by
  let encQ := encPair (encPair encMonotoneBinaryInstance (encList encNat)) (encPair encNat encNat)
  simp_rw [checkEF1Envies_eq]
  have hmap : ComputableInPolyTime
      (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ × ℕ => (q.1, (q.2.1, q.2.1)))
      encQ encQ := by fun_prop
  have hself : ComputableInPolyTime
      (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ × ℕ =>
        q.1.1.checkValBundle q.1.2 q.2.1 q.2.1) encQ encBool :=
    checkValBundle_polyTime.comp hmap
  exact (ComputableInPolyTime.bool_not.comp hself).bool_and' checkValMinusBest_polyTime

private theorem checkIsEF1_polyTime :
    ComputableInPolyTime (fun p : MonotoneBinaryInstance × List ℕ => p.1.checkIsEF1 p.2)
      (encPair encMonotoneBinaryInstance (encList encNat)) encBool := by
  let encP := encPair encMonotoneBinaryInstance (encList encNat)
  have hrange : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ => List.range p.1.generators.length)
      encP (encList encNat) :=
    range_nat_polyTime (by fun_prop)
  simp_rw [checkIsEF1_eq]
  refine ComputableInPolyTime.allWithInput hrange ?_
  have hrange2 : ComputableInPolyTime
      (fun q : (MonotoneBinaryInstance × List ℕ) × ℕ => List.range q.1.1.generators.length)
      (encPair encP encNat) (encList encNat) :=
    range_nat_polyTime (by fun_prop)
  refine ComputableInPolyTime.allWithInput hrange2 ?_
  have hmap : ComputableInPolyTime
      (fun r : ((MonotoneBinaryInstance × List ℕ) × ℕ) × ℕ => (r.1.1, (r.1.2, r.2)))
      (encPair (encPair encP encNat) encNat) (encPair encP (encPair encNat encNat)) := by fun_prop
  exact ComputableInPolyTime.bool_not.comp (checkEF1Envies_polyTime.comp hmap)

private theorem checkIsNearEF1_polyTime :
    ComputableInPolyTime (fun p : (MonotoneBinaryInstance × List ℕ) × ℕ =>
      p.1.1.checkIsNearEF1 p.1.2 p.2)
      (encPair (encPair encMonotoneBinaryInstance (encList encNat)) encNat) encBool := by
  let encP := encPair (encPair encMonotoneBinaryInstance (encList encNat)) encNat
  have hrange : ComputableInPolyTime
      (fun p : (MonotoneBinaryInstance × List ℕ) × ℕ => List.range p.1.1.generators.length)
      encP (encList encNat) :=
    range_nat_polyTime (by fun_prop)
  simp_rw [checkIsNearEF1_eq]
  refine ComputableInPolyTime.allWithInput hrange ?_
  have heq : ComputableInPolyTime
      (fun q : ((MonotoneBinaryInstance × List ℕ) × ℕ) × ℕ => decide (q.2 = q.1.2))
      (encPair encP encNat) encBool :=
    (ComputableInPolyTime.snd encP encNat).decide_eq' (by fun_prop)
  have hall : ComputableInPolyTime
      (fun q : ((MonotoneBinaryInstance × List ℕ) × ℕ) × ℕ =>
        (List.range q.1.1.1.generators.length).all fun j =>
          !(q.1.1.1.checkEF1Envies q.1.1.2 q.2 j))
      (encPair encP encNat) encBool := by
    have hrange2 : ComputableInPolyTime
        (fun q : ((MonotoneBinaryInstance × List ℕ) × ℕ) × ℕ =>
          List.range q.1.1.1.generators.length)
        (encPair encP encNat) (encList encNat) :=
      range_nat_polyTime (by fun_prop)
    refine ComputableInPolyTime.allWithInput hrange2 ?_
    have hmap : ComputableInPolyTime
        (fun r : (((MonotoneBinaryInstance × List ℕ) × ℕ) × ℕ) × ℕ => (r.1.1.1, (r.1.2, r.2)))
        (encPair (encPair encP encNat) encNat)
        (encPair (encPair encMonotoneBinaryInstance (encList encNat)) (encPair encNat encNat)) := by
      fun_prop
    exact ComputableInPolyTime.bool_not.comp (checkEF1Envies_polyTime.comp hmap)
  exact heq.bool_or' hall

private theorem checkEnvyMono_polyTime :
    ComputableInPolyTime (fun p : (MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ =>
      p.1.1.checkEnvyMono p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat)))
        encNat) encBool := by
  let encP := encPair
    (encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))) encNat
  let encV := encPair (encPair encMonotoneBinaryInstance (encList encNat)) (encPair encNat encNat)
  have hrange : ComputableInPolyTime
      (fun p : (MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ =>
        List.range p.1.1.generators.length)
      encP (encList encNat) :=
    range_nat_polyTime (by fun_prop)
  simp_rw [checkEnvyMono_eq]
  refine ComputableInPolyTime.allWithInput hrange ?_
  have heq : ComputableInPolyTime
      (fun q : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ => decide (q.2 = q.1.2))
      (encPair encP encNat) encBool :=
    (ComputableInPolyTime.snd encP encNat).decide_eq' (by fun_prop)
  have hpair : ComputableInPolyTime
      (fun q : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ =>
        q.1.1.1.checkEnvyLePair q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair encP encNat) encBool := by
    let f4 : Bool × Bool × Bool × Bool → Bool :=
      fun t => decide (t.2.2.1.toNat + t.2.1.toNat ≤ t.1.toNat + t.2.2.2.toNat)
    have hf4 : ComputableInPolyTime f4
        (encPair encBool (encPair encBool (encPair encBool encBool))) encBool :=
      ComputableInPolyTime.of_finite f4
    have hm1 : ComputableInPolyTime
        (fun q : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ =>
          ((q.1.1.1, q.1.1.2.1), (q.1.2, q.2))) (encPair encP encNat) encV := by fun_prop
    have hm2 : ComputableInPolyTime
        (fun q : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ =>
          ((q.1.1.1, q.1.1.2.1), (q.1.2, q.1.2))) (encPair encP encNat) encV := by fun_prop
    have hm3 : ComputableInPolyTime
        (fun q : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ =>
          ((q.1.1.1, q.1.1.2.2), (q.1.2, q.2))) (encPair encP encNat) encV := by fun_prop
    have hm4 : ComputableInPolyTime
        (fun q : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ =>
          ((q.1.1.1, q.1.1.2.2), (q.1.2, q.1.2))) (encPair encP encNat) encV := by fun_prop
    exact hf4.comp
      ((checkValMinusBest_polyTime.comp hm1).prod
        ((checkValBundle_polyTime.comp hm2).prod
          ((checkValMinusBest_polyTime.comp hm3).prod
            (checkValBundle_polyTime.comp hm4))))
  exact heq.bool_or' hpair

private theorem checkSingleTransfer_polyTime :
    ComputableInPolyTime (fun p : MonotoneBinaryInstance × List ℕ × List ℕ =>
      p.1.checkSingleTransfer p.2.1 p.2.2)
      (encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))) encBool := by
  let encP := encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))
  simp_rw [checkSingleTransfer_eq]
  have hm1 : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => (p.1, p.2.1))
      encP (encPair encMonotoneBinaryInstance (encList encNat)) := by fun_prop
  have hm2 : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => (p.1, p.2.2))
      encP (encPair encMonotoneBinaryInstance (encList encNat)) := by fun_prop
  have hv1 := checkValidOwner_polyTime.comp hm1
  have hv2 := checkValidOwner_polyTime.comp hm2
  have hrange : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => List.range p.1.initial.length)
      encP (encList encNat) := range_nat_polyTime (by fun_prop)
  have hcnt : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ =>
        (List.range p.1.initial.length).countP fun g => decide (p.2.1.getD g 0 ≠ p.2.2.getD g 0))
      encP encUnary := by
    refine ComputableInPolyTime.countPWithInput hrange ?_
    have h1 : ComputableInPolyTime
        (fun q : (MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ => q.1.2.1.getD q.2 0)
        (encPair encP encNat) encNat :=
      ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun q : (MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ => q.1.2.2.getD q.2 0)
        (encPair encP encNat) encNat :=
      ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.decide_ne h1 h2
  exact (hv1.bool_and' hv2).bool_and' (hcnt.decide_eq' (.const 1))

private theorem checkSingleExchange_polyTime :
    ComputableInPolyTime (fun p : MonotoneBinaryInstance × List ℕ × List ℕ =>
      p.1.checkSingleExchange p.2.1 p.2.2)
      (encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))) encBool := by
  let encP := encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))
  simp_rw [checkSingleExchange_eq]
  have hm1 : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => (p.1, p.2.1))
      encP (encPair encMonotoneBinaryInstance (encList encNat)) := by fun_prop
  have hm2 : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => (p.1, p.2.2))
      encP (encPair encMonotoneBinaryInstance (encList encNat)) := by fun_prop
  have hv1 := checkValidOwner_polyTime.comp hm1
  have hv2 := checkValidOwner_polyTime.comp hm2
  have hrange : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => List.range p.1.initial.length)
      encP (encList encNat) := range_nat_polyTime (by fun_prop)
  have hany : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ =>
        (List.range p.1.initial.length).any fun g1 =>
          (List.range p.1.initial.length).any fun g2 =>
            decide (p.2.1.getD g1 0 ≠ p.2.1.getD g2 0) &&
            decide (p.2.2.getD g1 0 = p.2.1.getD g2 0) &&
            decide (p.2.2.getD g2 0 = p.2.1.getD g1 0) &&
            (List.range p.1.initial.length).all fun x =>
              decide (x = g1) || decide (x = g2) || decide (p.2.2.getD x 0 = p.2.1.getD x 0))
      encP encBool := by
    refine ComputableInPolyTime.anyWithInput hrange ?_
    have hrange2 : ComputableInPolyTime
        (fun q : (MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ =>
          List.range q.1.1.initial.length)
        (encPair encP encNat) (encList encNat) := range_nat_polyTime (by fun_prop)
    refine ComputableInPolyTime.anyWithInput hrange2 ?_
    let encQ := encPair (encPair encP encNat) encNat
    have ho1g1 : ComputableInPolyTime
        (fun r : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2.1.getD r.1.2 0)
        encQ encNat := ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    have ho1g2 : ComputableInPolyTime
        (fun r : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2.1.getD r.2 0)
        encQ encNat := ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    have ho2g1 : ComputableInPolyTime
        (fun r : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2.2.getD r.1.2 0)
        encQ encNat := ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    have ho2g2 : ComputableInPolyTime
        (fun r : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2.2.getD r.2 0)
        encQ encNat := ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
    have hrange3 : ComputableInPolyTime
        (fun r : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ =>
          List.range r.1.1.1.initial.length)
        encQ (encList encNat) := range_nat_polyTime (by fun_prop)
    have hall : ComputableInPolyTime
        (fun r : ((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ =>
          (List.range r.1.1.1.initial.length).all fun x =>
            decide (x = r.1.2) || decide (x = r.2) ||
              decide (r.1.1.2.2.getD x 0 = r.1.1.2.1.getD x 0))
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput hrange3 ?_
      have hx : ComputableInPolyTime
          (fun s : (((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.2)
          (encPair encQ encNat) encNat := by fun_prop
      have hg1 : ComputableInPolyTime
          (fun s : (((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2)
          (encPair encQ encNat) encNat := by fun_prop
      have hg2 : ComputableInPolyTime
          (fun s : (((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.1.2)
          (encPair encQ encNat) encNat := by fun_prop
      have he1 := hx.decide_eq' hg1
      have he2 := hx.decide_eq' hg2
      have ho2x : ComputableInPolyTime
          (fun s : (((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
            s.1.1.1.2.2.getD s.2 0)
          (encPair encQ encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0 (by fun_prop) hx
      have ho1x : ComputableInPolyTime
          (fun s : (((MonotoneBinaryInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
            s.1.1.1.2.1.getD s.2 0)
          (encPair encQ encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0 (by fun_prop) hx
      exact (he1.bool_or' he2).bool_or' (ho2x.decide_eq' ho1x)
    exact (((ComputableInPolyTime.decide_ne ho1g1 ho1g2).bool_and'
      (ho2g1.decide_eq' ho1g2)).bool_and' (ho2g2.decide_eq' ho1g1)).bool_and' hall
  exact (hv1.bool_and' hv2).bool_and' hany

private theorem checkValidTransfer_polyTime :
    ComputableInPolyTime (fun p : MonotoneBinaryInstance × List ℕ × List ℕ =>
      p.1.checkValidTransfer p.2.1 p.2.2)
      (encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))) encBool := by
  let encP := encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))
  let encN := encPair (encPair encMonotoneBinaryInstance (encList encNat)) encNat
  simp_rw [checkValidTransfer_eq]
  have h1 := checkSingleTransfer_polyTime
  have hm2 : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => ((p.1, p.2.1), p.1.unhappy))
      encP encN := by fun_prop
  have hm3 : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => ((p.1, p.2.2), p.1.unhappy))
      encP encN := by fun_prop
  have hm4 : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => (p, p.1.unhappy))
      encP (encPair encP encNat) := by fun_prop
  exact ((h1.bool_and' (checkIsNearEF1_polyTime.comp hm2)).bool_and'
    (checkIsNearEF1_polyTime.comp hm3)).bool_and' (checkEnvyMono_polyTime.comp hm4)

private theorem checkValidOperation_polyTime :
    ComputableInPolyTime (fun p : MonotoneBinaryInstance × List ℕ × List ℕ =>
      p.1.checkValidOperation p.2.1 p.2.2)
      (encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))) encBool := by
  let encP := encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))
  let encN := encPair (encPair encMonotoneBinaryInstance (encList encNat)) encNat
  simp_rw [checkValidOperation_eq]
  have h1 := checkSingleTransfer_polyTime.bool_or' checkSingleExchange_polyTime
  have hm2 : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => ((p.1, p.2.1), p.1.unhappy))
      encP encN := by fun_prop
  have hm3 : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => ((p.1, p.2.2), p.1.unhappy))
      encP encN := by fun_prop
  exact (h1.bool_and' (checkIsNearEF1_polyTime.comp hm2)).bool_and'
    (checkIsNearEF1_polyTime.comp hm3)

private theorem checkValidInstance_polyTime :
    ComputableInPolyTime checkValidInstance encMonotoneBinaryInstance encBool := by
  change ComputableInPolyTime (fun I : MonotoneBinaryInstance => I.checkValidInstance)
    encMonotoneBinaryInstance encBool
  simp_rw [checkValidInstance_eq]
  have hu : ComputableInPolyTime (fun I : MonotoneBinaryInstance => I.unhappy)
      encMonotoneBinaryInstance encNat := by fun_prop
  have hnagB : ComputableInPolyTime (fun I : MonotoneBinaryInstance => I.generators.length)
      encMonotoneBinaryInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have h1 : ComputableInPolyTime (fun I : MonotoneBinaryInstance =>
      decide (I.unhappy < I.generators.length)) encMonotoneBinaryInstance encBool :=
    ComputableInPolyTime.binary_lt' hu hnagB
  have h2 : ComputableInPolyTime (fun I : MonotoneBinaryInstance =>
      I.generators.all fun gens =>
        gens.all fun G => !G.isEmpty && G.all fun g => decide (g < I.initial.length))
      encMonotoneBinaryInstance encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have hne : ComputableInPolyTime
        (fun p : (MonotoneBinaryInstance × List (List ℕ)) × List ℕ => !p.2.isEmpty)
        (encPair (encPair encMonotoneBinaryInstance (encList (encList encNat))) (encList encNat))
        encBool := by fun_prop
    have hall : ComputableInPolyTime
        (fun p : (MonotoneBinaryInstance × List (List ℕ)) × List ℕ =>
          p.2.all fun g => decide (g < p.1.1.initial.length))
        (encPair (encPair encMonotoneBinaryInstance (encList (encList encNat))) (encList encNat))
        encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      have hg : ComputableInPolyTime
          (fun q : ((MonotoneBinaryInstance × List (List ℕ)) × List ℕ) × ℕ => q.2)
          (encPair (encPair (encPair encMonotoneBinaryInstance (encList (encList encNat)))
            (encList encNat)) encNat) encNat := by fun_prop
      have hlenB : ComputableInPolyTime
          (fun q : ((MonotoneBinaryInstance × List (List ℕ)) × List ℕ) × ℕ =>
            q.1.1.1.initial.length)
          (encPair (encPair (encPair encMonotoneBinaryInstance (encList (encList encNat)))
            (encList encNat)) encNat) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact ComputableInPolyTime.binary_lt' hg hlenB
    exact hne.bool_and' hall
  have hm3 : ComputableInPolyTime (fun I : MonotoneBinaryInstance => (I, I.initial))
      encMonotoneBinaryInstance (encPair encMonotoneBinaryInstance (encList encNat)) := by fun_prop
  have hm4 : ComputableInPolyTime (fun I : MonotoneBinaryInstance => ((I, I.initial), I.unhappy))
      encMonotoneBinaryInstance
      (encPair (encPair encMonotoneBinaryInstance (encList encNat)) encNat) := by fun_prop
  exact ((h1.bool_and' h2).bool_and' (checkValidOwner_polyTime.comp hm3)).bool_and'
    (checkIsNearEF1_polyTime.comp hm4)

/-! ### Generic Savitch PSPACE Membership for Ownership-Vector Reachability -/

private def ownerDecoder : Decoder (encList encNat) := Decoder.list Decoder.nat

private def decodeOwner (word : List Bool) : List ℕ :=
  ownerDecoder.decode (unframe word.tail)

private def budget (I : MonotoneBinaryInstance) : ℕ :=
  (encMonotoneBinaryInstance I).length * (2 * (encMonotoneBinaryInstance I).length + 1) + 1

private def width (I : MonotoneBinaryInstance) : ℕ :=
  2 * budget I + 2

private def stateWord (I : MonotoneBinaryInstance) (owner : List ℕ) : List Bool :=
  false :: padWord (budget I) (encList encNat owner)

private def acceptWord (I : MonotoneBinaryInstance) : List Bool :=
  true :: List.replicate (2 * budget I + 1) false

private theorem decodeOwner_stateWord (I : MonotoneBinaryInstance) (owner : List ℕ) :
    decodeOwner (stateWord I owner) = owner := by
  simp only [decodeOwner, stateWord, List.tail_cons, padWord, unframe_frame_append,
    ownerDecoder.decode_enc]

private theorem stateWord_ne_acceptWord (I : MonotoneBinaryInstance) (owner : List ℕ) :
    stateWord I owner ≠ acceptWord I := by
  simp [stateWord, acceptWord]

private theorem length_acceptWord (I : MonotoneBinaryInstance) :
    (acceptWord I).length = width I := by
  simp [acceptWord, width]

private theorem encNat_length_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem validOwner_enc_length_le (I : MonotoneBinaryInstance) {owner : List ℕ}
    (h : I.ValidOwner owner) : (encList encNat owner).length ≤ budget I := by
  have hG : I.generators.length ≤ (encMonotoneBinaryInstance I).length :=
    (length_le_length_encList _ I.generators).trans
      (encMonotoneBinaryInstance_generators_length_le I)
  have hI : I.initial.length ≤ (encMonotoneBinaryInstance I).length :=
    (length_le_length_encList _ I.initial).trans (encMonotoneBinaryInstance_initial_length_le I)
  have hsum : (encList encNat owner).length ≤
      owner.length * (2 * (encMonotoneBinaryInstance I).length + 1) := by
    rw [length_encList]
    have hterm : ∀ x ∈ owner.map (fun a => 2 * (encNat a).length + 1),
        x ≤ 2 * (encMonotoneBinaryInstance I).length + 1 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have ha1 : a < I.generators.length := h.2 a ha
      have ha2 : (encNat a).length ≤ a := encNat_length_le_self a
      omega
    simpa [smul_eq_mul] using List.sum_le_length_nsmul _ _ hterm
  have hmul : owner.length * (2 * (encMonotoneBinaryInstance I).length + 1) ≤
      (encMonotoneBinaryInstance I).length * (2 * (encMonotoneBinaryInstance I).length + 1) := by
    rw [h.1]
    exact Nat.mul_le_mul_right _ hI
  unfold budget
  omega

private theorem length_stateWord (I : MonotoneBinaryInstance) {owner : List ℕ}
    (h : I.ValidOwner owner) : (stateWord I owner).length = width I := by
  simp only [stateWord, List.length_cons, length_padWord (validOwner_enc_length_le I h), width]

private def wordEdge (step : MonotoneBinaryInstance → List ℕ → List ℕ → Bool)
    (I : MonotoneBinaryInstance) (a b : List Bool) : Bool :=
  decide (a = stateWord I (decodeOwner a)) &&
    I.checkValidOwner (decodeOwner a) &&
    ((decide (b = acceptWord I) && I.checkIsEF1 (decodeOwner a)) ||
      (decide (b = stateWord I (decodeOwner b)) &&
        I.checkValidOwner (decodeOwner b) &&
        step I (decodeOwner a) (decodeOwner b)))

private def CodeStep (step : MonotoneBinaryInstance → List ℕ → List ℕ → Bool)
    (I : MonotoneBinaryInstance) (a b : List Bool) : Prop :=
  a.length = width I ∧ b.length = width I ∧ wordEdge step I a b = true

private theorem wordEdge_stateWord (step : MonotoneBinaryInstance → List ℕ → List ℕ → Bool)
    (I : MonotoneBinaryInstance) {o : List ℕ} (ho : I.ValidOwner o) (b : List Bool) :
    wordEdge step I (stateWord I o) b = true ↔
      (b = acceptWord I ∧ I.checkIsEF1 o = true) ∨
        ∃ o', b = stateWord I o' ∧ I.ValidOwner o' ∧ step I o o' = true := by
  simp only [wordEdge, decodeOwner_stateWord, decide_true, Bool.true_and,
    (I.checkValidOwner_eq_true_iff o).2 ho, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    checkValidOwner_eq_true_iff]
  refine or_congr_right ⟨fun ⟨⟨hb, hv⟩, hs⟩ => ⟨decodeOwner b, hb, hv, hs⟩, ?_⟩
  rintro ⟨o', rfl, hv, hs⟩
  rw [decodeOwner_stateWord]
  exact ⟨⟨rfl, hv⟩, hs⟩

private theorem wordEdge_acceptWord (step : MonotoneBinaryInstance → List ℕ → List ℕ → Bool)
    (I : MonotoneBinaryInstance) (b : List Bool) :
    wordEdge step I (acceptWord I) b = false := by
  simp [wordEdge, (stateWord_ne_acceptWord I (decodeOwner (acceptWord I))).symm]

private theorem mem_PSPACE_of_ownerStep
    (step : MonotoneBinaryInstance → List ℕ → List ℕ → Bool)
    (hStepPoly : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ × List ℕ => step p.1 p.2.1 p.2.2)
      (encPair encMonotoneBinaryInstance (encPair (encList encNat) (encList encNat))) encBool)
    (hStepValid : ∀ I o1 o2, step I o1 o2 = true → I.ValidOwner o1 ∧ I.ValidOwner o2) :
    {I : MonotoneBinaryInstance |
      I.checkValidInstance = true ∧
      ∃ o : List ℕ,
        Relation.ReflTransGen (fun a b => step I a b = true) I.initial o ∧
        I.checkIsEF1 o = true} ∈ PSPACE encMonotoneBinaryInstance := by
  have hdecodePoly : ComputableInPolyTime decodeOwner encBits (encList encNat) := by
    unfold decodeOwner
    fun_prop
  have hbudgetPoly : ComputableInPolyTime budget encMonotoneBinaryInstance encUnary := by
    have hL : ComputableInPolyTime (fun I : MonotoneBinaryInstance =>
        (encMonotoneBinaryInstance I).length) encMonotoneBinaryInstance encUnary :=
      ComputableInPolyTime.encoding_length encMonotoneBinaryInstance
    unfold budget
    exact (hL.unary_mul' ((ComputableInPolyTime.unary_mul' (.const 2) hL).unary_add'
      (.const 1))).unary_add' (.const 1)
  have hwidthPoly : ComputableInPolyTime width encMonotoneBinaryInstance encUnary :=
    (ComputableInPolyTime.unary_mul' (.const 2) hbudgetPoly).unary_add' (.const 2)
  have hrawEnc : ComputableInPolyTime (fun o : List ℕ => encList encNat o)
      (encList encNat) encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hstatePoly : ComputableInPolyTime
      (fun p : MonotoneBinaryInstance × List ℕ => stateWord p.1 p.2)
      (encPair encMonotoneBinaryInstance (encList encNat)) encBits :=
    .bitsCons (.const false) (.bitsPadWord (hbudgetPoly.comp (.fst _ _))
      (hrawEnc.comp (.snd _ _)))
  have hacceptPoly : ComputableInPolyTime acceptWord encMonotoneBinaryInstance encBits :=
    .bitsCons (.const true) ((ComputableInPolyTime.bitsReplicate false).comp
      ((ComputableInPolyTime.unary_mul' (.const 2) hbudgetPoly).unary_add' (.const 1)))
  have hedgePoly : ComputableInPolyTime
      (fun q : MonotoneBinaryInstance × List Bool × List Bool => wordEdge step q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encMonotoneBinaryInstance) encBool := by
    have hi : ComputableInPolyTime Prod.fst
        (Cslib.Reachability.encEdgeArgs encMonotoneBinaryInstance) encMonotoneBinaryInstance := by
      unfold Cslib.Reachability.encEdgeArgs; fun_prop
    have ha : ComputableInPolyTime (fun q : MonotoneBinaryInstance × List Bool × List Bool => q.2.1)
        (Cslib.Reachability.encEdgeArgs encMonotoneBinaryInstance) encBits := by
      unfold Cslib.Reachability.encEdgeArgs; fun_prop
    have hb : ComputableInPolyTime (fun q : MonotoneBinaryInstance × List Bool × List Bool => q.2.2)
        (Cslib.Reachability.encEdgeArgs encMonotoneBinaryInstance) encBits := by
      unfold Cslib.Reachability.encEdgeArgs; fun_prop
    have hoa := hdecodePoly.comp ha
    have hob := hdecodePoly.comp hb
    unfold wordEdge
    exact ((ha.decide_eq' (hstatePoly.comp (hi.prod hoa))).bool_and'
      (checkValidOwner_polyTime.comp (hi.prod hoa))).bool_and'
      (((hb.decide_eq' (hacceptPoly.comp hi)).bool_and'
          (checkIsEF1_polyTime.comp (hi.prod hoa))).bool_or'
        (((hb.decide_eq' (hstatePoly.comp (hi.prod hob))).bool_and'
            (checkValidOwner_polyTime.comp (hi.prod hob))).bool_and'
          (hStepPoly.comp (hi.prod (hoa.prod hob)))))
  let src (I : MonotoneBinaryInstance) : List Bool :=
    if I.checkValidOwner I.initial then stateWord I I.initial else acceptWord I
  have hsrcLen : ∀ I : MonotoneBinaryInstance, (src I).length = width I := by
    intro I
    dsimp [src]
    split_ifs with h
    · exact length_stateWord I ((I.checkValidOwner_eq_true_iff I.initial).1 h)
    · exact length_acceptWord I
  have hsrcPoly : ComputableInPolyTime src encMonotoneBinaryInstance encBits := by
    have hmInit : ComputableInPolyTime (fun I : MonotoneBinaryInstance => (I, I.initial))
        encMonotoneBinaryInstance (encPair encMonotoneBinaryInstance (encList encNat)) := by
      fun_prop
    have hv := checkValidOwner_polyTime.comp hmInit
    have hsw := hstatePoly.comp hmInit
    exact hv.ite hsw hacceptPoly
  have hargsPoly : ComputableInPolyTime
      (fun I : MonotoneBinaryInstance => (I, width I, width I, src I, acceptWord I))
      encMonotoneBinaryInstance (Cslib.Reachability.encArgs encMonotoneBinaryInstance) := by
    unfold Cslib.Reachability.encArgs
    exact ComputableInPolyTime.id'.prod
      (hwidthPoly.prod (hwidthPoly.prod (hsrcPoly.prod hacceptPoly)))
  let search (I : MonotoneBinaryInstance) : Bool :=
    Cslib.Reachability.savitch (wordEdge step I) (width I) (width I) (src I) (acceptWord I)
  have hsavitchSpace : ComputableInPolySpace search encMonotoneBinaryInstance encBool := by
    obtain ⟨time, space, hspace, hc⟩ := Cslib.Reachability.exists_polyBounded_space_savitch
      hedgePoly hargsPoly hsrcLen length_acceptWord
    apply ComputableInPolySpace.of_inSpace hspace
    refine ⟨time, 1, hc.mono (fun _ => le_rfl) (fun _ => by omega), fun I => ?_⟩
    simp only [encBool_apply, List.length_singleton]; omega
  have hValidMem : {I : MonotoneBinaryInstance | I.checkValidInstance = true} ∈
      PSPACE encMonotoneBinaryInstance :=
    ⟨checkValidInstance, .of_polyTime checkValidInstance_polyTime, fun _ => Iff.rfl⟩
  have hSearchMem : {I : MonotoneBinaryInstance | search I = true} ∈
      PSPACE encMonotoneBinaryInstance :=
    ⟨search, hsavitchSpace, fun _ => Iff.rfl⟩
  have hInter := inter_mem_PSPACE hValidMem hSearchMem
  convert hInter using 1
  ext I
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hValid => ?_
  have hInit : I.ValidOwner I.initial := by
    obtain ⟨_, hInit, _, _⟩ := (I.checkValidInstance_eq_true_iff).1 hValid
    exact hInit
  have hsrcEq : src I = stateWord I I.initial := by
    simp [src, (I.checkValidOwner_eq_true_iff I.initial).2 hInit]
  change (∃ o, Relation.ReflTransGen (fun a b => step I a b = true) I.initial o ∧
      I.checkIsEF1 o = true) ↔ search I = true
  dsimp only [search]
  rw [hsrcEq]
  have hsrcW : (stateWord I I.initial).length = width I := length_stateWord I hInit
  have hcard : {w | Relation.ReflTransGen (CodeStep step I) (stateWord I I.initial) w}.encard ≤
      2 ^ width I + 1 :=
    (Set.encard_le_encard fun w hw => by
      induction hw with | refl => exact hsrcW | tail _ hst _ => exact hst.2.1).trans
      ((encard_setOf_length_eq _).le.trans le_self_add)
  rw [Cslib.Reachability.savitch_iff hsrcW (length_acceptWord I)]
  change _ ↔ Relation.RelatesWithinSteps (CodeStep step I) (stateWord I I.initial) (acceptWord I)
    (2 ^ width I)
  rw [← Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard]
  symm
  constructor
  · intro hr
    have hdec : ∀ {w}, Relation.ReflTransGen (CodeStep step I) (stateWord I I.initial) w →
        ∃ o, Relation.ReflTransGen (fun a b => step I a b = true) I.initial o ∧
          I.ValidOwner o ∧
          (w = stateWord I o ∨ w = acceptWord I ∧ I.checkIsEF1 o = true) := by
      intro w hreach
      induction hreach with
      | refl => exact ⟨I.initial, .refl, hInit, Or.inl rfl⟩
      | @tail a b _ hst ih =>
        obtain ⟨o, hro, hvo, rfl | ⟨rfl, _⟩⟩ := ih
        · rcases (wordEdge_stateWord step I hvo b).1 hst.2.2 with h | ⟨o', rfl, hvo', hso⟩
          · exact ⟨o, hro, hvo, Or.inr h⟩
          · exact ⟨o', hro.tail hso, hvo', Or.inl rfl⟩
        · simp [CodeStep, wordEdge_acceptWord] at hst
    obtain ⟨o, hro, _, heq | ⟨_, hef1⟩⟩ := hdec hr
    · exact absurd heq.symm (stateWord_ne_acceptWord I o)
    · exact ⟨o, hro, hef1⟩
  · rintro ⟨o, hro, hef1⟩
    have hcode : ∀ {o'}, Relation.ReflTransGen (fun a b => step I a b = true) I.initial o' →
        I.ValidOwner o' ∧
          Relation.ReflTransGen (CodeStep step I) (stateWord I I.initial) (stateWord I o') := by
      intro o' hr'
      induction hr' with
      | refl => exact ⟨hInit, .refl⟩
      | @tail a b _ hst ih =>
        obtain ⟨hva, hca⟩ := ih
        have hvb := (hStepValid I a b hst).2
        exact ⟨hvb, hca.tail ⟨length_stateWord I hva, length_stateWord I hvb,
          (wordEdge_stateWord step I hva (stateWord I b)).2 (Or.inr ⟨b, rfl, hvb, hst⟩)⟩⟩
    obtain ⟨hvo, hco⟩ := hcode hro
    exact hco.tail ⟨length_stateWord I hvo, length_acceptWord I,
      (wordEdge_stateWord step I hvo (acceptWord I)).2 (Or.inl ⟨rfl, hef1⟩)⟩

end MonotoneBinaryInstance

/-! ### PSPACE Membership Theorems -/

/-- **PSPACE membership (Problem 3.4, transfers only)**: `EF1RestorationLang` belongs to
`PSPACE encMonotoneBinaryInstance`. -/
theorem ef1RestorationLang_mem_PSPACE :
    EF1RestorationLang ∈ PSPACE encMonotoneBinaryInstance := by
  have h := MonotoneBinaryInstance.mem_PSPACE_of_ownerStep
    MonotoneBinaryInstance.checkValidTransfer
    MonotoneBinaryInstance.checkValidTransfer_polyTime
    (fun I o1 o2 hs => by
      simp only [MonotoneBinaryInstance.checkValidTransfer_eq, Bool.and_eq_true,
        MonotoneBinaryInstance.checkSingleTransfer_eq_true_iff] at hs
      obtain ⟨⟨⟨⟨h1, h2, _⟩, _⟩, _⟩, _⟩ := hs
      exact ⟨h1, h2⟩)
  convert h using 1
  ext I
  simp only [mem_ef1RestorationLang_iff, Set.mem_ofPred_eq,
    MonotoneBinaryInstance.checkValidInstance_eq_true_iff]
  constructor
  · rintro ⟨hu, hInit, hgens, hNear, B, hReach, hEF1⟩
    refine ⟨⟨hu, hInit, hgens, hNear⟩, ?_⟩
    have hLift : ∀ {A : BundleAllocation I.numAgents I.numItems},
        Relation.ReflTransGen (IsValidTransfer I.valuation ⟨I.unhappy, hu⟩)
          (I.ownerToAlloc I.initial hInit) A →
        ∃ (hComp : A.IsComplete),
          Relation.ReflTransGen (fun a b => I.checkValidTransfer a b = true)
            I.initial (I.allocToOwner A hComp) := by
      intro A hR
      induction hR with
      | refl =>
        refine ⟨I.ownerToAlloc_isComplete I.initial hInit, ?_⟩
        rw [I.allocToOwner_ownerToAlloc I.initial hInit]
      | @tail X Y _ hstep ih =>
        obtain ⟨hCompX, hRX⟩ := ih
        have hCompY : Y.IsComplete := hstep.2.1.isComplete hCompX
        refine ⟨hCompY, hRX.tail ?_⟩
        rw [I.checkValidTransfer_eq_true_iff hu]
        refine ⟨I.allocToOwner_valid X hCompX, I.allocToOwner_valid Y hCompY, ?_⟩
        rw [I.ownerToAlloc_allocToOwner X hCompX, I.ownerToAlloc_allocToOwner Y hCompY]
        exact hstep
    obtain ⟨hCompB, hRB⟩ := hLift hReach
    refine ⟨I.allocToOwner B hCompB, hRB, ?_⟩
    rw [I.checkIsEF1_eq_true_iff _ (I.allocToOwner_valid B hCompB),
      I.ownerToAlloc_allocToOwner B hCompB]
    exact hEF1
  · rintro ⟨⟨hu, hInit, hgens, hNear⟩, o, hRo, hEF1⟩
    have hDown : ∀ {o'},
        Relation.ReflTransGen (fun a b => I.checkValidTransfer a b = true) I.initial o' →
        ∃ (ho' : I.ValidOwner o'),
          Relation.ReflTransGen (IsValidTransfer I.valuation ⟨I.unhappy, hu⟩)
            (I.ownerToAlloc I.initial hInit) (I.ownerToAlloc o' ho') := by
      intro o' hR
      induction hR with
      | refl => exact ⟨hInit, .refl⟩
      | @tail a b _ hstep ih =>
        obtain ⟨ha, hRa⟩ := ih
        obtain ⟨ha', hb, hst⟩ := (I.checkValidTransfer_eq_true_iff hu a b).1 hstep
        exact ⟨hb, hRa.tail hst⟩
    obtain ⟨ho, hRalloc⟩ := hDown hRo
    exact ⟨hu, hInit, hgens, hNear, I.ownerToAlloc o ho, hRalloc,
      (I.checkIsEF1_eq_true_iff o ho).1 hEF1⟩

/-- **PSPACE membership (Section 5, transfers and exchanges)**: `EF1RestorationExchangeLang`
belongs to `PSPACE encMonotoneBinaryInstance`. -/
theorem ef1RestorationExchangeLang_mem_PSPACE :
    EF1RestorationExchangeLang ∈ PSPACE encMonotoneBinaryInstance := by
  have h := MonotoneBinaryInstance.mem_PSPACE_of_ownerStep
    MonotoneBinaryInstance.checkValidOperation
    MonotoneBinaryInstance.checkValidOperation_polyTime
    (fun I o1 o2 hs => by
      simp only [MonotoneBinaryInstance.checkValidOperation_eq, Bool.and_eq_true, Bool.or_eq_true,
        MonotoneBinaryInstance.checkSingleTransfer_eq_true_iff,
        MonotoneBinaryInstance.checkSingleExchange_eq_true_iff] at hs
      rcases hs.1.1 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩)
  convert h using 1
  ext I
  simp only [mem_ef1RestorationExchangeLang_iff, Set.mem_ofPred_eq,
    MonotoneBinaryInstance.checkValidInstance_eq_true_iff]
  constructor
  · rintro ⟨hu, hInit, hgens, hNear, B, hReach, hEF1⟩
    refine ⟨⟨hu, hInit, hgens, hNear⟩, ?_⟩
    have hLift : ∀ {A : BundleAllocation I.numAgents I.numItems},
        Relation.ReflTransGen (IsValidOperation I.valuation ⟨I.unhappy, hu⟩)
          (I.ownerToAlloc I.initial hInit) A →
        ∃ (hComp : A.IsComplete),
          Relation.ReflTransGen (fun a b => I.checkValidOperation a b = true)
            I.initial (I.allocToOwner A hComp) := by
      intro A hR
      induction hR with
      | refl =>
        refine ⟨I.ownerToAlloc_isComplete I.initial hInit, ?_⟩
        rw [I.allocToOwner_ownerToAlloc I.initial hInit]
      | @tail X Y _ hstep ih =>
        obtain ⟨hCompX, hRX⟩ := ih
        have hCompY : Y.IsComplete := by
          rcases hstep.2.1 with hTr | hEx
          · exact hTr.isComplete hCompX
          · exact hEx.isComplete hCompX
        refine ⟨hCompY, hRX.tail ?_⟩
        rw [I.checkValidOperation_eq_true_iff hu]
        refine ⟨I.allocToOwner_valid X hCompX, I.allocToOwner_valid Y hCompY, ?_⟩
        rw [I.ownerToAlloc_allocToOwner X hCompX, I.ownerToAlloc_allocToOwner Y hCompY]
        exact hstep
    obtain ⟨hCompB, hRB⟩ := hLift hReach
    refine ⟨I.allocToOwner B hCompB, hRB, ?_⟩
    rw [I.checkIsEF1_eq_true_iff _ (I.allocToOwner_valid B hCompB),
      I.ownerToAlloc_allocToOwner B hCompB]
    exact hEF1
  · rintro ⟨⟨hu, hInit, hgens, hNear⟩, o, hRo, hEF1⟩
    have hDown : ∀ {o'},
        Relation.ReflTransGen (fun a b => I.checkValidOperation a b = true) I.initial o' →
        ∃ (ho' : I.ValidOwner o'),
          Relation.ReflTransGen (IsValidOperation I.valuation ⟨I.unhappy, hu⟩)
            (I.ownerToAlloc I.initial hInit) (I.ownerToAlloc o' ho') := by
      intro o' hR
      induction hR with
      | refl => exact ⟨hInit, .refl⟩
      | @tail a b _ hstep ih =>
        obtain ⟨ha, hRa⟩ := ih
        obtain ⟨ha', hb, hst⟩ := (I.checkValidOperation_eq_true_iff hu a b).1 hstep
        exact ⟨hb, hRa.tail hst⟩
    obtain ⟨ho, hRalloc⟩ := hDown hRo
    exact ⟨hu, hInit, hgens, hNear, I.ownerToAlloc o ho, hRalloc,
      (I.checkIsEF1_eq_true_iff o ho).1 hEF1⟩

end Papers.arxiv_2410_14421
