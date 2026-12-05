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

public import Papers.arxiv_2409_12744.ComputablePairCoding
import CslibFrontier.Computability.Kolmogorov.ConditionalPartrec
import CslibFrontier.Computability.Kolmogorov.SelfDelimiting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List

/-!
# Section 4.3 (Part 5b): Coding Avg-to-Worst (`l:coding-avg-to-worst`)

Formalizes `lemma_codingAvgToWorst`: Lemma `l:coding-avg-to-worst`
(`AEAvgCoding → AEWorstCodingCD`, `sec_SoI.tex:219`).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Helper definitions and computability for `l:coding-avg-to-worst` -/

private lemma computable_nat_pow_const (e : ℕ) : Computable (fun n : ℕ => n ^ e) := by
  have hp : Primrec (fun n : ℕ => n ^ e) := by
    induction e with
    | zero => exact Primrec.const 1
    | succ k ih =>
      exact (Primrec.nat_mul.comp ih Primrec.id).of_eq fun n => (Nat.pow_succ n k).symm
  exact hp.to_comp

private lemma computable_poly_eval (p : Polynomial ℕ) :
    Computable (fun m : ℕ => p.eval m) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using Primrec.nat_add.to_comp.comp hp hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using
      Primrec.nat_mul.to_comp.comp (Computable.const a) (computable_nat_pow_const n)

private lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fp : α → β → Bool}
    (hfl : Computable fl) (hfp : Computable₂ fp) :
    Computable fun a => (fl a).any (fp a) := by
  have hstep : Computable₂ (fun (a : α) (sb : Bool × β) => sb.1 || fp a sb.2) :=
    (Primrec.or.to_comp.comp (Computable.fst.comp Computable.snd)
      (hfp.comp Computable.fst (Computable.snd.comp Computable.snd))).of_eq fun _ => rfl
  exact (computable_list_foldl hfl (Computable.const false) hstep).of_eq fun a => by
    have hgen : ∀ (l : List β) (acc : Bool),
        l.foldl (fun s b => s || fp a b) acc = (acc || l.any (fp a)) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons b tl ih =>
        intro acc
        simp only [List.foldl_cons, List.any_cons, ih]
        cases acc <;> cases fp a b <;> simp
    exact hgen (fl a) false

private noncomputable def soiPkS (t n : ℕ) : ℕ :=
  dyadicSize (pkBound (Nat.pair (n + 1) t))

private def soiKParam (d α t : ℕ) : ℕ := 2 ^ α * (t + 2) ^ d

private def soiTavg (p_avg : Polynomial ℕ) (d t n α : ℕ) : ℕ :=
  p_avg.eval (Nat.pair (n + 1) t + (2 * soiKParam d α t - 1))

private noncomputable def soiBmax (p_avg : Polynomial ℕ) (d t n α : ℕ) : ℕ :=
  pkExactDen n t + soiTavg p_avg d t n α + 10

private def soiLincomp (b_inc d t n α : ℕ) : ℕ :=
  2 * soiKParam d α t * (Nat.pair (n + 1) t + 2) ^ b_inc

private noncomputable def soiCheckBad1Pred (p_avg : Polynomial ℕ) (d : ℕ)
    (q : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) (b : ℕ) : Bool :=
  let M := Nat.pair (q.1.1.2 + 1) q.1.1.1
  let x' := padBits M q.2.1
  let y' := padBits M q.2.2
  let num := pkExactNum q.1.1.2 q.1.1.1 x' y'
  let den := pkExactSndNum q.1.1.2 q.1.1.1 y'
  let Ta := soiTavg p_avg d q.1.1.1 q.1.1.2 q.1.2
  decide (2 ^ b * num ≤ den * Ta) && condRKLeBool Ta x' y' b

private noncomputable def soiCheckBad1 (p_avg : Polynomial ℕ) (d t n α : ℕ)
    (x y : List Bool) : Bool :=
  let M := Nat.pair (n + 1) t
  let x' := padBits M x
  let y' := padBits M y
  let num := pkExactNum n t x' y'
  let Ta := soiTavg p_avg d t n α
  let den := pkExactSndNum n t y'
  decide (0 < num) && !(List.range (soiBmax p_avg d t n α + 1)).any fun b =>
    decide (2 ^ b * num ≤ den * Ta) && condRKLeBool Ta x' y' b

private noncomputable def soiCheckBad2Pred (b_inc d : ℕ)
    (a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ)) (q : List Bool) : Bool :=
  let M := Nat.pair (a.1.1.2 + 1) a.1.1.1
  let x' := padBits M a.2.1.1
  let y' := padBits M a.2.1.2
  let num := pkExactNum a.1.1.2 a.1.1.1 x' y'
  let den := pkExactSndNum a.1.1.2 a.1.1.1 y'
  let Li := soiLincomp b_inc d a.1.1.1 a.1.1.2 a.1.2
  decide (2 ^ q.length * num * Li < den) &&
    decide (Nat.Partrec.Code.evaln a.2.2
      (Denumerable.ofNat Nat.Partrec.Code ((decodeSelfDelimiting q).1.foldr Nat.bit 0))
      (Nat.pair (Encodable.encode y') (Encodable.encode (decodeSelfDelimiting q).2)) =
        some (Encodable.encode x'))

private noncomputable def soiCheckBad2 (b_inc d t n α : ℕ) (x y : List Bool) (s : ℕ) : Bool :=
  let M := Nat.pair (n + 1) t
  let x' := padBits M x
  let y' := padBits M y
  let num := pkExactNum n t x' y'
  let den := pkExactSndNum n t y'
  let Li := soiLincomp b_inc d t n α
  decide (0 < num) && (allBitsUpToQ (pkExactDen n t + 10)).any fun q =>
    decide (2 ^ q.length * num * Li < den) &&
      decide (Nat.Partrec.Code.evaln s
        (Denumerable.ofNat Nat.Partrec.Code ((decodeSelfDelimiting q).1.foldr Nat.bit 0))
        (Nat.pair (Encodable.encode y') (Encodable.encode (decodeSelfDelimiting q).2)) =
          some (Encodable.encode x'))

private noncomputable def soiCheckBad (p_avg : Polynomial ℕ) (b_inc d t n α : ℕ)
    (x y : List Bool) (s : ℕ) : Bool :=
  soiCheckBad1 p_avg d t n α x y || soiCheckBad2 b_inc d t n α x y s

private lemma computable_padBits : Computable (fun p : ℕ × List Bool => padBits p.1 p.2) := by
  have hrepFalse : Computable (fun n : ℕ => List.replicate n false) :=
    (ComputableInPolyTime.bitsReplicate false).isComputable.computable
      computable_encUnary Computable.id (fun _ => rfl)
  exact (Primrec.list_append.to_comp.comp Computable.snd
    (hrepFalse.comp (Primrec.nat_sub.to_comp.comp Computable.fst
      (Primrec.list_length.to_comp.comp Computable.snd)))).of_eq fun _ => rfl

private lemma computable_soiKParam (d : ℕ) :
    Computable (fun a : ℕ × ℕ => soiKParam d a.1 a.2) := by
  have hpow2 : Computable (fun a : ℕ × ℕ => 2 ^ a.1) := primrec_pow2.to_comp.comp Computable.fst
  have ht2 : Computable (fun a : ℕ × ℕ => a.2 + 2) :=
    Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd)
  have hpowd : Computable (fun a : ℕ × ℕ => (a.2 + 2) ^ d) :=
    (computable_nat_pow_const d).comp ht2
  exact (Primrec.nat_mul.to_comp.comp hpow2 hpowd).of_eq fun _ => rfl

private lemma computable_soiTavg (p_avg : Polynomial ℕ) (d : ℕ) :
    Computable (fun q : (ℕ × ℕ) × ℕ => soiTavg p_avg d q.1.1 q.1.2 q.2) := by
  have ht : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1) := Computable.fst.comp Computable.fst
  have hn : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) := Computable.snd.comp Computable.fst
  have hα : Computable (fun q : (ℕ × ℕ) × ℕ => q.2) := Computable.snd
  have hM := Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp hn) ht
  have hk := (computable_soiKParam d).comp (Computable.pair hα ht)
  have h2k1 := Primrec.nat_sub.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hk)
    (Computable.const 1)
  have hsum := Primrec.nat_add.to_comp.comp hM h2k1
  exact ((computable_poly_eval p_avg).comp hsum).of_eq fun _ => rfl

private lemma computable_soiCheckBad1 (p_avg : Polynomial ℕ) (d : ℕ) :
    Computable (fun q : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
      soiCheckBad1 p_avg d q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  have ht : Computable (fun q : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => q.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hn : Computable (fun q : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => q.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hx : Computable (fun q : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => q.2.1) :=
    Computable.fst.comp Computable.snd
  have hy : Computable (fun q : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) => q.2.2) :=
    Computable.snd.comp Computable.snd
  have hM := Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp hn) ht
  have hx' := computable_padBits.comp (Computable.pair hM hx)
  have hy' := computable_padBits.comp (Computable.pair hM hy)
  have hnum := (computable_pkExactNum.comp (Computable.pair (Computable.pair hn ht)
    (Computable.pair hx' hy'))).of_eq fun _ => rfl
  have hden := (computable_pkExactSndNum.comp
    (Computable.pair (Computable.pair hn ht) hy')).of_eq fun _ => rfl
  have hfst : Computable
      (Prod.fst : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) → (ℕ × ℕ) × ℕ) := Computable.fst
  have hTa := ((computable_soiTavg p_avg d).comp hfst).of_eq fun _ => rfl
  have hDenExact := (computable_pkExactDen.comp (Computable.pair hn ht)).of_eq fun _ => rfl
  have hadd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hBmax := hadd.comp (hadd.comp hDenExact hTa) (Computable.const 10)
  have hlist : Computable (fun q : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) =>
      List.range (soiBmax p_avg d q.1.1.1 q.1.1.2 q.1.2 + 1)) :=
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hBmax)).of_eq fun _ => rfl
  have hpred : Computable₂ (soiCheckBad1Pred p_avg d) := by
    have hq : Computable (Prod.fst : (((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) × ℕ →
        ((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) := Computable.fst
    have hb : Computable (Prod.snd : (((ℕ × ℕ) × ℕ) × (List Bool × List Bool)) × ℕ → ℕ) :=
      Computable.snd
    have hlhs := hmul.comp (primrec_pow2.to_comp.comp hb) (hnum.comp hq)
    have hrhs := hmul.comp (hden.comp hq) (hTa.comp hq)
    have hle := (PrimrecPred.decide Primrec.nat_le).to_comp.comp (Computable.pair hlhs hrhs)
    have harg_rk := Computable.pair (Computable.pair (hTa.comp hq) (hx'.comp hq))
      (Computable.pair (hy'.comp hq) hb)
    have hrk := computable_condRKLeBool.comp harg_rk
    exact (Primrec.and.to_comp.comp hle hrk).of_eq fun _ => rfl
  have hany := computable_list_any hlist hpred
  have hpos := (PrimrecPred.decide Primrec.nat_lt).to_comp.comp
    (Computable.pair (Computable.const 0) hnum)
  exact (Primrec.and.to_comp.comp hpos (Primrec.not.to_comp.comp hany)).of_eq fun _ => rfl

private lemma computable_soiCheckBad2 (b_inc d : ℕ) :
    Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) =>
      soiCheckBad2 b_inc d a.1.1.1 a.1.1.2 a.1.2 a.2.1.1 a.2.1.2 a.2.2) := by
  have ht : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) => a.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hn : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) => a.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hα : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) => a.1.2) :=
    Computable.snd.comp Computable.fst
  have hx : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) => a.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hy : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) => a.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hs : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) => a.2.2) :=
    Computable.snd.comp Computable.snd
  have hM := Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp hn) ht
  have hx' := computable_padBits.comp (Computable.pair hM hx)
  have hy' := computable_padBits.comp (Computable.pair hM hy)
  have hnum := (computable_pkExactNum.comp (Computable.pair (Computable.pair hn ht)
    (Computable.pair hx' hy'))).of_eq fun _ => rfl
  have hden := (computable_pkExactSndNum.comp
    (Computable.pair (Computable.pair hn ht) hy')).of_eq fun _ => rfl
  have hDenExact := (computable_pkExactDen.comp (Computable.pair hn ht)).of_eq fun _ => rfl
  have hk := ((computable_soiKParam d).comp (Computable.pair hα ht)).of_eq fun _ => rfl
  have hpowb := (computable_nat_pow_const b_inc).comp
    (Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp hM))
  have hadd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hLi := (hmul.comp (hmul.comp (Computable.const 2) hk) hpowb).of_eq fun _ => rfl
  have hlist : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) =>
      allBitsUpToQ (pkExactDen a.1.1.2 a.1.1.1 + 10)) :=
    (primrec_allBitsUpToQ.to_comp.comp (hadd.comp hDenExact (Computable.const 10))).of_eq
      fun _ => rfl
  have hd := primrec_decodeSelfDelimiting.to_comp
  have hcode : Computable (fun q : List Bool =>
      Denumerable.ofNat Nat.Partrec.Code ((decodeSelfDelimiting q).1.foldr Nat.bit 0)) :=
    (Computable.ofNat Nat.Partrec.Code).comp
      (Primrec.list_foldr_nat_bit.to_comp.comp (Computable.fst.comp hd))
  have hrest := Computable.snd.comp hd
  have hpred : Computable₂ (soiCheckBad2Pred b_inc d) := by
    have ha : Computable (Prod.fst : (((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ)) × List Bool →
        ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ)) := Computable.fst
    have hq : Computable (Prod.snd : (((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ)) × List Bool →
        List Bool) := Computable.snd
    have hpowq := primrec_pow2.to_comp.comp (Primrec.list_length.to_comp.comp hq)
    have hlhs := hmul.comp (hmul.comp hpowq (hnum.comp ha)) (hLi.comp ha)
    have hcond1 := (PrimrecPred.decide Primrec.nat_lt).to_comp.comp
      (Computable.pair hlhs (hden.comp ha))
    have heval_arg := Computable.pair (Computable.pair (hs.comp ha) (hcode.comp hq))
      (Primrec₂.natPair.to_comp.comp
        (Primrec.encode.to_comp.comp (hy'.comp ha))
        (Primrec.encode.to_comp.comp (hrest.comp hq)))
    have heval := Nat.Partrec.Code.primrec_evaln.to_comp.comp heval_arg
    have hsome := Computable.option_some.comp (Primrec.encode.to_comp.comp (hx'.comp ha))
    have hcond2 := (PrimrecPred.decide Primrec.eq).to_comp.comp (Computable.pair heval hsome)
    exact (Primrec.and.to_comp.comp hcond1 hcond2).of_eq fun _ => rfl
  have hany := computable_list_any hlist hpred
  have hpos := (PrimrecPred.decide Primrec.nat_lt).to_comp.comp
    (Computable.pair (Computable.const 0) hnum)
  exact (Primrec.and.to_comp.comp hpos hany).of_eq fun _ => rfl

private lemma computable_soiCheckBad (p_avg : Polynomial ℕ) (b_inc d : ℕ) :
    Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) =>
      soiCheckBad p_avg b_inc d a.1.1.1 a.1.1.2 a.1.2 a.2.1.1 a.2.1.2 a.2.2) := by
  have ha1 : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) =>
      (a.1, a.2.1)) := Computable.pair Computable.fst (Computable.fst.comp Computable.snd)
  exact (Primrec.or.to_comp.comp
    ((computable_soiCheckBad1 p_avg d).comp ha1) (computable_soiCheckBad2 b_inc d)).of_eq
    fun _ => rfl

/-! ### Lemma `l:coding-avg-to-worst` (`sec_SoI.tex:219`): `AEAvgCoding → AEWorstCodingCD` -/

private lemma soiCoding_checkBad1_iff (p_avg : Polynomial ℕ) (d : ℕ)
    (hp_avg_ge : ∀ m, 2 ≤ p_avg.eval m) (t n α : ℕ) (x' y' : List Bool) :
    let num := pkExactNum n t x' y'
    let den := pkExactSndNum n t y'
    let M := Nat.pair (n + 1) t
    let Ta := soiTavg p_avg d t n α
    0 < num → num ≤ den → den ≤ pkExactDen n t →
    ((0 < num ∧ ¬ (condRK Ta x' y' ≠ ⊤ ∧
        ((condRK Ta x' y').toNat : ℝ) ≤
          -Real.logb 2 (pairCondProb (pkDistQ M) x' y') + Real.logb 2 (Ta : ℝ))) ↔
      (decide (0 < num) && !(List.range (soiBmax p_avg d t n α + 1)).any fun b =>
        decide (2 ^ b * num ≤ den * Ta) && condRKLeBool Ta x' y' b) = true) := by
  classical
  intro num den M Ta hnum_pos hnum_le hden_le
  have hden_pos : 0 < den := lt_of_lt_of_le hnum_pos hnum_le
  have hTa_ge2 : 2 ≤ Ta := hp_avg_ge _
  have hpair_eq : pairCondProb (pkDistQ M) x' y' = (num : ℝ) / (den : ℝ) :=
    pairCondProb_pkDistQ_eq n t x' y'
  have hlog_eq : -Real.logb 2 (pairCondProb (pkDistQ M) x' y') + Real.logb 2 (Ta : ℝ) =
      Real.logb 2 ((den : ℝ) * (Ta : ℝ) / (num : ℝ)) := by
    have hn' : (num : ℝ) ≠ 0 := by positivity
    have hd' : (den : ℝ) ≠ 0 := by positivity
    have ht' : (Ta : ℝ) ≠ 0 := by positivity
    rw [hpair_eq, Real.logb_div hn' hd',
      Real.logb_div (mul_pos (by positivity) (by positivity)).ne' hn',
      Real.logb_mul hd' ht']
    ring
  have hden_pow : den ≤ 2 ^ (pkExactDen n t) := hden_le.trans Nat.lt_two_pow_self.le
  have hTa_pow : Ta ≤ 2 ^ Ta := Nat.lt_two_pow_self.le
  have hprod_lt : den * Ta < 2 ^ (soiBmax p_avg d t n α + 1) := by
    calc den * Ta ≤ 2 ^ (pkExactDen n t) * 2 ^ Ta := Nat.mul_le_mul hden_pow hTa_pow
      _ = 2 ^ (pkExactDen n t + Ta) := by rw [← pow_add]
      _ < 2 ^ (soiBmax p_avg d t n α + 1) := Nat.pow_lt_pow_right (by omega)
        (by dsimp [soiBmax, Ta, soiTavg]; omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, not_exists, and_iff_right hnum_pos]
  constructor
  · intro hbad b ⟨hb_mem, hmul_le, hcond_b⟩
    apply hbad
    rw [condRKLeBool_eq_true_iff] at hcond_b
    have hne : condRK Ta x' y' ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcond_b
    have htoNat : (condRK Ta x' y').toNat ≤ b := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hcond_b
    refine ⟨hne, ?_⟩
    rw [hlog_eq]
    have hmul_r : (2 : ℝ) ^ (condRK Ta x' y').toNat ≤ (den : ℝ) * (Ta : ℝ) / (num : ℝ) := by
      have h1 : (2 : ℝ) ^ (condRK Ta x' y').toNat * (num : ℝ) ≤ (den : ℝ) * (Ta : ℝ) := by
        have : 2 ^ (condRK Ta x' y').toNat * num ≤ den * Ta :=
          (Nat.mul_le_mul_right num (Nat.pow_le_pow_right (by omega) htoNat)).trans hmul_le
        exact_mod_cast this
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < num)).mpr h1
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmul_r
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  · intro hno ⟨hne, hle⟩
    set b := (condRK Ta x' y').toNat
    have hmul_r : (2 : ℝ) ^ b ≤ (den : ℝ) * (Ta : ℝ) / (num : ℝ) := by
      rw [hlog_eq] at hle
      have h1 : (2 : ℝ) ^ (b : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 ((den : ℝ) * (Ta : ℝ) / (num : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h1
      exact h1
    have hmul_nat : 2 ^ b * num ≤ den * Ta := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < num)).mp hmul_r
      exact_mod_cast h1
    have hb_lt : b < soiBmax p_avg d t n α + 1 := by
      have h1 : 2 ^ b ≤ den * Ta := (Nat.le_mul_of_pos_right _ hnum_pos).trans hmul_nat
      have h2 : 2 ^ b < 2 ^ (soiBmax p_avg d t n α + 1) := lt_of_le_of_lt h1 hprod_lt
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
    have hcond_b : condRKLeBool Ta x' y' b = true := by
      rw [condRKLeBool_eq_true_iff, ENat.natCast_toNat hne]
    exact hno b ⟨List.mem_range.mpr hb_lt, hmul_nat, hcond_b⟩

private lemma soiCoding_checkBad2_iff (b_inc d : ℕ) (t n α : ℕ) (x' y' : List Bool) :
    let num := pkExactNum n t x' y'
    let den := pkExactSndNum n t y'
    let M := Nat.pair (n + 1) t
    let Li := soiLincomp b_inc d t n α
    0 < num → num ≤ den → den ≤ pkExactDen n t →
    ((∃ s, (decide (0 < num) && (allBitsUpToQ (pkExactDen n t + 10)).any fun q =>
        decide (2 ^ q.length * num * Li < den) &&
          decide (Nat.Partrec.Code.evaln s
            (Denumerable.ofNat Nat.Partrec.Code ((decodeSelfDelimiting q).1.foldr Nat.bit 0))
            (Nat.pair (Encodable.encode y') (Encodable.encode (decodeSelfDelimiting q).2)) =
              some (Encodable.encode x'))) = true) ↔
      (((condKPlain x' y').toNat : ℝ) <
        -Real.logb 2 (pairCondProb (pkDistQ M) x' y') - Real.logb 2 (Li : ℝ))) := by
  classical
  intro num den M Li hnum_pos hnum_le hden_le
  have hden_pos : 0 < den := lt_of_lt_of_le hnum_pos hnum_le
  have hLi_pos : 0 < Li := Nat.mul_pos (Nat.mul_pos (by omega)
    (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))) (pow_pos (by omega) _)
  have hpair_eq : pairCondProb (pkDistQ M) x' y' = (num : ℝ) / (den : ℝ) :=
    pairCondProb_pkDistQ_eq n t x' y'
  have hlog_eq : -Real.logb 2 (pairCondProb (pkDistQ M) x' y') - Real.logb 2 (Li : ℝ) =
      Real.logb 2 ((den : ℝ) / ((num : ℝ) * (Li : ℝ))) := by
    have hn' : (num : ℝ) ≠ 0 := by positivity
    have hd' : (den : ℝ) ≠ 0 := by positivity
    have hl' : (Li : ℝ) ≠ 0 := by positivity
    rw [hpair_eq, Real.logb_div hn' hd',
      Real.logb_div hd' (mul_pos (by positivity) (by positivity)).ne',
      Real.logb_mul hn' hl']
    ring
  have hden_pow : den < 2 ^ (pkExactDen n t + 10) :=
    lt_of_le_of_lt (hden_le.trans Nat.lt_two_pow_self.le)
      (Nat.pow_lt_pow_right (by omega) (by omega))
  constructor
  · rintro ⟨s, hs⟩
    rw [Bool.and_eq_true, List.any_eq_true] at hs
    rcases hs.2 with ⟨q, _, hq⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
    have heval : Encodable.encode x' ∈
        (Denumerable.ofNat Nat.Partrec.Code ((decodeSelfDelimiting q).1.foldr Nat.bit 0)).eval
          (Nat.pair (Encodable.encode y') (Encodable.encode (decodeSelfDelimiting q).2)) :=
      Nat.Partrec.Code.evaln_sound hq.2
    have hprod := condUniversal_produces_iff.mpr heval
    have hle_q : (condKPlain x' y').toNat ≤ q.length := by
      rw [condKPlain_toNat_eq_condUniversal]
      have h1 : ((condUniversal (Encodable.encode y')).complexity (Encodable.encode x') : ℕ∞) =
          (condUniversal (Encodable.encode y')).ecomplexity (Encodable.encode x') :=
        natCast_complexity (ecomplexity_condUniversal_ne_top _ _)
      exact_mod_cast h1.symm ▸ ecomplexity_le_length hprod
    have hlt_nat : 2 ^ (condKPlain x' y').toNat * num * Li < den :=
      lt_of_le_of_lt
        (Nat.mul_le_mul_right Li
          (Nat.mul_le_mul_right num (Nat.pow_le_pow_right (by omega) hle_q)))
        hq.1
    have hlt_r : (2 : ℝ) ^ (condKPlain x' y').toNat < (den : ℝ) / ((num : ℝ) * (Li : ℝ)) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < num * Li)]
      exact_mod_cast (by simpa [mul_assoc] using hlt_nat :
        2 ^ (condKPlain x' y').toNat * (num * Li) < den)
    rw [hlog_eq]
    have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt_r
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  · intro hlt
    rw [hlog_eq] at hlt
    have h1 : (2 : ℝ) ^ ((condKPlain x' y').toNat : ℝ) <
        (2 : ℝ) ^ Real.logb 2 ((den : ℝ) / ((num : ℝ) * (Li : ℝ))) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast,
      lt_div_iff₀ (by positivity : (0 : ℝ) < num * Li)] at h1
    have hlt_nat : 2 ^ (condKPlain x' y').toNat * num * Li < den := by
      exact_mod_cast (by linarith : (2 : ℝ) ^ (condKPlain x' y').toNat * num * Li < den)
    have hne := condKPlain_ne_top x' y'
    obtain ⟨q, hq_prod, hq_len⟩ :=
      DescriptionMethod.exists_length_eq_ecomplexity (M := condUniversal (Encodable.encode y'))
        (x := Encodable.encode x') (by simpa [condKPlain_eq] using hne)
    have hq_len' : q.length = (condKPlain x' y').toNat := by
      rw [← ENat.natCast_inj, ENat.natCast_toNat hne, hq_len]
      rfl
    have hq_lt_pow : q.length ≤ pkExactDen n t + 10 := by
      have hpow : 2 ^ q.length < 2 ^ (pkExactDen n t + 10) := by
        have : 2 ^ q.length ≤ 2 ^ q.length * num * Li :=
          Nat.le_mul_of_pos_right _ hLi_pos |>.trans' (Nat.le_mul_of_pos_right _ hnum_pos)
        exact lt_of_le_of_lt (this.trans (hq_len' ▸ hlt_nat).le) hden_pow
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow |>.le
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp (condUniversal_produces_iff.mp hq_prod)
    refine ⟨s, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    refine ⟨hnum_pos, q, mem_allBitsUpToQ_iff.mpr hq_lt_pow, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hq_len' ▸ hlt_nat, hs⟩

private lemma real_clog_succ_le_logb_add_two (m : ℕ) :
    ((Nat.clog 2 (m + 2) + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((m + 2 : ℕ) : ℝ) + 2 := by
  have hclog_pos : 1 ≤ Nat.clog 2 (m + 2) := by
    by_contra h0
    have hcz : Nat.clog 2 (m + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) (m + 2)
    rw [hcz, pow_zero] at hle
    omega
  have hlt : 2 ^ (Nat.clog 2 (m + 2) - 1) < m + 2 := by
    by_contra hge
    push Not at hge
    have h1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hge
    omega
  have hltr : ((2 : ℝ) ^ (Nat.clog 2 (m + 2) - 1)) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hlt
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hltr
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Nat.cast_sub hclog_pos, Nat.cast_one] at hlog
  push_cast at hlog ⊢
  linarith

private lemma soiCoding_pkDistQ_bound (p_avg : Polynomial ℕ) (b_inc d : ℕ)
    (hp_avg_ge : ∀ m, 2 ≤ p_avg.eval m)
    (hp_avg_spec : ∀ n k : ℕ, 1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
      (((pkDistQ n).map fun xy =>
        decide (condRK (p_avg.eval (n + k)) xy.1 xy.2 ≠ ⊤ ∧
          ((condRK (p_avg.eval (n + k)) xy.1 xy.2).toNat : ℝ) ≤
            -Real.logb 2 (pairCondProb (pkDistQ n) xy.1 xy.2) +
              Real.logb 2 ((p_avg.eval (n + k) : ℕ) : ℝ))) true).toReal)
    (hb_inc : ∀ (n : ℕ) (D : PMF (List Bool × List Bool)),
      (∀ xy ∈ D.support, xy.1.length = n ∧ xy.2.length = n) →
      ∀ (α : ℝ),
        (((D.map fun xy => decide (((condKPlain xy.1 xy.2).toNat : ℝ) <
          -Real.logb 2 (pairCondProb D xy.1 xy.2) - α)) true).toReal) ≤
            ((n + 2 : ℕ) : ℝ) ^ b_inc / (2 : ℝ) ^ α)
    (t n α : ℕ) (hα : α < n) (hnt : n ≤ t) :
    ∑ xy : BitString n × BitString n,
      (@ite ℝ (∃ s, soiCheckBad p_avg b_inc d t n α (List.ofFn xy.1) (List.ofFn xy.2) s = true)
        (Classical.propDecidable _)
        ((pkDistQ (Nat.pair (n + 1) t)
          (padBits (Nat.pair (n + 1) t) (List.ofFn xy.1),
           padBits (Nat.pair (n + 1) t) (List.ofFn xy.2))).toReal *
          (soiKParam d α t : ℝ))
        0) ≤ 1 := by
  classical
  have _ := hα
  have _ := hnt
  let kParam := soiKParam d
  let Tavg := soiTavg p_avg d
  let Lincomp := soiLincomp b_inc d
  let checkBad1 := soiCheckBad1 p_avg d
  let checkBad2 := soiCheckBad2 b_inc d
  let checkBad := soiCheckBad p_avg b_inc d
  let weight : ℕ → ℕ → ℕ → ℕ := fun t _ α => kParam α t
  have hweight_pos : ∀ t n α, 0 < weight t n α := fun t n α =>
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hcheck1_iff := soiCoding_checkBad1_iff p_avg d hp_avg_ge
  have hcheck2_iff := soiCoding_checkBad2_iff b_inc d
  set M := Nat.pair (n + 1) t
  let padBS : BitString n × BitString n → List Bool × List Bool := fun xy =>
    (padBits M (List.ofFn xy.1), padBits M (List.ofFn xy.2))
  have hinj : Function.Injective padBS := by
    intro a b hab
    have h1 := congrArg (fun p : List Bool × List Bool => p.1.take n) hab
    have h2 := congrArg (fun p : List Bool × List Bool => p.2.take n) hab
    dsimp only [padBS] at h1 h2
    have ha1 : (padBits M (List.ofFn a.1)).take n = List.ofFn a.1 := by
      calc (padBits M (List.ofFn a.1)).take n
          = (padBits M (List.ofFn a.1)).take (List.ofFn a.1).length := by rw [List.length_ofFn]
        _ = List.ofFn a.1 := take_padBits
    have hb1 : (padBits M (List.ofFn b.1)).take n = List.ofFn b.1 := by
      calc (padBits M (List.ofFn b.1)).take n
          = (padBits M (List.ofFn b.1)).take (List.ofFn b.1).length := by rw [List.length_ofFn]
        _ = List.ofFn b.1 := take_padBits
    have ha2 : (padBits M (List.ofFn a.2)).take n = List.ofFn a.2 := by
      calc (padBits M (List.ofFn a.2)).take n
          = (padBits M (List.ofFn a.2)).take (List.ofFn a.2).length := by rw [List.length_ofFn]
        _ = List.ofFn a.2 := take_padBits
    have hb2 : (padBits M (List.ofFn b.2)).take n = List.ofFn b.2 := by
      calc (padBits M (List.ofFn b.2)).take n
          = (padBits M (List.ofFn b.2)).take (List.ofFn b.2).length := by rw [List.length_ofFn]
        _ = List.ofFn b.2 := take_padBits
    rw [ha1, hb1] at h1
    rw [ha2, hb2] at h2
    exact Prod.ext (List.ofFn_injective h1) (List.ofFn_injective h2)
  let badEv1 : List Bool × List Bool → Prop := fun xy' =>
    ¬ (condRK (Tavg t n α) xy'.1 xy'.2 ≠ ⊤ ∧
      ((condRK (Tavg t n α) xy'.1 xy'.2).toNat : ℝ) ≤
        -Real.logb 2 (pairCondProb (pkDistQ M) xy'.1 xy'.2) +
          Real.logb 2 ((Tavg t n α : ℕ) : ℝ))
  let badEv2 : List Bool × List Bool → Prop := fun xy' =>
    ((condKPlain xy'.1 xy'.2).toNat : ℝ) <
      -Real.logb 2 (pairCondProb (pkDistQ M) xy'.1 xy'.2) -
        Real.logb 2 ((Lincomp t n α : ℕ) : ℝ)
  have hbad1_prob : (((pkDistQ M).map fun xy' => decide (badEv1 xy')) true).toReal ≤
      1 / (2 * (kParam α t : ℝ)) := by
    have hk_ge : 1 ≤ 2 * kParam α t := by
      have := Nat.mul_pos (pow_pos (by omega : 0 < 2) α) (pow_pos (by omega : 0 < t + 2) d)
      dsimp only [kParam, soiKParam]; omega
    have havg := hp_avg_spec M (2 * kParam α t - 1)
    rw [show ((2 * kParam α t - 1 + 1 : ℕ) : ℝ) = 2 * (kParam α t : ℝ) by
      exact_mod_cast Nat.sub_add_cancel hk_ge] at havg
    have hcomp := Probability.PMF.map_not_true (pkDistQ M) fun xy' => decide (badEv1 xy')
    have hmap_eq : ((pkDistQ M).map fun xy' =>
        decide (condRK (Tavg t n α) xy'.1 xy'.2 ≠ ⊤ ∧
          ((condRK (Tavg t n α) xy'.1 xy'.2).toNat : ℝ) ≤
            -Real.logb 2 (pairCondProb (pkDistQ M) xy'.1 xy'.2) +
              Real.logb 2 ((Tavg t n α : ℕ) : ℝ))) =
        ((pkDistQ M).map fun xy' => !decide (badEv1 xy')) := by
      congr 1; funext xy'
      by_cases h : condRK (Tavg t n α) xy'.1 xy'.2 ≠ ⊤ ∧
          ((condRK (Tavg t n α) xy'.1 xy'.2).toNat : ℝ) ≤
            -Real.logb 2 (pairCondProb (pkDistQ M) xy'.1 xy'.2) +
              Real.logb 2 ((Tavg t n α : ℕ) : ℝ)
      · dsimp only [badEv1]
        rw [decide_eq_true h, decide_eq_false (not_not.mpr h), Bool.not_false]
      · dsimp only [badEv1]
        rw [decide_eq_false h, decide_eq_true h, Bool.not_true]
    have hTa_def : Tavg t n α = p_avg.eval (M + (2 * kParam α t - 1)) := rfl
    simp_rw [← hTa_def] at havg
    rw [hmap_eq, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one] at havg
    linarith
  have hbad2_prob : (((pkDistQ M).map fun xy' => decide (badEv2 xy')) true).toReal ≤
      1 / (2 * (kParam α t : ℝ)) := by
    have hinc := hb_inc M (pkDistQ M) (polySamplablePair_pkDistQ.support_len M)
      (Real.logb 2 ((Lincomp t n α : ℕ) : ℝ))
    have hLi_pos : (0 : ℝ) < (Lincomp t n α : ℝ) := by
      have : 0 < Lincomp t n α := Nat.mul_pos (Nat.mul_pos (by omega)
        (Nat.mul_pos (pow_pos (by omega) α) (pow_pos (by omega) d))) (pow_pos (by omega) b_inc)
      exact_mod_cast this
    rw [Real.rpow_logb (by norm_num) (by norm_num) hLi_pos] at hinc
    refine hinc.trans (le_of_eq ?_)
    have hM2 : ((M + 2 : ℕ) : ℝ) ^ b_inc ≠ 0 := by positivity
    have hk : (kParam α t : ℝ) ≠ 0 := by
      have : 0 < kParam α t := Nat.mul_pos (pow_pos (by omega) α) (pow_pos (by omega) d)
      positivity
    dsimp only [Lincomp, soiLincomp, kParam, soiKParam, M]
    push_cast
    field_simp [hM2, hk]
  have hcheck_imp : ∀ xy : BitString n × BitString n,
      (∃ s, checkBad t n α (List.ofFn xy.1) (List.ofFn xy.2) s = true) →
      (padBS xy ∈ (pkDistQ M).support ∧ (badEv1 (padBS xy) ∨ badEv2 (padBS xy))) := by
    intro xy ⟨s, hs⟩
    dsimp only [checkBad, soiCheckBad] at hs
    rw [Bool.or_eq_true] at hs
    have hnum_pos : 0 < pkExactNum n t (padBS xy).1 (padBS xy).2 := by
      rcases hs with h1 | h2
      · dsimp only [checkBad1, soiCheckBad1] at h1
        rw [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.1
      · dsimp only [checkBad2, soiCheckBad2] at h2
        rw [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact h2.1
    have hsupp : padBS xy ∈ (pkDistQ M).support := by
      rw [PMF.mem_support_iff]
      intro h0
      have h1 : ((pkDistQ M) (padBS xy)).toReal = 0 := by simp [h0]
      rw [pkDistQ_toReal_eq] at h1
      have hden0 : (pkExactDen n t : ℝ) ≠ 0 := by exact_mod_cast (pkExactDen_pos n t).ne'
      have hnum0 : (pkExactNum n t (padBS xy).1 (padBS xy).2 : ℝ) = 0 :=
        (div_eq_zero_iff.mp h1).resolve_right hden0
      have : pkExactNum n t (padBS xy).1 (padBS xy).2 = 0 := by exact_mod_cast hnum0
      omega
    have hle_marg : pkDistQ M (padBS xy) ≤ (pkDistQ M).map Prod.snd (padBS xy).2 := by
      rw [PMF.map_apply]
      have h1 : pkDistQ M (padBS xy) =
          @ite ℝ≥0∞ ((padBS xy).2 = (padBS xy).2) (Classical.propDecidable _)
            (pkDistQ M (padBS xy)) 0 := by simp
      rw [h1]
      exact le_tsum (fun a => @ite ℝ≥0∞ ((padBS xy).2 = a.2) (Classical.propDecidable _)
        (pkDistQ M a) 0) (padBS xy)
    have hnum_le_den : pkExactNum n t (padBS xy).1 (padBS xy).2 ≤
        pkExactSndNum n t (padBS xy).2 := by
      have h1 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_marg
      rw [pkDistQ_toReal_eq, pkDistQ_snd_toReal_eq] at h1
      have hden0 : (0 : ℝ) < pkExactDen n t := by exact_mod_cast pkExactDen_pos n t
      exact_mod_cast (div_le_div_iff_of_pos_right hden0).mp h1
    have hden_le_max : pkExactSndNum n t (padBS xy).2 ≤ pkExactDen n t := by
      have h1 : (((pkDistQ M).map Prod.snd) (padBS xy).2).toReal ≤ 1 :=
        PMF.toReal_apply_le_one _ _
      rw [pkDistQ_snd_toReal_eq] at h1
      have hden0 : (0 : ℝ) < pkExactDen n t := by exact_mod_cast pkExactDen_pos n t
      exact_mod_cast (div_le_one hden0).mp h1
    refine ⟨hsupp, ?_⟩
    rcases hs with h1 | h2
    · exact Or.inl ((hcheck1_iff t n α (padBS xy).1 (padBS xy).2 hnum_pos hnum_le_den
        hden_le_max).mpr h1).2
    · exact Or.inr ((hcheck2_iff t n α (padBS xy).1 (padBS xy).2 hnum_pos hnum_le_den
        hden_le_max).mp ⟨s, h2⟩)
  let S_img : Finset (List Bool × List Bool) :=
    (Finset.univ.filter fun xy : BitString n × BitString n =>
      ∃ s, checkBad t n α (List.ofFn xy.1) (List.ofFn xy.2) s = true).image padBS
  have hsum_img :
      (∑ xy : BitString n × BitString n,
        if ∃ s, checkBad t n α (List.ofFn xy.1) (List.ofFn xy.2) s = true then
          (pkDistQ M (padBS xy)).toReal * (weight t n α : ℝ)
        else 0) =
      (∑ xy' ∈ S_img, (pkDistQ M xy').toReal) * (weight t n α : ℝ) := by
    rw [Finset.sum_mul, Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.sum_filter]
  have hsum_prob_le : ∑ xy' ∈ S_img, (pkDistQ M xy').toReal ≤
      (((pkDistQ M).map fun xy' => decide (badEv1 xy' ∨ badEv2 xy')) true).toReal := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun xy' hxy' => ?_))
      (Summable.sum_le_tsum S_img (fun _ _ => ENNReal.toReal_nonneg) ?_)
    · rcases Finset.mem_image.mp hxy' with ⟨xy, hxy_f, rfl⟩
      have hor := (hcheck_imp xy (Finset.mem_filter.mp hxy_f).2).2
      simp [hor]
    · exact (Cslib.Probability.PMF.summable_toReal _).of_nonneg_of_le
        (fun _ => ENNReal.toReal_nonneg) fun xy' => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hunion_le :
      (((pkDistQ M).map fun xy' => decide (badEv1 xy' ∨ badEv2 xy')) true).toReal ≤
      (((pkDistQ M).map fun xy' => decide (badEv1 xy')) true).toReal +
      (((pkDistQ M).map fun xy' => decide (badEv2 xy')) true).toReal := by
    have henn : ((pkDistQ M).map fun xy' => decide (badEv1 xy' ∨ badEv2 xy')) true ≤
        ((pkDistQ M).map fun xy' => decide (badEv1 xy')) true +
        ((pkDistQ M).map fun xy' => decide (badEv2 xy')) true := by
      simp only [PMF.map_apply]
      rw [← tsum_add]
      refine tsum_le_tsum fun xy' => ?_
      by_cases h1 : badEv1 xy' <;> by_cases h2 : badEv2 xy' <;> simp [h1, h2]
    calc (((pkDistQ M).map fun xy' => decide (badEv1 xy' ∨ badEv2 xy')) true).toReal
        ≤ (((pkDistQ M).map fun xy' => decide (badEv1 xy')) true +
            ((pkDistQ M).map fun xy' => decide (badEv2 xy')) true).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
            PMF.apply_ne_top _ _⟩)
            henn
      _ = _ := ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hw_nonneg : 0 ≤ (weight t n α : ℝ) := Nat.cast_nonneg _
  have hprob_le : ∑ xy' ∈ S_img, (pkDistQ M xy').toReal ≤ 1 / (kParam α t : ℝ) := by
    have : 1 / (2 * (kParam α t : ℝ)) + 1 / (2 * (kParam α t : ℝ)) = 1 / (kParam α t : ℝ) := by
      have hk : (kParam α t : ℝ) ≠ 0 := by exact_mod_cast (hweight_pos t n α).ne'
      field_simp [hk]; ring
    linarith [hsum_prob_le, hunion_le, hbad1_prob, hbad2_prob]
  rw [hsum_img]
  calc (∑ xy' ∈ S_img, (pkDistQ M xy').toReal) * (weight t n α : ℝ)
      ≤ (1 / (kParam α t : ℝ)) * (kParam α t : ℝ) := mul_le_mul_of_nonneg_right hprob_le hw_nonneg
    _ = 1 := by
      have hk : (kParam α t : ℝ) ≠ 0 := by exact_mod_cast (hweight_pos t n α).ne'
      field_simp [hk]

theorem lemma_codingAvgToWorst (hAvg : AEAvgCoding) : AEWorstCodingCD := by
  classical
  obtain ⟨p_avg, hp_avg_ge, hp_avg_spec⟩ := hAvg polySamplablePair_pkDistQ
  obtain ⟨b_inc, hb_inc⟩ := incompressible_condKPlain_joint
  obtain ⟨pUnp, cUnp, hpUnp_ge, hpUnp_mono, hunp_spec⟩ := exists_condRKAt_unpadBits
  obtain ⟨pLen, cLen, hpLen_ge, hpLen_mono, hlen_spec⟩ := exists_condRKAt_le_length_add
  obtain ⟨c_cpad, hc_cpad⟩ := exists_condKPlain_padBits_le
  obtain ⟨c_avg, d_avg, hp_avg_bd⟩ := (ComputableInPolyTime.unary_eval p_avg).polyBounded.exists_le
  obtain ⟨c_unp, d_unp, hp_unp_bd⟩ := (ComputableInPolyTime.unary_eval pUnp).polyBounded.exists_le
  let d : ℕ := b_inc + 20
  let pkS : ℕ → ℕ → ℕ := soiPkS
  let kParam : ℕ → ℕ → ℕ := soiKParam d
  let Tavg : ℕ → ℕ → ℕ → ℕ := soiTavg p_avg d
  let Bmax : ℕ → ℕ → ℕ → ℕ := soiBmax p_avg d
  let Lincomp : ℕ → ℕ → ℕ → ℕ := soiLincomp b_inc d
  let checkBad1 : ℕ → ℕ → ℕ → List Bool → List Bool → Bool := soiCheckBad1 p_avg d
  let checkBad2 : ℕ → ℕ → ℕ → List Bool → List Bool → ℕ → Bool := soiCheckBad2 b_inc d
  let checkBad : ℕ → ℕ → ℕ → List Bool → List Bool → ℕ → Bool := soiCheckBad p_avg b_inc d
  let weight : ℕ → ℕ → ℕ → ℕ := fun t _ α => kParam α t
  have hweight_comp : Computable (fun a : (ℕ × ℕ) × ℕ => weight a.1.1 a.1.2 a.2) :=
    ((computable_soiKParam d).comp (Computable.pair Computable.snd
      (Computable.fst.comp Computable.fst))).of_eq fun _ => rfl
  have hweight_pos : ∀ t n α, 0 < weight t n α := fun t n α =>
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hcheck_comp : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) =>
      checkBad a.1.1.1 a.1.1.2 a.1.2 a.2.1.1 a.2.1.2 a.2.2) :=
    computable_soiCheckBad p_avg b_inc d
  have hcheck_mono : ∀ t n α x y s, checkBad t n α x y s = true →
      checkBad t n α x y (s + 1) = true := by
    intro t n α x y s h
    dsimp only [checkBad, soiCheckBad] at h ⊢
    rw [Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ?_
      dsimp only [soiCheckBad2] at h2 ⊢
      rw [Bool.and_eq_true] at h2 ⊢
      refine ⟨h2.1, ?_⟩
      rw [List.any_eq_true] at h2 ⊢
      rcases h2.2 with ⟨q, hq_mem, hq_b⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq_b
      refine ⟨q, hq_mem, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hq_b.1, Nat.Partrec.Code.evaln_mono (Nat.le_succ s) hq_b.2⟩
  have hcheck1_iff := soiCoding_checkBad1_iff p_avg d hp_avg_ge
  have hcheck2_iff := soiCoding_checkBad2_iff b_inc d
  have hbound := soiCoding_pkDistQ_bound p_avg b_inc d hp_avg_ge hp_avg_spec hb_inc
  obtain ⟨c₁, hc₁⟩ := exists_kPlain_le_neg_logb_pkDistQ_of_checkBad
    hweight_comp hweight_pos hcheck_comp hcheck_mono hbound
  intro D hD
  obtain ⟨c_D, hc_D⟩ := exists_condKPlain_le_neg_logb_of_computablePairDist hD
  have hc_S : ∃ C_S : ℕ, 1 ≤ C_S ∧ ∀ t n, n ≤ t → pkS t n ≤ C_S * (t + 2) := by
    refine ⟨8 * (pkKPlainLenConst + 8), by omega, fun t n hnt => ?_⟩
    have hbd_le : pkBound (Nat.pair (n + 1) t) ≤ 4 * (t + 2) + pkKPlainLenConst + 3 := by
      rw [pkBound_spec]; omega
    have hdy_le : pkS t n ≤ 2 * pkBound (Nat.pair (n + 1) t) + 2 := by
      dsimp only [pkS, soiPkS, dyadicSize]
      rcases Nat.eq_zero_or_pos (pkBound (Nat.pair (n + 1) t)) with hz | hpos
      · simp [hz]
      · rw [pow_succ']
        have := Nat.pow_log_le_self 2 hpos.ne'
        omega
    calc pkS t n ≤ 2 * (4 * (t + 2) + pkKPlainLenConst + 3) + 2 := by omega
      _ ≤ 8 * (pkKPlainLenConst + 8) * (t + 2) := by nlinarith
  obtain ⟨C_S, hCS_pos, hCS⟩ := hc_S
  let tCut : ℕ := 2 ^ (c₁ + Nat.clog 2 C_S + 2)
  let c_T : ℕ := c_unp + d_unp * (c_avg + 2 + d_avg * d + 2 * d_avg + 6) +
    (c_avg + 2 + d_avg * d + 2 * d_avg + 6)
  obtain ⟨c_L_poly, d_L_poly, hLen_bd⟩ :=
    (ComputableInPolyTime.unary_eval pLen).polyBounded.exists_le
  let c_small : ℕ := tCut + cLen + c_L_poly + 2 * d_L_poly + 4
  let c_out : ℕ := cUnp * (c_T + 2) + c_T + (d + 5 * b_inc + 1) + 3 + c_cpad + c_D + c_small + 1
  let c : ℕ := max 1 (max c_T c_out)
  have hc_pos_le : 1 ≤ c := Nat.le_max_left _ _
  have hc_T_le : c_T ≤ c := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hc_out_le : c_out ≤ c := le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hc_small_le : c_small ≤ c_out := by
    dsimp only [c_out]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hc_L_le : c_L_poly + d_L_poly + d_L_poly ≤ c := by
    refine le_trans ?_ (hc_small_le.trans hc_out_le)
    calc c_L_poly + d_L_poly + d_L_poly
        = c_L_poly + 2 * d_L_poly := by rw [Nat.add_assoc, ← two_mul]
      _ ≤ tCut + cLen + c_L_poly + 2 * d_L_poly :=
          Nat.add_le_add_right (Nat.le_add_left _ _) _
      _ ≤ c_small := Nat.le_add_right _ _
  have hc_clen : cLen + 1 ≤ c := by
    refine le_trans ?_ (hc_small_le.trans hc_out_le)
    have h1 : cLen ≤ tCut + cLen + c_L_poly + 2 * d_L_poly :=
      (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact Nat.add_le_add h1 (by decide)
  have hc_tcut : tCut + cLen ≤ c := by
    refine le_trans ?_ (hc_small_le.trans hc_out_le)
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  refine ⟨c, hc_pos_le, fun n t α x y hnt hxy hcd => ?_⟩
  have hsupp_len : x.length = n ∧ y.length = n := hD.support_len n (x, y) hxy
  have hDxy_pos : 0 < (D n (x, y)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hxy) (PMF.apply_ne_top _ _)
  have hDxy_le_marg : (D n (x, y)).toReal ≤ ((D n).map Prod.snd y).toReal := by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [PMF.map_apply]
    have h1 : D n (x, y) =
        @ite ℝ≥0∞ (y = (x, y).2) (Classical.propDecidable _) (D n (x, y)) 0 := by simp
    rw [h1]
    exact le_tsum (fun a => @ite ℝ≥0∞ (y = a.2) (Classical.propDecidable _) (D n a) 0) (x, y)
  have hD_cond_pos : 0 < pairCondProb (D n) x y :=
    div_pos hDxy_pos (lt_of_lt_of_le hDxy_pos hDxy_le_marg)
  have hD_cond_le1 : pairCondProb (D n) x y ≤ 1 :=
    (div_le_one (lt_of_lt_of_le hDxy_pos hDxy_le_marg)).mpr hDxy_le_marg
  have hD_neglog_nonneg : 0 ≤ -Real.logb 2 (pairCondProb (D n) x y) := by
    have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hD_cond_pos.le hD_cond_le1
    linarith
  let T : ℕ := (2 ^ α * (t + 2)) ^ c
  have hLen_le_T : pLen.eval (x.length + y.length) ≤ T := by
    have h1 := hLen_bd (x.length + y.length)
    have h2 : (encUnary (x.length + y.length)).length + 1 = x.length + y.length + 1 := by
      simp [encUnary_apply]
    rw [h2] at h1
    have hxy_le : x.length + y.length + 1 ≤ 2 * (t + 2) := by omega
    have hp1 : pLen.eval (x.length + y.length) ≤ c_L_poly * (2 * (t + 2)) ^ d_L_poly :=
      h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy_le _))
    have h2t : 2 ≤ t + 2 := by omega
    have hbase : t + 2 ≤ 2 ^ α * (t + 2) := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    calc pLen.eval (x.length + y.length)
        ≤ c_L_poly * (2 ^ d_L_poly * (t + 2) ^ d_L_poly) := by
          simpa [Nat.mul_pow] using hp1
      _ ≤ (t + 2) ^ c_L_poly * ((t + 2) ^ d_L_poly * (t + 2) ^ d_L_poly) := by
          have hc1 : c_L_poly ≤ 2 ^ c_L_poly := Nat.lt_two_pow_self.le
          have hc2 : 2 ^ c_L_poly ≤ (t + 2) ^ c_L_poly := Nat.pow_le_pow_left h2t _
          have hc3 : 2 ^ d_L_poly ≤ (t + 2) ^ d_L_poly := Nat.pow_le_pow_left h2t _
          exact Nat.mul_le_mul (hc1.trans hc2) (Nat.mul_le_mul_right _ hc3)
      _ = (t + 2) ^ (c_L_poly + d_L_poly + d_L_poly) := by ring
      _ ≤ (t + 2) ^ c := Nat.pow_le_pow_right (by omega) hc_L_le
      _ ≤ T := Nat.pow_le_pow_left hbase c
  by_cases htriv : n ≤ α ∨ t ≤ tCut
  · have hrk : condRK T x y ≤ (x.length + cLen : ℕ) :=
      (condRKAt_mono_lam (by norm_num : (2 / 3 : ℝ) ≤ 1) T x y).trans (hlen_spec x y T hLen_le_T)
    have hne : condRK T x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hrk
    have htoNat : (condRK T x y).toNat ≤ n + cLen := by
      rw [← hsupp_len.1, ← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hrk
    refine ⟨hne, ?_⟩
    have hle_c : ((condRK T x y).toNat : ℝ) ≤ (c : ℝ) * (Real.logb 2 ((t + 2 : ℕ) : ℝ) +
        (α : ℝ) + 1) := by
      rcases htriv with hnα | htcut
      · have h1 : ((condRK T x y).toNat : ℝ) ≤ (α : ℝ) + (cLen : ℝ) := by
          exact_mod_cast (htoNat.trans (by omega : n + cLen ≤ α + cLen))
        have hlog_ge : 1 ≤ Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
          have : (2 : ℝ) ≤ (t + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ t + 2)
          have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
          rwa [Real.logb_self_eq_one (by norm_num)] at this
        have hc_pos : (0 : ℝ) ≤ c := Nat.cast_nonneg c
        have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
        have hmul : (c : ℝ) * (1 + (α : ℝ) + 1) ≤
            (c : ℝ) * (Real.logb 2 ((t + 2 : ℕ) : ℝ) + (α : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_pos
        have hcr : (cLen : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hc_clen
        have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc_pos_le
        nlinarith
      · have h1 : (condRK T x y).toNat ≤ tCut + cLen := htoNat.trans (by omega)
        have hlog_ge : 1 ≤ Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
          have : (2 : ℝ) ≤ (t + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ t + 2)
          have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
          rwa [Real.logb_self_eq_one (by norm_num)] at this
        have hc_pos : (0 : ℝ) ≤ c := Nat.cast_nonneg c
        have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
        have hmul : (c : ℝ) * 1 ≤ (c : ℝ) * (Real.logb 2 ((t + 2 : ℕ) : ℝ) + (α : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_pos
        have h1_r : ((condRK T x y).toNat : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1.trans hc_tcut
        linarith
    linarith
  · push Not at htriv
    obtain ⟨hα_lt_n, htcut_lt⟩ := htriv
    let M := Nat.pair (n + 1) t
    let z := encPair encBits encBits (x, y)
    let x' := padBits M x
    let y' := padBits M y
    have hM_le : M ≤ 4 * (t + 2) ^ 2 := by
      have h1 : M ≤ (n + 1 + t + 1) ^ 2 := by
        dsimp only [M, Nat.pair]; split_ifs <;> nlinarith
      have h2 : n + 1 + t + 1 ≤ 2 * (t + 2) := by omega
      calc M ≤ (2 * (t + 2)) ^ 2 := h1.trans (Nat.pow_le_pow_left h2 2)
        _ = 4 * (t + 2) ^ 2 := by ring
    have hz_len : z.length = 3 * n + 1 := by
      simp [z, encPair_apply, length_frame, hsupp_len.1, hsupp_len.2]; omega
    have hk_z_le : (kPlain z).toNat ≤ 3 * n + 1 + pkKPlainLenConst := by
      have h1 := kPlain_le_length_add_pkConst z
      have hne := kPlain_ne_top z
      rw [← hz_len, ← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact h1
    have hpk_ne : pkAt t z ≠ ⊤ := by
      intro htop
      rw [compDepth_eq] at hcd
      rw [htop] at hcd
      have hk_ne := kPlain_ne_top z
      have hsub : (⊤ : ℕ∞) - kPlain z = ⊤ := by
        rcases ENat.ne_top_iff_exists.mp hk_ne with ⟨m, hm⟩
        rw [← hm]; simp
      rw [hsub] at hcd
      simp at hcd
    have hpk_le : (pkAt t z).toNat ≤ (kPlain z).toNat + α := by
      have h1 : pkAt t z ≤ kPlain z + (α : ℕ∞) := by
        rw [compDepth_eq] at hcd
        exact tsub_le_iff_left.mp hcd |>.trans (by rw [add_comm])
      rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hpk_ne,
        ENat.natCast_toNat (kPlain_ne_top z)]
      exact h1
    have hpk_bd : (pkAt t z).toNat ≤ pkBound M := by
      rw [pkBound_spec]; omega
    have hq_lb := pkDistQ_ge_two_pow_neg_pkAt hsupp_len.1 hsupp_len.2 hpk_bd
      (by rw [ENat.natCast_toNat hpk_ne])
    have hq_pos : 0 < (pkDistQ M (x', y')).toReal := by
      have h1 : 0 < (2 : ℝ) / 3 * (1 / (pkS t n : ℝ)) * (1 / (2 : ℝ) ^ (pkAt t z).toNat) := by
        have : 0 < pkS t n := dyadicSize_pos _
        positivity
      exact lt_of_lt_of_le h1 hq_lb
    have hno_bad : ∀ s, checkBad t n α x y s = false := by
      intro s
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      have hk_bad := hc₁ t n α x y s hα_lt_n hnt hsupp_len.1 hsupp_len.2 htrue hq_pos
      have hneg_q : -Real.logb 2 (pkDistQ M (x', y')).toReal ≤
          ((pkAt t z).toNat : ℝ) + Real.logb 2 (pkS t n : ℝ) + 1 := by
        have hSpos : (0 : ℝ) < pkS t n := by exact_mod_cast dyadicSize_pos _
        have h23 : (2 : ℝ) / 3 * (1 / (pkS t n : ℝ)) * (1 / (2 : ℝ) ^ (pkAt t z).toNat) =
            (2 : ℝ) / 3 / ((pkS t n : ℝ) * (2 : ℝ) ^ (pkAt t z).toNat) := by ring
        have hpos_lhs : 0 < (2 : ℝ) / 3 * (1 / (pkS t n : ℝ)) * (1 / (2 : ℝ) ^ (pkAt t z).toNat)
          := by
          positivity
        have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_lhs hq_lb
        rw [h23, Real.logb_div (by norm_num) (by positivity),
          Real.logb_mul hSpos.ne' (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one] at hlog1
        have hlog32 : -Real.logb 2 (2 / 3 : ℝ) ≤ 1 := by
          rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
          have h1 : Real.logb 2 3 ≤ 2 := by
            have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
              (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
            rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
          linarith
        linarith
      have hlog_w : Real.logb 2 (weight t n α : ℝ) =
          (α : ℝ) + (d : ℝ) * Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
        dsimp only [weight, kParam, soiKParam]
        have h1 : ((2 ^ α * (t + 2) ^ d : ℕ) : ℝ) = (2 : ℝ) ^ α * ((t + 2 : ℕ) : ℝ) ^ d := by
          push_cast; ring
        rw [h1, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one]
      have hlog_S : Real.logb 2 (pkS t n : ℝ) ≤
          Real.logb 2 (C_S : ℝ) + Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
        have h1 : (pkS t n : ℝ) ≤ (C_S : ℝ) * ((t + 2 : ℕ) : ℝ) := by
          exact_mod_cast hCS t n hnt
        have hSpos : (0 : ℝ) < pkS t n := by exact_mod_cast dyadicSize_pos _
        have hCS_r : (0 : ℝ) < C_S := by exact_mod_cast hCS_pos
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hSpos h1
        rwa [Real.logb_mul hCS_r.ne' (by positivity)] at h2
      have hlog_CS : Real.logb 2 (C_S : ℝ) ≤ (Nat.clog 2 C_S : ℝ) := by
        have h1 : (C_S : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 C_S := by
          exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) C_S
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (by exact_mod_cast hCS_pos) h1
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
      have hlog_t_big : ((c₁ + Nat.clog 2 C_S + 2 : ℕ) : ℝ) ≤
          Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
        have h1 : (2 : ℝ) ^ (c₁ + Nat.clog 2 C_S + 2) ≤ ((t + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp [tCut] at htcut_lt; omega :
            2 ^ (c₁ + Nat.clog 2 C_S + 2) ≤ t + 2)
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
      have hpk_r : ((pkAt t z).toNat : ℝ) ≤ ((kPlain z).toNat : ℝ) + (α : ℝ) := by
        exact_mod_cast hpk_le
      have hlog_pos : 1 ≤ Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ (t + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ t + 2)
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
        rwa [Real.logb_self_eq_one (by norm_num)] at this
      have hcontra1 : (d : ℝ) * Real.logb 2 ((t : ℝ) + 2) ≤
          8 * Real.logb 2 ((t : ℝ) + 2) + ((c₁ : ℝ) + (Nat.clog 2 C_S : ℝ) + 1) := by
        dsimp only [M, z, x', y'] at hneg_q hk_bad hpk_r
        push_cast at hk_bad hneg_q hlog_w hlog_S hlog_pos hlog_t_big
        linarith
      have hcontra2 : ((c₁ : ℝ) + (Nat.clog 2 C_S : ℝ) + 2) ≤
          ((d : ℝ) - 8) * Real.logb 2 ((t : ℝ) + 2) := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) - 8 := by dsimp [d]; push_cast; linarith
        push_cast at hlog_pos hlog_t_big
        nlinarith
      linarith
    have hnum_pos : 0 < pkExactNum n t x' y' := by
      by_contra h0
      have hzero : pkExactNum n t x' y' = 0 := by omega
      have hq0 : (pkDistQ M (x', y')).toReal = 0 := by
        rw [pkDistQ_toReal_eq, hzero]; simp
      linarith
    have hle_marg : pkDistQ M (x', y') ≤ (pkDistQ M).map Prod.snd y' := by
      rw [PMF.map_apply]
      have h1 : pkDistQ M (x', y') =
          @ite ℝ≥0∞ (y' = (x', y').2) (Classical.propDecidable _) (pkDistQ M (x', y')) 0 := by simp
      rw [h1]
      exact le_tsum (fun a => @ite ℝ≥0∞ (y' = a.2) (Classical.propDecidable _) (pkDistQ M a) 0)
        (x', y')
    have hnum_le_den : pkExactNum n t x' y' ≤ pkExactSndNum n t y' := by
      have h1 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_marg
      rw [pkDistQ_toReal_eq, pkDistQ_snd_toReal_eq] at h1
      have hden0 : (0 : ℝ) < pkExactDen n t := by exact_mod_cast pkExactDen_pos n t
      exact_mod_cast (div_le_div_iff_of_pos_right hden0).mp h1
    have hden_le_max : pkExactSndNum n t y' ≤ pkExactDen n t := by
      have h1 : (((pkDistQ M).map Prod.snd) y').toReal ≤ 1 := PMF.toReal_apply_le_one _ _
      rw [pkDistQ_snd_toReal_eq] at h1
      have hden0 : (0 : ℝ) < pkExactDen n t := by exact_mod_cast pkExactDen_pos n t
      exact_mod_cast (div_le_one hden0).mp h1
    have hnb1 : checkBad1 t n α x y = false := by
      have h := hno_bad 0
      dsimp only [checkBad, soiCheckBad] at h
      exact (Bool.or_eq_false_iff.mp h).1
    have hnb2 : ∀ s, checkBad2 t n α x y s = false := fun s =>
      (Bool.or_eq_false_iff.mp (hno_bad s)).2
    have hgood_rk : condRK (Tavg t n α) x' y' ≠ ⊤ ∧
        ((condRK (Tavg t n α) x' y').toNat : ℝ) ≤
          -Real.logb 2 (pairCondProb (pkDistQ M) x' y') + Real.logb 2 ((Tavg t n α : ℕ) : ℝ) := by
      by_contra hnot
      have ht1 := (hcheck1_iff t n α x' y' hnum_pos hnum_le_den hden_le_max).mp ⟨hnum_pos, hnot⟩
      exact absurd (ht1.symm.trans hnb1) (by decide)
    have hgood_k : -Real.logb 2 (pairCondProb (pkDistQ M) x' y') -
          Real.logb 2 ((Lincomp t n α : ℕ) : ℝ) ≤
        ((condKPlain x' y').toNat : ℝ) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨s, hs⟩ := (hcheck2_iff t n α x' y' hnum_pos hnum_le_den hden_le_max).mpr hnot
      exact absurd (hs.symm.trans (hnb2 s)) (by decide)
    set B : ℕ := 2 ^ α * (t + 2)
    have hbase_ge : 2 ≤ B :=
      le_trans (by omega : 2 ≤ t + 2) (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
    have hM5 : M + 2 ≤ B ^ 5 := by
      have ht2 : (t + 2) ^ 2 ≤ B ^ 2 :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)) 2
      have h8 : 8 ≤ B ^ 3 := by
        have := Nat.pow_le_pow_left hbase_ge 3
        exact le_trans (by decide : 8 ≤ 2 ^ 3) this
      have ht2_ge : 2 ≤ 4 * (t + 2) ^ 2 := by
        have h1 : 1 ≤ (t + 2) ^ 2 := Nat.one_le_pow 2 (t + 2) (by omega)
        omega
      calc M + 2 ≤ 4 * (t + 2) ^ 2 + 2 := Nat.add_le_add_right hM_le 2
        _ ≤ 4 * (t + 2) ^ 2 + 4 * (t + 2) ^ 2 := Nat.add_le_add_left ht2_ge _
        _ = 8 * (t + 2) ^ 2 := by ring
        _ ≤ B ^ 3 * B ^ 2 := Nat.mul_le_mul h8 ht2
        _ = B ^ 5 := by ring
    have hB_pos : 0 < B := Nat.mul_pos (pow_pos (by omega) _) (by omega)
    have hTa_bd : Tavg t n α ≤ c_avg * B ^ (d_avg * d + 2 * d_avg + 1) := by
      have h1 := hp_avg_bd (M + (2 * kParam α t - 1))
      have henc : (encUnary (M + (2 * kParam α t - 1))).length + 1 =
          M + (2 * kParam α t - 1) + 1 := by simp [encUnary_apply]
      rw [henc] at h1
      have harg_le : M + (2 * kParam α t - 1) + 1 ≤ B ^ (d + 2) := by
        have hk_pos : 0 < kParam α t :=
          Nat.mul_pos (pow_pos (by omega) α) (pow_pos (by omega) d)
        have hk_le : kParam α t ≤ B ^ d := by
          dsimp only [kParam, soiKParam, B]
          rw [Nat.mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by dsimp [d]; omega) _)
        have h2k : 2 * kParam α t ≤ B ^ (d + 1) := by
          calc 2 * kParam α t ≤ B * B ^ d := Nat.mul_le_mul hbase_ge hk_le
            _ = B ^ (d + 1) := (pow_succ' _ _).symm
        have hsum_eq : M + (2 * kParam α t - 1) + 1 = M + 2 * kParam α t := by
          rw [Nat.add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ 2 * kParam α t)]
        have hsum_le : M + (2 * kParam α t - 1) + 1 ≤ B ^ 5 + B ^ (d + 1) := by
          rw [hsum_eq]
          exact Nat.add_le_add ((Nat.le_add_right M 2).trans hM5) h2k
        have h5d : 5 ≤ d + 1 := by dsimp [d]; omega
        have h5le : B ^ 5 ≤ B ^ (d + 1) := Nat.pow_le_pow_right hB_pos h5d
        calc M + (2 * kParam α t - 1) + 1
            ≤ B ^ (d + 1) + B ^ (d + 1) := hsum_le.trans (Nat.add_le_add_right h5le _)
          _ = 2 * B ^ (d + 1) := (two_mul _).symm
          _ ≤ B * B ^ (d + 1) := Nat.mul_le_mul_right _ hbase_ge
          _ = B ^ (d + 2) := (pow_succ' _ _).symm
      have hpow : (M + (2 * kParam α t - 1) + 1) ^ d_avg ≤ B ^ (d_avg * (d + 2)) := by
        simpa [← pow_mul, mul_comm d_avg _] using Nat.pow_le_pow_left harg_le d_avg
      have hexp : d_avg * (d + 2) ≤ d_avg * d + 2 * d_avg + 1 := by
        rw [Nat.mul_add, Nat.mul_comm d_avg 2]; exact Nat.le_succ _
      have hT_eq : Tavg t n α = p_avg.eval (M + (2 * kParam α t - 1)) := rfl
      rw [hT_eq]
      exact h1.trans (Nat.mul_le_mul_left c_avg (hpow.trans (Nat.pow_le_pow_right hB_pos hexp)))
    have hTaM_le :
        Tavg t n α + M + 2 ≤ (2 ^ α * (t + 2)) ^ (c_avg + 2 + d_avg * d + 2 * d_avg + 6) := by
      have h5 : 5 ≤ d_avg * d + 2 * d_avg + 5 := by omega
      have hsum : Tavg t n α + M + 2 ≤
          (c_avg + 1) * (2 ^ α * (t + 2)) ^ (d_avg * d + 2 * d_avg + 5) := by
        have h1 : Tavg t n α ≤ c_avg * (2 ^ α * (t + 2)) ^ (d_avg * d + 2 * d_avg + 5) :=
          hTa_bd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos (by omega)))
        have h2 : M + 2 ≤ (2 ^ α * (t + 2)) ^ (d_avg * d + 2 * d_avg + 5) :=
          hM5.trans (Nat.pow_le_pow_right hB_pos h5)
        calc Tavg t n α + M + 2 = Tavg t n α + (M + 2) := Nat.add_assoc _ _ _
          _ ≤ c_avg * (2 ^ α * (t + 2)) ^ (d_avg * d + 2 * d_avg + 5) +
              (2 ^ α * (t + 2)) ^ (d_avg * d + 2 * d_avg + 5) := Nat.add_le_add h1 h2
          _ = (c_avg + 1) * (2 ^ α * (t + 2)) ^ (d_avg * d + 2 * d_avg + 5) := by
              rw [Nat.add_mul, Nat.one_mul]
      have hca : c_avg + 1 ≤ (2 ^ α * (t + 2)) ^ (c_avg + 2) := by
        have h1 : c_avg + 1 ≤ 2 ^ (c_avg + 2) := by
          have := Nat.lt_two_pow_self (n := c_avg + 2); omega
        exact h1.trans (Nat.pow_le_pow_left hbase_ge _)
      calc Tavg t n α + M + 2
          ≤ B ^ (c_avg + 2) * B ^ (d_avg * d + 2 * d_avg + 5) :=
            hsum.trans (Nat.mul_le_mul_right _ hca)
        _ = B ^ (c_avg + 2 + d_avg * d + 2 * d_avg + 5) := by
            rw [← pow_add]; congr 1; ring
        _ ≤ B ^ (c_avg + 2 + d_avg * d + 2 * d_avg + 6) :=
            Nat.pow_le_pow_right hB_pos (Nat.le_succ _)
    have hT_unp_le : pUnp.eval (Tavg t n α + M) ≤ T := by
      have h1 := hp_unp_bd (Tavg t n α + M)
      have henc : (encUnary (Tavg t n α + M)).length + 1 = Tavg t n α + M + 1 := by
        simp [encUnary_apply]
      rw [henc] at h1
      have harg : (Tavg t n α + M + 1) ^ d_unp ≤
          B ^ (d_unp * (c_avg + 2 + d_avg * d + 2 * d_avg + 6)) := by
        have hle := Nat.pow_le_pow_left
          ((Nat.add_le_add_left (by decide : 1 ≤ 2) (Tavg t n α + M)).trans hTaM_le) d_unp
        simpa [← pow_mul, mul_comm d_unp _] using hle
      have hcu : c_unp ≤ B ^ c_unp :=
        (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hbase_ge _)
      have hc_le_T : c_unp + d_unp * (c_avg + 2 + d_avg * d + 2 * d_avg + 6) ≤ c :=
        (Nat.le_add_right _ _).trans hc_T_le
      calc pUnp.eval (Tavg t n α + M)
          ≤ c_unp * (Tavg t n α + M + 1) ^ d_unp := h1
        _ ≤ B ^ c_unp * B ^ (d_unp * (c_avg + 2 + d_avg * d + 2 * d_avg + 6)) :=
            Nat.mul_le_mul hcu harg
        _ = B ^ (c_unp + d_unp * (c_avg + 2 + d_avg * d + 2 * d_avg + 6)) := (pow_add _ _ _).symm
        _ ≤ B ^ c := Nat.pow_le_pow_right hB_pos hc_le_T
    have hM_ge_n : n ≤ M := Nat.le_trans (by omega : n ≤ n + 1) (Nat.left_le_pair (n + 1) t)
    have hunp_rk := hunp_spec (2 / 3) (Tavg t n α) T M n x y (by norm_num) hsupp_len.1 hM_ge_n
      (hsupp_len.2.symm ▸ hM_ge_n) hT_unp_le
    have hcond_ne : condRK T x y ≠ ⊤ := by
      have hrhs_ne : condRK (Tavg t n α) x' y' +
          (cUnp * (Nat.clog 2 (Tavg t n α + M + 2) + 1) : ℕ) ≠ ⊤ :=
        WithTop.add_ne_top.mpr ⟨hgood_rk.1, ENat.natCast_ne_top _⟩
      exact ne_top_of_le_ne_top hrhs_ne hunp_rk
    refine ⟨hcond_ne, ?_⟩
    have hunp_nat : (condRK T x y).toNat ≤
        (condRK (Tavg t n α) x' y').toNat + cUnp * (Nat.clog 2 (Tavg t n α + M + 2) + 1) := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hcond_ne,
        ENat.natCast_toNat hgood_rk.1]
      exact hunp_rk
    have hcpad_nat := hc_cpad M n x y hsupp_len.1 hsupp_len.2 hM_ge_n
    let L_val : ℝ := Real.logb 2 ((t + 2 : ℕ) : ℝ) + (α : ℝ) + 1
    have hL_ge2 : 2 ≤ L_val := by
      have hlog1 : 1 ≤ Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ (t + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ t + 2)
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
        rwa [Real.logb_self_eq_one (by norm_num)] at this
      have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
      dsimp only [L_val]
      linarith only [hlog1, hα_nn]
    have hlog_base : Real.logb 2 ((B : ℕ) : ℝ) ≤ L_val := by
      have h1 : ((B : ℕ) : ℝ) = (2 : ℝ) ^ α * ((t + 2 : ℕ) : ℝ) := by
        dsimp only [B]; push_cast; ring
      rw [h1, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
      dsimp only [L_val]
      linarith only []
    have hlog_TaM : Real.logb 2 ((Tavg t n α + M + 2 : ℕ) : ℝ) ≤ (c_T : ℝ) * L_val := by
      have h1 : Tavg t n α + M + 2 ≤ B ^ c_T :=
        hTaM_le.trans (Nat.pow_le_pow_right hB_pos (Nat.le_add_left _ _))
      have h1r : ((Tavg t n α + M + 2 : ℕ) : ℝ) ≤ ((B : ℕ) : ℝ) ^ c_T := by
        simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr h1
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1r
      rw [Real.logb_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hlog_base (Nat.cast_nonneg c_T))
    have hclog_TaM :
        ((Nat.clog 2 (Tavg t n α + M + 2) + 1 : ℕ) : ℝ) ≤ ((c_T + 2 : ℕ) : ℝ) * L_val := by
      have h1 := real_clog_succ_le_logb_add_two (Tavg t n α + M)
      have h2 : (2 : ℝ) ≤ ((c_T + 2 : ℕ) : ℝ) * L_val - (c_T : ℝ) * L_val := by
        have hsub : ((c_T + 2 : ℕ) : ℝ) * L_val - (c_T : ℝ) * L_val = 2 * L_val := by
          push_cast; ring
        linarith only [hL_ge2, hsub]
      linarith only [h1, hlog_TaM, h2]
    have hlog_Ta : Real.logb 2 ((Tavg t n α : ℕ) : ℝ) ≤ (c_T : ℝ) * L_val := by
      have hT2 : 2 ≤ Tavg t n α := by
        dsimp only [Tavg, soiTavg]
        exact hp_avg_ge _
      have hpos : (0 : ℝ) < (Tavg t n α : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) hT2)
      have h1 : ((Tavg t n α : ℕ) : ℝ) ≤ ((Tavg t n α + M + 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_add_right (Tavg t n α) (M + 2))
      exact (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos h1).trans hlog_TaM
    have hLi_bd : Lincomp t n α ≤ B ^ (d + 5 * b_inc + 1) := by
      dsimp only [Lincomp, soiLincomp, kParam, soiKParam]
      have hM5b : (M + 2) ^ b_inc ≤ B ^ (5 * b_inc) := by
        simpa [← pow_mul, mul_comm 5 b_inc] using Nat.pow_le_pow_left hM5 b_inc
      have hk_le : 2 ^ α * (t + 2) ^ d ≤ B ^ d := by
        dsimp only [B]
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by dsimp [d]; omega) _)
      calc 2 * (2 ^ α * (t + 2) ^ d) * (M + 2) ^ b_inc
          ≤ B * B ^ d * B ^ (5 * b_inc) :=
            Nat.mul_le_mul (Nat.mul_le_mul hbase_ge hk_le) hM5b
        _ = B ^ (d + 5 * b_inc + 1) := by ring
    have hlog_Li :
        Real.logb 2 ((Lincomp t n α : ℕ) : ℝ) ≤ ((d + 5 * b_inc + 1 : ℕ) : ℝ) * L_val := by
      have hLi_pos : (0 : ℝ) < (Lincomp t n α : ℝ) := by
        exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega)
          (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))) (pow_pos (by omega) _))
      have h1r : ((Lincomp t n α : ℕ) : ℝ) ≤ ((B : ℕ) : ℝ) ^ (d + 5 * b_inc + 1) := by
        simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hLi_bd
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hLi_pos h1r
      rw [Real.logb_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_base (Nat.cast_nonneg _))
    have hclog_n : (Nat.clog 2 (n + 2) : ℝ) ≤ L_val := by
      have h1 : (Nat.clog 2 (n + 2) : ℝ) ≤ (Nat.clog 2 (t + 2) : ℝ) :=
        Nat.cast_le.mpr (Nat.clog_mono_right 2 (by omega))
      have h2 := real_clog_succ_le_logb_add_two t
      dsimp only [L_val]
      have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
      push_cast at h2 ⊢
      linarith only [h1, h2, hα_nn]
    have hunp_r : ((condRK T x y).toNat : ℝ) ≤ ((condRK (Tavg t n α) x' y').toNat : ℝ) +
        (cUnp : ℝ) * ((Nat.clog 2 (Tavg t n α + M + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hunp_nat
    have hcpad_r : ((condKPlain x' y').toNat : ℝ) ≤
        ((condKPlain x y).toNat : ℝ) + 3 * (Nat.clog 2 (n + 2) : ℝ) + (c_cpad : ℝ) := by
      exact_mod_cast hcpad_nat
    have hc_D_xy := hc_D n x y hxy
    have hterm_unp : (cUnp : ℝ) * ((Nat.clog 2 (Tavg t n α + M + 2) + 1 : ℕ) : ℝ) ≤
        ((cUnp * (c_T + 2) : ℕ) : ℝ) * L_val := by
      have h1 := mul_le_mul_of_nonneg_left hclog_TaM (Nat.cast_nonneg cUnp)
      simpa [Nat.cast_mul, mul_assoc] using h1
    have hconst_le : (c_cpad : ℝ) + (c_D : ℝ) ≤ ((c_cpad + c_D : ℕ) : ℝ) * L_val := by
      have h1 : ((c_cpad + c_D : ℕ) : ℝ) * 1 ≤ ((c_cpad + c_D : ℕ) : ℝ) * L_val :=
        mul_le_mul_of_nonneg_left (by linarith only [hL_ge2]) (Nat.cast_nonneg _)
      push_cast at h1 ⊢
      linarith only [h1]
    have hc_sum_nat :
        cUnp * (c_T + 2) + c_T + (d + 5 * b_inc + 1) + 3 + (c_cpad + c_D) ≤ c := by
      refine le_trans ?_ hc_out_le
      have h_eq : cUnp * (c_T + 2) + c_T + (d + 5 * b_inc + 1) + 3 + (c_cpad + c_D) =
          cUnp * (c_T + 2) + c_T + (d + 5 * b_inc + 1) + 3 + c_cpad + c_D := by
        rw [Nat.add_assoc _ c_cpad c_D]
      rw [h_eq]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have hc_sum_le :
        ((cUnp * (c_T + 2) : ℕ) : ℝ) * L_val + (c_T : ℝ) * L_val +
          ((d + 5 * b_inc + 1 : ℕ) : ℝ) * L_val + 3 * L_val +
          ((c_cpad + c_D : ℕ) : ℝ) * L_val ≤ (c : ℝ) * L_val := by
      have h1 : (((cUnp * (c_T + 2) + c_T + (d + 5 * b_inc + 1) + 3 +
          (c_cpad + c_D) : ℕ) : ℝ)) * L_val ≤ (c : ℝ) * L_val :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc_sum_nat) (by linarith only [hL_ge2])
      have hcast :
          (((cUnp * (c_T + 2) + c_T + (d + 5 * b_inc + 1) + 3 +
            (c_cpad + c_D) : ℕ) : ℝ)) =
            ((cUnp * (c_T + 2) : ℕ) : ℝ) + (c_T : ℝ) +
              ((d + 5 * b_inc + 1 : ℕ) : ℝ) + 3 + ((c_cpad + c_D : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast] at h1
      linarith only [h1]
    have hTB : ((condRK (B ^ c) x y).toNat : ℝ) = ((condRK T x y).toNat : ℝ) := rfl
    dsimp only [L_val] at hlog_Ta hlog_Li hclog_n hterm_unp hconst_le hc_sum_le ⊢
    linarith only [hunp_r, hgood_rk.2, hgood_k, hcpad_r, hc_D_xy, hlog_Ta, hlog_Li, hclog_n,
      hterm_unp, hconst_le, hc_sum_le, hTB]

end Papers.arxiv_2409_12744
