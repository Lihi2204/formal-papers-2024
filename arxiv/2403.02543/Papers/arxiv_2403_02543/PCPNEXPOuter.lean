module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import Papers.arxiv_2403_02543.PCPOuterCore

import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Assembly
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PCPOuterCodec
import Papers.arxiv_2403_02543.PCPOuterSound

/-!
# Seven-Query Outer Low-Degree PCP for `NEXP`

This module constructs a polynomial-randomness, seven-query outer PCP verifier with polynomial
symbol width, perfect completeness, and constant soundness `≤ 799 / 800` for every language in
`NEXP encBits`.

## Main results

* `Papers.arxiv_2403_02543.exists_outer_pcp_of_mem_NEXP`:
  every `A ∈ NEXP encBits` admits an `OuterPCP A`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open Cslib.Complexity Cslib.Complexity.MIP Turing.MultiTapeTM MvPolynomial
open ComputableInPolyTime
open scoped BigOperators

/-! ### Prime Selection and Polynomial-Time Certificates for Outer Verifier -/

private def findPrimeAbove (B : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (2 * B)

private theorem findPrimeAbove_spec {B : ℕ} (hB : B ≠ 0) :
    (findPrimeAbove B).Prime ∧ B < findPrimeAbove B := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul B hB
  exact ⟨Nat.findGreatest_spec hle hq, hlt.trans_le (Nat.le_findGreatest hle hq)⟩

private theorem computableInPolyTime_findPrimeAbove_unary :
    ComputableInPolyTime findPrimeAbove encUnary encUnary :=
  ComputableInPolyTime.findGreatest (unary_mul' (const 2) id')
    (ComputableInPolyTime.unary_decide_prime.comp (snd encUnary encUnary))

private theorem computableInPolyTime_findPrimeAbove_binary :
    ComputableInPolyTime findPrimeAbove encUnary encNat :=
  unary_to_binary.comp computableInPolyTime_findPrimeAbove_unary

private theorem computableInPolyTime_list3 {γ : Type} {encγ : γ ↪ List Bool}
    {f0 f1 f2 : γ → ℕ}
    (h0 : ComputableInPolyTime f0 encγ encNat) (h1 : ComputableInPolyTime f1 encγ encNat)
    (h2 : ComputableInPolyTime f2 encγ encNat) :
    ComputableInPolyTime (fun q => [f0 q, f1 q, f2 q]) encγ (encList encNat) :=
  (cons encNat).comp (h0.prod ((cons encNat).comp (h1.prod
    ((cons encNat).comp (h2.prod (const []))))))

private theorem computableInPolyTime_list7 {γ : Type} {encγ : γ ↪ List Bool}
    {f0 f1 f2 f3 f4 f5 f6 : γ → ℕ}
    (h0 : ComputableInPolyTime f0 encγ encNat) (h1 : ComputableInPolyTime f1 encγ encNat)
    (h2 : ComputableInPolyTime f2 encγ encNat) (h3 : ComputableInPolyTime f3 encγ encNat)
    (h4 : ComputableInPolyTime f4 encγ encNat) (h5 : ComputableInPolyTime f5 encγ encNat)
    (h6 : ComputableInPolyTime f6 encγ encNat) :
    ComputableInPolyTime (fun q => [f0 q, f1 q, f2 q, f3 q, f4 q, f5 q, f6 q])
      encγ (encList encNat) := by
  have c6 := (cons encNat).comp (h6.prod (const []))
  have c5 := (cons encNat).comp (h5.prod c6)
  have c4 := (cons encNat).comp (h4.prod c5)
  have c3 := (cons encNat).comp (h3.prod c4)
  have c2 := (cons encNat).comp (h2.prod c3)
  have c1 := (cons encNat).comp (h1.prod c2)
  exact (cons encNat).comp (h0.prod c1)

private theorem computableInPolyTime_addrVecOf {γ : Type} {encγ : γ ↪ List Bool}
    {cfgOf : List Bool → OuterCfg} {fa : γ → List Bool} {fz : γ → List ℕ}
    (hcode_pt : ComputableInPolyTime (fun a => (cfgOf a).code) encBits encCode)
    (hL_pt : ComputableInPolyTime (fun a => (cfgOf a).L) encBits encUnary)
    (hfa : ComputableInPolyTime fa encγ encBits)
    (hfz : ComputableInPolyTime fz encγ (encList encNat)) (r : ℕ) :
    ComputableInPolyTime (fun x => addrVecOf (cfgOf (fa x)) (fz x) r) encγ (encList encNat) := by
  simp_rw [addrVecOf_eq]
  have hrange : ComputableInPolyTime (fun x => List.range (cfgOf (fa x)).L)
      encγ (encList encUnary) :=
    (by fun_prop : ComputableInPolyTime List.range encUnary (encList encUnary)).comp
      (hL_pt.comp hfa)
  refine mapWith (par := id) (f := fun q : γ × ℕ =>
    (fz q.1).getD ((cfgOf (fa q.1)).code.2.getD (r * ((cfgOf (fa q.1)).L + 1) + q.2) 0) 0)
    ?_ id' hrange
  have hx := fst encγ encUnary
  have hi := snd encγ encUnary
  have houts := (snd (encList encGate) (encList encNat)).comp (hcode_pt.comp (hfa.comp hx))
  have hidx := unary_add'
    (unary_mul' (const r) (unary_add' (hL_pt.comp (hfa.comp hx)) (const 1))) hi
  have hwire := listGetDWithInput houts hidx 0
  exact listGetD_binary 0 (hfz.comp hx) hwire

private theorem computableInPolyTime_outerQueriesCfg
    {cfgOf : List Bool → OuterCfg}
    (hcode_pt : ComputableInPolyTime (fun a => (cfgOf a).code) encBits encCode)
    (hL_pt : ComputableInPolyTime (fun a => (cfgOf a).L) encBits encUnary)
    (hN_pt : ComputableInPolyTime (fun a => (cfgOf a).N) encBits encUnary)
    (hpB_pt : ComputableInPolyTime (fun a => (cfgOf a).p) encBits encNat)
    (hb_pt : ComputableInPolyTime (fun a => (cfgOf a).b) encBits encUnary)
    (hκ_pt : ComputableInPolyTime (fun a => (cfgOf a).κ) encBits encUnary)
    (hM_pt : ComputableInPolyTime (fun a => (cfgOf a).M_elem) encBits encUnary) :
    ComputableInPolyTime (fun q : List Bool × List Bool => outerQueriesCfg (cfgOf q.1) q.2)
      (encPair encBits encBits) (encList encNat) := by
  let encQ := encPair encBits encBits
  have ha : ComputableInPolyTime (fun q : List Bool × List Bool => q.1) encQ encBits := fst _ _
  have hρ : ComputableInPolyTime (fun q : List Bool × List Bool => q.2) encQ encBits := snd _ _
  have hs0 := bitsGetDWithInput hρ (const 0) false
  have hs1 := bitsGetDWithInput hρ (const 1) false
  have hxs := computableInPolyTime_unpackNatList (hpB_pt.comp ha) (hκ_pt.comp ha)
    (hM_pt.comp ha) (bitsDropWithInput hρ (const 2))
  have hL := hL_pt.comp ha; have hN := hN_pt.comp ha; have hpB := hpB_pt.comp ha
  have hb := hb_pt.comp ha
  have hbr00 : ComputableInPolyTime (fun q : List Bool × List Bool =>
      let cfg := cfgOf q.1
      let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (q.2.drop 2)
      let u := xs.take cfg.L
      let v := (xs.drop cfg.L).take cfg.L
      let t := xs.getD (2 * cfg.L) 0
      let qA := encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t u v)
      let qGA := encTableAddr 1 cfg.p cfg.b (u ++ v)
      [qA, qGA, qA, qA, qA, qA, qA]) encQ (encList encNat) := by
    have hu := listTakeWithInput hxs hL
    have hv := listTakeWithInput (listDropWithInput hxs hL) hL
    have ht := listGetDWithInput hxs (unary_mul' (const 2) hL) 0
    have hqA := computableInPolyTime_encTableAddr 0 hpB hb
      (computableInPolyTime_vecAddSmulMod hpB ht hu hv)
    have hqGA := computableInPolyTime_encTableAddr 1 hpB hb
      ((listAppend encNat).comp (hu.prod hv))
    exact computableInPolyTime_list7 hqA hqGA hqA hqA hqA hqA hqA
  have hbr01 : ComputableInPolyTime (fun q : List Bool × List Bool =>
      let cfg := cfgOf q.1
      let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (q.2.drop 2)
      let u := xs.take (cfg.N + 1)
      let v := (xs.drop (cfg.N + 1)).take (cfg.N + 1)
      let s := xs.getD (2 * (cfg.N + 1)) 0
      let zt := vecAddSmulMod cfg.p s u v
      let z' := zt.take cfg.N
      let qB := encTableAddr 2 cfg.p cfg.b z'
      let qGQ := encTableAddr 3 cfg.p cfg.b (u ++ v)
      [qB, qGQ, qB, qB, qB, qB, qB]) encQ (encList encNat) := by
    have hN1 := unary_add' hN (const 1)
    have hu := listTakeWithInput hxs hN1
    have hv := listTakeWithInput (listDropWithInput hxs hN1) hN1
    have hs := listGetDWithInput hxs (unary_mul' (const 2) hN1) 0
    have hzt := computableInPolyTime_vecAddSmulMod hpB hs hu hv
    have hqB := computableInPolyTime_encTableAddr 2 hpB hb (listTakeWithInput hzt hN)
    have hqGQ := computableInPolyTime_encTableAddr 3 hpB hb
      ((listAppend encNat).comp (hu.prod hv))
    exact computableInPolyTime_list7 hqB hqGQ hqB hqB hqB hqB hqB
  have hbr1 : ComputableInPolyTime (fun q : List Bool × List Bool =>
      let cfg := cfgOf q.1
      let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (q.2.drop 2)
      let z := xs.take cfg.N
      let v0 := (xs.drop cfg.N).take cfg.L
      let v1 := (xs.drop (cfg.N + cfg.L)).take cfg.L
      let v2 := (xs.drop (cfg.N + 2 * cfg.L)).take cfg.L
      let t0 := xs.getD (cfg.N + 3 * cfg.L) 0
      let t1 := xs.getD (cfg.N + 3 * cfg.L + 1) 0
      let t2 := xs.getD (cfg.N + 3 * cfg.L + 2) 0
      let u0 := addrVecOf cfg z 0
      let u1 := addrVecOf cfg z 1
      let u2 := addrVecOf cfg z 2
      [encTableAddr 2 cfg.p cfg.b z,
       encTableAddr 1 cfg.p cfg.b (u0 ++ v0),
       encTableAddr 1 cfg.p cfg.b (u1 ++ v1),
       encTableAddr 1 cfg.p cfg.b (u2 ++ v2),
       encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t0 u0 v0),
       encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t1 u1 v1),
       encTableAddr 0 cfg.p cfg.b (vecAddSmulMod cfg.p t2 u2 v2)]) encQ (encList encNat) := by
    have hz := listTakeWithInput hxs hN
    have hv0 := listTakeWithInput (listDropWithInput hxs hN) hL
    have hv1 := listTakeWithInput (listDropWithInput hxs (unary_add' hN hL)) hL
    have hv2 := listTakeWithInput
      (listDropWithInput hxs (unary_add' hN (unary_mul' (const 2) hL))) hL
    have ht0 := listGetDWithInput hxs (unary_add' hN (unary_mul' (const 3) hL)) 0
    have ht1 := listGetDWithInput hxs
      (unary_add' (unary_add' hN (unary_mul' (const 3) hL)) (const 1)) 0
    have ht2 := listGetDWithInput hxs
      (unary_add' (unary_add' hN (unary_mul' (const 3) hL)) (const 2)) 0
    have hu0 := computableInPolyTime_addrVecOf hcode_pt hL_pt ha hz 0
    have hu1 := computableInPolyTime_addrVecOf hcode_pt hL_pt ha hz 1
    have hu2 := computableInPolyTime_addrVecOf hcode_pt hL_pt ha hz 2
    exact computableInPolyTime_list7
      (computableInPolyTime_encTableAddr 2 hpB hb hz)
      (computableInPolyTime_encTableAddr 1 hpB hb ((listAppend encNat).comp (hu0.prod hv0)))
      (computableInPolyTime_encTableAddr 1 hpB hb ((listAppend encNat).comp (hu1.prod hv1)))
      (computableInPolyTime_encTableAddr 1 hpB hb ((listAppend encNat).comp (hu2.prod hv2)))
      (computableInPolyTime_encTableAddr 0 hpB hb
        (computableInPolyTime_vecAddSmulMod hpB ht0 hu0 hv0))
      (computableInPolyTime_encTableAddr 0 hpB hb
        (computableInPolyTime_vecAddSmulMod hpB ht1 hu1 hv1))
      (computableInPolyTime_encTableAddr 0 hpB hb
        (computableInPolyTime_vecAddSmulMod hpB ht2 hu2 hv2))
  have hc00 := bool_and' (bool_not.comp hs0) (bool_not.comp hs1)
  have hc01 := bool_and' (bool_not.comp hs0) hs1
  exact (hc00.ite' hbr00 (hc01.ite' hbr01 hbr1)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_outerVerdictCfg
    {cfgOf : List Bool → OuterCfg}
    (hcode_pt : ComputableInPolyTime (fun a => (cfgOf a).code) encBits encCode)
    (hQ_pt : ComputableInPolyTime (fun a => (cfgOf a).Q) encBits encUnary)
    (hL_pt : ComputableInPolyTime (fun a => (cfgOf a).L) encBits encUnary)
    (hN_pt : ComputableInPolyTime (fun a => (cfgOf a).N) encBits encUnary)
    (hDQ_pt : ComputableInPolyTime (fun a => (cfgOf a).D_Q) encBits encUnary)
    (hpB_pt : ComputableInPolyTime (fun a => (cfgOf a).p) encBits encNat)
    (hb_pt : ComputableInPolyTime (fun a => (cfgOf a).b) encBits encUnary)
    (hκ_pt : ComputableInPolyTime (fun a => (cfgOf a).κ) encBits encUnary)
    (hM_pt : ComputableInPolyTime (fun a => (cfgOf a).M_elem) encBits encUnary) :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List (List Bool) =>
        outerVerdictCfg (cfgOf q.1.1) q.1.2 q.2)
      (encPair (encPair encBits encBits) (encList encBits)) encBool := by
  let encV := encPair (encPair encBits encBits) (encList encBits)
  have ha : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List (List Bool) => q.1.1) encV encBits :=
    (fst encBits encBits).comp (fst _ _)
  have hρ : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List (List Bool) => q.1.2) encV encBits :=
    (snd encBits encBits).comp (fst _ _)
  have hsyms : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List (List Bool) => q.2) encV (encList encBits) :=
    snd _ _
  have hs0 := bitsGetDWithInput hρ (const 0) false
  have hs1 := bitsGetDWithInput hρ (const 1) false
  have hxs := computableInPolyTime_unpackNatList (hpB_pt.comp ha) (hκ_pt.comp ha)
    (hM_pt.comp ha) (bitsDropWithInput hρ (const 2))
  have hL := hL_pt.comp ha; have hN := hN_pt.comp ha; have hQ := hQ_pt.comp ha
  have hDQ := hDQ_pt.comp ha; have hpB := hpB_pt.comp ha; have hb := hb_pt.comp ha
  have hcode := hcode_pt.comp ha
  have hall0 {fv : (List Bool × List Bool) × List (List Bool) → List ℕ}
      (hfv : ComputableInPolyTime fv encV (encList encNat)) :
      ComputableInPolyTime (fun q => (fv q).all (· == 0)) encV encBool :=
    allWithInput (test := fun _ x => x == 0) hfv
      (ComputableInPolyTime.beq (snd encV encNat) (const 0))
  have hsymAt (idx : ℕ) : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List (List Bool) => q.2.getD idx []) encV encBits :=
    listGetDWithInput hsyms (const idx) []
  have hbr00 : ComputableInPolyTime (fun q : (List Bool × List Bool) × List (List Bool) =>
      let cfg := cfgOf q.1.1
      let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (q.1.2.drop 2)
      let v := (xs.drop cfg.L).take cfg.L
      let t := xs.getD (2 * cfg.L) 0
      if v.all (· == 0) then true
      else
        let valA := (unpackNatList cfg.p cfg.b 1 (q.2.getD 0 [])).getD 0 0
        let cGA := unpackNatList cfg.p cfg.b (cfg.L + 1) (q.2.getD 1 [])
        valA == hornerMod cfg.p t cGA) encV encBool := by
    have hv := listTakeWithInput (listDropWithInput hxs hL) hL
    have ht := listGetDWithInput hxs (unary_mul' (const 2) hL) 0
    have hvalA := listGetDWithInput
      (computableInPolyTime_unpackNatList hpB hb (const 1) (hsymAt 0)) (const 0) 0
    have hcGA := computableInPolyTime_unpackNatList hpB hb (unary_add' hL (const 1)) (hsymAt 1)
    have heq := ComputableInPolyTime.beq hvalA (computableInPolyTime_hornerMod hpB ht hcGA)
    exact ((hall0 hv).ite' (const true) heq).of_enc_eq fun _ => rfl
  have hbr01 : ComputableInPolyTime (fun q : (List Bool × List Bool) × List (List Bool) =>
      let cfg := cfgOf q.1.1
      let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (q.1.2.drop 2)
      let u := xs.take (cfg.N + 1)
      let v := (xs.drop (cfg.N + 1)).take (cfg.N + 1)
      let s := xs.getD (2 * (cfg.N + 1)) 0
      if v.all (· == 0) then true
      else
        let zt := vecAddSmulMod cfg.p s u v
        let t' := zt.getD cfg.N 0
        let bVec := unpackNatList cfg.p cfg.b cfg.N (q.2.getD 0 [])
        let cGQ := unpackNatList cfg.p cfg.b (cfg.D_Q + 1) (q.2.getD 1 [])
        hornerMod cfg.p t' bVec == hornerMod cfg.p s cGQ) encV encBool := by
    have hN1 := unary_add' hN (const 1)
    have hu := listTakeWithInput hxs hN1
    have hv := listTakeWithInput (listDropWithInput hxs hN1) hN1
    have hs := listGetDWithInput hxs (unary_mul' (const 2) hN1) 0
    have ht' := listGetDWithInput (computableInPolyTime_vecAddSmulMod hpB hs hu hv) hN 0
    have hbVec := computableInPolyTime_unpackNatList hpB hb hN (hsymAt 0)
    have hcGQ := computableInPolyTime_unpackNatList hpB hb (unary_add' hDQ (const 1)) (hsymAt 1)
    have heq := ComputableInPolyTime.beq (computableInPolyTime_hornerMod hpB ht' hbVec)
      (computableInPolyTime_hornerMod hpB hs hcGQ)
    exact ((hall0 hv).ite' (const true) heq).of_enc_eq fun _ => rfl
  have hbr1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × List (List Bool) =>
      let cfg := cfgOf q.1.1
      let xs := unpackNatList cfg.p cfg.κ cfg.M_elem (q.1.2.drop 2)
      let z := xs.take cfg.N
      let v0 := (xs.drop cfg.N).take cfg.L
      let v1 := (xs.drop (cfg.N + cfg.L)).take cfg.L
      let v2 := (xs.drop (cfg.N + 2 * cfg.L)).take cfg.L
      let t0 := xs.getD (cfg.N + 3 * cfg.L) 0
      let t1 := xs.getD (cfg.N + 3 * cfg.L + 1) 0
      let t2 := xs.getD (cfg.N + 3 * cfg.L + 2) 0
      if v0.all (· == 0) || v1.all (· == 0) || v2.all (· == 0) ||
          (t0 == 0) || (t1 == 0) || (t2 == 0) then true
      else
        let bVec := unpackNatList cfg.p cfg.b cfg.N (q.2.getD 0 [])
        let c0 := unpackNatList cfg.p cfg.b (cfg.L + 1) (q.2.getD 1 [])
        let c1 := unpackNatList cfg.p cfg.b (cfg.L + 1) (q.2.getD 2 [])
        let c2 := unpackNatList cfg.p cfg.b (cfg.L + 1) (q.2.getD 3 [])
        let a0 := (unpackNatList cfg.p cfg.b 1 (q.2.getD 4 [])).getD 0 0
        let a1 := (unpackNatList cfg.p cfg.b 1 (q.2.getD 5 [])).getD 0 0
        let a2 := (unpackNatList cfg.p cfg.b 1 (q.2.getD 6 [])).getD 0 0
        let scOk := (hornerMod cfg.p t0 c0 == a0) &&
          (hornerMod cfg.p t1 c1 == a1) && (hornerMod cfg.p t2 c2 == a2)
        let litVals := [c0.getD 0 0, c1.getD 0 0, c2.getD 0 0]
        let lhs := mulMod cfg.p (evalGateTraceMod cfg.p cfg.Q z cfg.code.1)
          (evalClauseUnsatMod cfg.p z (signWiresOf cfg) litVals)
        let rhs := vanishingSumMod cfg.p z bVec
        scOk && (lhs == rhs)) encV encBool := by
    have hz := listTakeWithInput hxs hN
    have hv0 := listTakeWithInput (listDropWithInput hxs hN) hL
    have hv1 := listTakeWithInput (listDropWithInput hxs (unary_add' hN hL)) hL
    have hv2 := listTakeWithInput
      (listDropWithInput hxs (unary_add' hN (unary_mul' (const 2) hL))) hL
    have ht0 := listGetDWithInput hxs (unary_add' hN (unary_mul' (const 3) hL)) 0
    have ht1 := listGetDWithInput hxs
      (unary_add' (unary_add' hN (unary_mul' (const 3) hL)) (const 1)) 0
    have ht2 := listGetDWithInput hxs
      (unary_add' (unary_add' hN (unary_mul' (const 3) hL)) (const 2)) 0
    have hdeg := bool_or' (bool_or' (bool_or' (bool_or' (bool_or' (hall0 hv0) (hall0 hv1))
      (hall0 hv2)) (ComputableInPolyTime.beq ht0 (const 0)))
      (ComputableInPolyTime.beq ht1 (const 0)))
      (ComputableInPolyTime.beq ht2 (const 0))
    have hbVec := computableInPolyTime_unpackNatList hpB hb hN (hsymAt 0)
    have hL1 := unary_add' hL (const 1)
    have hc0 := computableInPolyTime_unpackNatList hpB hb hL1 (hsymAt 1)
    have hc1 := computableInPolyTime_unpackNatList hpB hb hL1 (hsymAt 2)
    have hc2 := computableInPolyTime_unpackNatList hpB hb hL1 (hsymAt 3)
    have ha0 := listGetDWithInput
      (computableInPolyTime_unpackNatList hpB hb (const 1) (hsymAt 4)) (const 0) 0
    have ha1 := listGetDWithInput
      (computableInPolyTime_unpackNatList hpB hb (const 1) (hsymAt 5)) (const 0) 0
    have ha2 := listGetDWithInput
      (computableInPolyTime_unpackNatList hpB hb (const 1) (hsymAt 6)) (const 0) 0
    have hsc := bool_and' (bool_and'
      (ComputableInPolyTime.beq (computableInPolyTime_hornerMod hpB ht0 hc0) ha0)
      (ComputableInPolyTime.beq (computableInPolyTime_hornerMod hpB ht1 hc1) ha1))
      (ComputableInPolyTime.beq (computableInPolyTime_hornerMod hpB ht2 hc2) ha2)
    have hlit := computableInPolyTime_list3
      (listGetDWithInput hc0 (const 0) 0) (listGetDWithInput hc1 (const 0) 0)
      (listGetDWithInput hc2 (const 0) 0)
    have houts := (snd (encList encGate) (encList encNat)).comp hcode
    have hsign := computableInPolyTime_list3 (listGetDWithInput houts hL 0)
      (listGetDWithInput houts (unary_add' (unary_mul' (const 2) hL) (const 1)) 0)
      (listGetDWithInput houts (unary_add' (unary_mul' (const 3) hL) (const 2)) 0)
    have hgt := computableInPolyTime_evalGateTraceMod hpB (unary_to_binary.comp hQ) hz
      ((fst (encList encGate) (encList encNat)).comp hcode)
    have hcl := computableInPolyTime_evalClauseUnsatMod hpB hz hsign hlit
    have hlhs := computableInPolyTime_modSafe hpB (binary_mul' hgt hcl)
    have hrhs := computableInPolyTime_vanishingSumMod hpB hz hbVec
    have hbody := bool_and' hsc (ComputableInPolyTime.beq hlhs hrhs)
    exact (hdeg.ite' (const true) hbody).of_enc_eq fun q => by
      dsimp only [mulMod, signWiresOf_eq]; rfl
  have hc00 := bool_and' (bool_not.comp hs0) (bool_not.comp hs1)
  have hc01 := bool_and' (bool_not.comp hs0) hs1
  exact (hc00.ite' hbr00 (hc01.ite' hbr01 hbr1)).of_enc_eq fun _ => rfl

/-! ### Main Theorem: Every `A ∈ NEXP encBits` Admits a Seven-Query Outer PCP -/

/-- **Seven-query outer PCP for `NEXP`**: every `A ∈ NEXP encBits` has a polynomial-randomness,
seven-query, polynomial-symbol-width PCP verifier with perfect completeness and soundness at most
`799 / 800`. -/
theorem exists_outer_pcp_of_mem_NEXP {A : Set (List Bool)} (hA : A ∈ NEXP encBits) :
    Nonempty (OuterPCP A) := by
  obtain ⟨k, State, hfin, hdecEq, tm, n, T, hn_pt, hT_pt, -, hmem⟩ :=
    exists_succinctCNF_of_mem_NEXP hA
  obtain ⟨codeFn, hcodeFn⟩ :
      ∃ f : List Bool → List (Op × List ℕ) × List ℕ,
        f = fun a => Decoder.decoderCode tm (frame a, n a, T a) := ⟨_, rfl⟩
  let QFn (a : List Bool) : ℕ := Tableau.clauseBits k State (T a)
  let LFn (a : List Bool) : ℕ := Tableau.labelBits k State (T a)
  let SFn (a : List Bool) : ℕ := (codeFn a).1.length
  let NFn (a : List Bool) : ℕ := QFn a + SFn a
  let DPFn (a : List Bool) : ℕ := 3 * SFn a + 3 * (LFn a + 1)
  let DQFn (a : List Bool) : ℕ := NFn a + DPFn a
  let BpFn (a : List Bool) : ℕ :=
    100 + 30000 * (2 + LFn a + (QFn a + (3 * (LFn a + 1) + 4 * SFn a)))
  obtain ⟨pFn, hpFn⟩ : ∃ f : List Bool → ℕ, f = fun a => findPrimeAbove (BpFn a) := ⟨_, rfl⟩
  let bFn (a : List Bool) : ℕ := (pFn a).size
  let κFn (a : List Bool) : ℕ := 2 * bFn a + 20
  let MFn (a : List Bool) : ℕ := 2 * NFn a + 3 * LFn a + 3
  let cfgOf (a : List Bool) : OuterCfg :=
    ⟨codeFn a, QFn a, LFn a, SFn a, NFn a, DQFn a, pFn a, bFn a, κFn a, MFn a⟩
  have hcode_pt : ComputableInPolyTime codeFn encBits encCode := by
    rw [hcodeFn]
    have harg : ComputableInPolyTime (fun a : List Bool => (frame a, n a, T a))
        encBits (encPair encBits (encPair encNat encNat)) :=
      (by fun_prop : ComputableInPolyTime frame encBits encBits).prod (hn_pt.prod hT_pt)
    exact (@computableInPolyTime_decoderCode k State hfin hdecEq tm).comp harg
  have hcol_pt : ComputableInPolyTime (fun a => colBits (T a)) encBits encUnary :=
    binary_size.comp (binary_mul' (const 2) hT_pt)
  have htime_pt : ComputableInPolyTime (fun a => timeBits (T a)) encBits encUnary :=
    binary_size.comp hT_pt
  have hQ_pt : ComputableInPolyTime QFn encBits encUnary := by
    unfold QFn Tableau.clauseBits
    exact unary_add' (const 4) (unary_add' (unary_add' (const _) hcol_pt) htime_pt)
  have hL_pt : ComputableInPolyTime LFn encBits encUnary := by
    unfold LFn Tableau.labelBits
    exact unary_add' (const 2) (unary_add' (unary_add' (const _) hcol_pt) htime_pt)
  have hS_pt : ComputableInPolyTime SFn encBits encUnary := by
    have hl : ComputableInPolyTime (fun l : List (Op × List ℕ) => l.length)
        (encList encGate) encUnary := by fun_prop
    exact hl.comp ((fst (encList encGate) (encList encNat)).comp hcode_pt)
  have hN_pt : ComputableInPolyTime NFn encBits encUnary := unary_add' hQ_pt hS_pt
  have hDP_pt : ComputableInPolyTime DPFn encBits encUnary :=
    unary_add' (unary_mul' (const 3) hS_pt) (unary_mul' (const 3) (unary_add' hL_pt (const 1)))
  have hDQ_pt : ComputableInPolyTime DQFn encBits encUnary := unary_add' hN_pt hDP_pt
  have hBp_pt : ComputableInPolyTime BpFn encBits encUnary :=
    unary_add' (const 100) (unary_mul' (const 30000)
      (unary_add' (unary_add' (const 2) hL_pt)
        (unary_add' hQ_pt (unary_add' (unary_mul' (const 3) (unary_add' hL_pt (const 1)))
          (unary_mul' (const 4) hS_pt)))))
  have hpB_pt : ComputableInPolyTime pFn encBits encNat := by
    rw [hpFn]
    exact computableInPolyTime_findPrimeAbove_binary.comp hBp_pt
  have hb_pt : ComputableInPolyTime bFn encBits encUnary := binary_size.comp hpB_pt
  have hκ_pt : ComputableInPolyTime κFn encBits encUnary :=
    unary_add' (unary_mul' (const 2) hb_pt) (const 20)
  have hM_pt : ComputableInPolyTime MFn encBits encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) hN_pt) (unary_mul' (const 3) hL_pt)) (const 3)
  have hr_exact_pt : ComputableInPolyTime (fun a => 2 + MFn a * κFn a) encBits encUnary :=
    unary_add' (const 2) (unary_mul' hM_pt hκ_pt)
  have hw_exact_pt : ComputableInPolyTime (fun a => (DQFn a + 1) * bFn a) encBits encUnary :=
    unary_mul' (unary_add' hDQ_pt (const 1)) hb_pt
  obtain ⟨cR, dR, hcR⟩ := hr_exact_pt.polyBounded_length.exists_le
  obtain ⟨cW, dW, hcW⟩ := hw_exact_pt.polyBounded_length.exists_le
  let R_out (m : ℕ) : ℕ := cR * (m + 1) ^ dR
  let W_out (m : ℕ) : ℕ := cW * (m + 1) ^ dW
  have hR_out_pt : ComputableInPolyTime R_out encUnary encUnary :=
    unary_mul' (const cR) ((unary_pow dR).comp (unary_add' id' (const 1)))
  have hW_out_pt : ComputableInPolyTime W_out encUnary encUnary :=
    unary_mul' (const cW) ((unary_pow dW).comp (unary_add' id' (const 1)))
  have hqueries_pt := computableInPolyTime_outerQueriesCfg (cfgOf := cfgOf)
    hcode_pt hL_pt hN_pt hpB_pt hb_pt hκ_pt hM_pt
  have hverdict_pt := computableInPolyTime_outerVerdictCfg (cfgOf := cfgOf)
    hcode_pt hQ_pt hL_pt hN_pt hDQ_pt hpB_pt hb_pt hκ_pt hM_pt
  have hp_spec (a : List Bool) :
      (pFn a).Prime ∧ 30000 * (DQFn a + LFn a + 2) + 100 < pFn a := by
    have hBp_eq : BpFn a = 30000 * (DQFn a + LFn a + 2) + 100 := by
      simp only [BpFn, DQFn, DPFn, NFn]; omega
    have hspec := findPrimeAbove_spec (B := BpFn a) (by omega)
    rw [hpFn]
    exact ⟨hspec.1, hBp_eq ▸ hspec.2⟩
  refine ⟨⟨R_out, W_out, hR_out_pt, hW_out_pt,
    fun q => outerQueriesCfg (cfgOf q.1) q.2, hqueries_pt,
    fun a ρ => length_outerQueriesCfg (cfgOf a) ρ,
    fun q => outerVerdictCfg (cfgOf q.1.1) q.1.2 q.2, hverdict_pt, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨hle, hlt, hsat_iff⟩ := hmem a
    obtain ⟨c, hcode_eq, -, hdec⟩ :=
      @Decoder.exists_decoder k State hfin hdecEq tm (frame a) (n a) (T a) hlt hle
    have hcode_a : c.code = codeFn a := by rw [hcodeFn]; exact hcode_eq
    have hsat : (SuccinctVerifier.toCNF c).Satisfiable :=
      (satisfiable_toCNF_iff_succinctCNF tm hlt hle c hdec).mpr (hsat_iff.mp ha)
    have hS_eq : c.size = SFn a := by rw [← c.length_code_fst, hcode_a]
    obtain ⟨hp_prime, hp_gt⟩ := hp_spec a
    have hb_lt : pFn a < 2 ^ bFn a := Nat.lt_size_self (pFn a)
    have hW_le : (QFn a + SFn a + (3 * SFn a + 3 * (LFn a + 1)) + 1) * bFn a ≤ W_out a.length := by
      simpa [W_out, DQFn, DPFn, NFn] using hcW a
    have hcomp := outer_complete_of_satisfiable (R_pad := R_out a.length) (W_pad := W_out a.length)
      (κ := κFn a) c hS_eq hsat hp_prime hp_gt hb_lt hW_le
    simpa only [cfgOf, hcode_a, QFn, LFn, SFn, NFn, DQFn, DPFn, bFn, κFn, MFn] using hcomp
  · intro a haNot pf _
    obtain ⟨hle, hlt, hsat_iff⟩ := hmem a
    obtain ⟨c, hcode_eq, -, hdec⟩ :=
      @Decoder.exists_decoder k State hfin hdecEq tm (frame a) (n a) (T a) hlt hle
    have hcode_a : c.code = codeFn a := by rw [hcodeFn]; exact hcode_eq
    have hunsat : ¬ (SuccinctVerifier.toCNF c).Satisfiable := fun hsat =>
      haNot (hsat_iff.mpr ((satisfiable_toCNF_iff_succinctCNF tm hlt hle c hdec).mp hsat))
    have hS_eq : c.size = SFn a := by rw [← c.length_code_fst, hcode_a]
    obtain ⟨hp_prime, hp_gt⟩ := hp_spec a
    have hL1 : 1 ≤ LFn a := by simp only [LFn, Tableau.labelBits]; omega
    have hκ_le : MFn a * pFn a * 1000000 ≤ 2 ^ κFn a := by
      have hMp : MFn a ≤ pFn a := by simp only [MFn, DQFn, DPFn, NFn] at hp_gt ⊢; omega
      have hpb : pFn a < 2 ^ bFn a := Nat.lt_size_self (pFn a)
      have hp2 : pFn a * pFn a ≤ 2 ^ (2 * bFn a) := by
        rw [two_mul, pow_add]; exact Nat.mul_le_mul hpb.le hpb.le
      have h20 : 1000000 ≤ 2 ^ 20 := by norm_num
      calc MFn a * pFn a * 1000000
          ≤ pFn a * pFn a * 2 ^ 20 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hMp) h20
        _ ≤ 2 ^ (2 * bFn a) * 2 ^ 20 := Nat.mul_le_mul_right _ hp2
        _ = 2 ^ κFn a := by rw [← pow_add]
    have hR_le : 2 + MFn a * κFn a ≤ R_out a.length := by simpa [R_out] using hcR a
    have hsound := outer_sound_of_not_satisfiable (R_pad := R_out a.length) (b := bFn a)
      c hS_eq hL1 hunsat hp_prime hp_gt hκ_le hR_le pf
    simpa only [cfgOf, hcode_a, QFn, LFn, SFn, NFn, DQFn, DPFn, bFn, κFn, MFn] using hsound

end Papers.arxiv_2403_02543
