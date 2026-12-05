/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolun Li, Srijoni Majumdar, Evangelos
   Pournaras, "Send Message to the Future? Blockchain-based Time Machines for Decentralized
   Reveal of Locked Information", arXiv:2401.05947, https://arxiv.org/abs/2401.05947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2401_05947.ComputationalSecrecy
import Papers.arxiv_2401_05947.SymbolicSecrecy
import Papers.arxiv_2401_05947.Verifiability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Appendix A Numerical Example and Non-Degenerate Protocol Witnesses

This module verifies every numerical computation in Appendix A ("Numerical Example for the
Cryptographic Protocol", `main.tex:521-531`) of Li, Majumdar, and Pournaras (`arXiv:2401.05947`),
and provides unconditional, non-degenerate concrete witnesses establishing joint satisfiability
of all protocol, verifiability, symbolic-secrecy, and computational-secrecy hypotheses.

## Main definitions

- `Papers.arxiv_2401_05947.appendixAParams`, `appendixAPk`, `appendixAShare`,
  `appendixAAlpha`: the exact 4-holder, threshold-3 numerical protocol instance modulo `23` with
  generator `g₁ = 11`, `sk = (3, 4, 5, 6)`, `k = 22`, and `r = 7` (`main.tex:526-530`).
- `Papers.arxiv_2401_05947.zmodPairingGroupFamily`: a concrete prime-order
  `Cslib.Crypto.PairingGroupFamily` indexed by all primes `q` over `ZMod q`.

## Main results

- `Papers.arxiv_2401_05947.appendixA_publicKeys`, `appendixA_broadcast`, `appendixA_shares`,
  `appendixA_sharingPoly`, `appendixA_evals`, `appendixA_ciphertexts`, `appendixA_recover_eval_3`,
  `appendixA_reconstruct_123`, `appendixA_reconstruct_all_triples`: complete verification of
  Appendix A (`main.tex:526-530`).
- `Papers.arxiv_2401_05947.nonvacuity_verifiability_honest_and_malicious`: unconditional
  non-degenerate witness of Lemma 6.4 for both consistent and inconsistent client broadcasts.
- `Papers.arxiv_2401_05947.nonvacuity_symbolic_secrecy_and_recovery`: unconditional
  non-degenerate witness of Lemmas 6.1–6.3 alongside threshold-`3` secret recovery in `Derivable`.
- `Papers.arxiv_2401_05947.nonvacuity_computational_three_holders`: unconditional
  non-degenerate witness of `lemma_6_1_computational_three_holders` over `ZMod 23`.
-/

namespace Papers.arxiv_2401_05947

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Turing.MultiTapeTM

/-! ### Appendix A: Exact Numerical Example (`main.tex:523-530`) -/

local instance instFactPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- The Shamir evaluation parameters of Appendix A (`main.tex:526-530`): 4 secret holders at
points `1, 2, 3, 4 ∈ ZMod 23` with reconstruction threshold `t = 3` (`params.threshold = 2`). -/
def appendixAParams : Shamir.Params (ZMod 23) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.1 + 1 : ℕ) : ZMod 23)
  point_injective := by decide
  point_nonzero := by decide

/-- Generator `g₁ = 11` in `(ZMod 23)ˣ` (`main.tex:526`). -/
def appendixAG1 : ZMod 23 := 11

/-- Secret keys `sk₁ = 3, sk₂ = 4, sk₃ = 5, sk₄ = 6` (`main.tex:526`). -/
def appendixASk : Fin 4 → ℕ := ![3, 4, 5, 6]

/-- Client secret key `k = 22 ∈ ZMod 23` (`main.tex:528`). -/
def appendixAK : ZMod 23 := 22

/-- Client random exponent `r = 7` (`main.tex:528`). -/
def appendixAR : ℕ := 7

/-- Public keys `pk_i = g₁^{sk_i} mod 23` (`main.tex:526`). -/
def appendixAPk (i : Fin 4) : ZMod 23 := appendixAG1 ^ appendixASk i

/-- Secret shares `s_i = pk_i^r mod 23` (`main.tex:528`). -/
def appendixAShare (i : Fin 4) : ZMod 23 := appendixAPk i ^ appendixAR

/-- Published XOR ciphertexts `α_i = P(i).val ^^^ s_i.val` (`main.tex:528`). -/
noncomputable def appendixAAlpha (i : Fin 4) : ℕ :=
  maskedEval appendixAParams (OneTimeMask.zmodNatXor 23) appendixAK appendixAShare i

/-- Exact public keys `pk₁ = 20, pk₂ = 13, pk₃ = 5, pk₄ = 9` (`main.tex:526`). -/
theorem appendixA_publicKeys : appendixAPk = ![20, 13, 5, 9] := by
  ext i
  fin_cases i <;> decide

/-- Exact client broadcast `g₁^r = 11^7 ≡ 7 (mod 23)` (`main.tex:528`). -/
theorem appendixA_broadcast : appendixAG1 ^ appendixAR = 7 := by decide

/-- Exact secret shares `s₁ = 21, s₂ = 9, s₃ = 17, s₄ = 4` (`main.tex:528`). -/
theorem appendixA_shares : appendixAShare = ![21, 9, 17, 4] := by
  ext i
  fin_cases i <;> decide

/-- Each holder derives the exact same share `(g₁^r)^{sk_i} = pk_i^r` (`main.tex:530`). -/
theorem appendixA_holder_share_agreement (i : Fin 4) :
    (appendixAG1 ^ appendixAR) ^ appendixASk i = appendixAShare i := by
  fin_cases i <;> decide

/-- The client's Lagrange polynomial interpolating `(0, 22), (1, 21), (2, 9)` over `ZMod 23` is
`P(x) = 6x² + 16x + 22` (`main.tex:528`). -/
theorem appendixA_sharingPoly :
    sharingPoly appendixAParams appendixAK appendixAShare =
      Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 16 * Polynomial.X + Polynomial.C 22 := by
  classical
  let P := sharingPoly appendixAParams appendixAK appendixAShare
  let Q : Polynomial (ZMod 23) :=
    Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 16 * Polynomial.X + Polynomial.C 22
  let pts : Finset (Fin 3) := Finset.univ
  let v : Fin 3 → ZMod 23 := fun j ↦ (j.1 : ZMod 23)
  have hv : Set.InjOn v pts := by
    intro a _ b _ hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hPdeg : P.degree < (pts.card : WithBot ℕ) := by
    have hdeg := sharingPoly_degree_lt appendixAParams appendixAK appendixAShare
    have hth : appendixAParams.threshold + 1 = pts.card := by
      simp [appendixAParams, pts]
    simpa only [P, hth] using hdeg
  have hQdeg : Q.degree < (pts.card : WithBot ℕ) := by
    have hnd : Q.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    by_cases hQ0 : Q = 0
    · simp only [hQ0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe pts.card
    · rw [Polynomial.degree_eq_natDegree hQ0]
      exact_mod_cast (Nat.lt_succ_of_le hnd)
  have heval : ∀ j : Fin 3, P.eval (v j) = Q.eval (v j) := by
    intro j
    fin_cases j
    · have hP0 := sharingPoly_eval_zero appendixAParams appendixAK appendixAShare
      change P.eval 0 = Q.eval 0
      rw [hP0]
      simp [Q, appendixAK]
    · have hP1 := sharingPoly_eval_direct appendixAParams appendixAK appendixAShare
        (i := (0 : Fin 4)) (by decide)
      have hv1 : appendixAParams.point 0 = 1 := rfl
      rw [hv1] at hP1
      change P.eval 1 = Q.eval 1
      rw [hP1, appendixA_shares]
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Matrix.cons_val_zero]
      decide
    · have hP2 := sharingPoly_eval_direct appendixAParams appendixAK appendixAShare
        (i := (1 : Fin 4)) (by decide)
      have hv2 : appendixAParams.point 1 = 2 := rfl
      rw [hv2] at hP2
      change P.eval 2 = Q.eval 2
      rw [hP2, appendixA_shares]
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      decide
  change P = Q
  rw [Lagrange.eq_interpolate hv hPdeg, Lagrange.eq_interpolate hv hQdeg]
  exact congrArg (Lagrange.interpolate pts v) (funext heval)

/-- Exact evaluations `P(3) = 9` and `P(4) = 21` in `ZMod 23` (`main.tex:528`). -/
theorem appendixA_evals :
    (sharingPoly appendixAParams appendixAK appendixAShare).eval 3 = 9 ∧
      (sharingPoly appendixAParams appendixAK appendixAShare).eval 4 = 21 := by
  rw [appendixA_sharingPoly]
  constructor <;> (simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]; decide)

/-- Exact XOR ciphertexts `α₃ = 9 ^^^ 17 = 24` and `α₄ = 21 ^^^ 4 = 17` (`main.tex:528`). -/
theorem appendixA_ciphertexts :
    appendixAAlpha 2 = 24 ∧ appendixAAlpha 3 = 17 := by
  have hev := appendixA_evals
  have hsh := appendixA_shares
  have hs2 : appendixAShare 2 = 17 := by rw [hsh]; rfl
  have hs3 : appendixAShare 3 = 4 := by rw [hsh]; rfl
  have hp2 : appendixAParams.point 2 = 3 := rfl
  have hp3 : appendixAParams.point 3 = 4 := rfl
  constructor
  · rw [appendixAAlpha, maskedEval_zmodNatXor, hp2, hev.1, hs2]
    decide
  · rw [appendixAAlpha, maskedEval_zmodNatXor, hp3, hev.2, hs3]
    decide

/-- Holder 3 decrypts `α₃ = 24` with `s₃ = 17` to recover `P(3) = 9` (`main.tex:530`). -/
theorem appendixA_recover_eval_3 :
    recoverEval appendixAParams (OneTimeMask.zmodNatXor 23) appendixAAlpha 2 17 = 9 := by
  have hc := appendixA_ciphertexts.1
  rw [recoverEval_zmodNatXor_of_le appendixAParams appendixAAlpha (by decide) 17, hc]
  decide

/-- Reconstructing `k = 22` from the three shares `{s₁, s₂, s₃}` (`main.tex:530`). -/
theorem appendixA_reconstruct_123 :
    reconstructKey appendixAParams (OneTimeMask.zmodNatXor 23) appendixAAlpha {0, 1, 2}
      (fun i ↦ appendixAShare i.1) = 22 := by
  refine reconstructKey_eq_secret appendixAParams (OneTimeMask.zmodNatXor 23) appendixAK
    appendixAShare (S := {0, 1, 2}) ?_
  change appendixAParams.threshold + 1 ≤ ({0, 1, 2} : Finset (Fin 4)).card
  decide

/-- Reconstructing `k = 22` from ANY 3-element subset of the 4 secret holders (`main.tex:530`). -/
theorem appendixA_reconstruct_all_triples {S : Finset (Fin 4)} (hS : 3 ≤ S.card) :
    reconstructKey appendixAParams (OneTimeMask.zmodNatXor 23) appendixAAlpha S
      (fun i ↦ appendixAShare i.1) = 22 :=
  reconstructKey_eq_secret appendixAParams (OneTimeMask.zmodNatXor 23) appendixAK
    appendixAShare hS

/-! ### Concrete Prime-Order `PairingGroupFamily` Witness and Joint Non-Vacuity -/

/-- Prime-modulus parameter descriptors `{ q : ℕ // q.Prime }` for `zmodPairingGroupFamily`. -/
abbrev PrimeModDesc : Type := {q : ℕ // q.Prime}

/-- Binary encoding of a prime modulus descriptor. -/
def encPrimeModDesc : PrimeModDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNat

/-- Binary modular addition on encoded `ZMod q` elements. -/
def zmodAddEncoded : PrimeModDesc × List Bool × List Bool → List Bool
  | (d, x, y) => ((ofBits x + ofBits y) % d.1).bits

/-- Binary modular scalar multiplication on encoded `ZMod q` elements. -/
def zmodSmulEncoded : PrimeModDesc × ℕ × List Bool → List Bool
  | (d, a, x) => ((a * ofBits x) % d.1).bits

/-- Binary modular multiplication for the encoded bilinear pairing on `ZMod q`. -/
def zmodPairEncoded : PrimeModDesc × List Bool × List Bool → List Bool
  | (d, x, y) => ((ofBits x * ofBits y) % d.1).bits

/-- Concrete prime-order additive cyclic group family over `ZMod q` (for every prime `q`) with
polynomial-time binary modular arithmetic. -/
def zmodPrimeOrderGroupFamily : PrimeOrderGroupFamily where
  Desc := PrimeModDesc
  encDesc := encPrimeModDesc
  order d := d.1
  prime_order d := d.2
  Carrier d := ZMod d.1
  generator _ := 1
  card_carrier d := Nat.card_zmod d.1
  generator_ne_zero d := by
    let _ : Fact d.1.Prime := ⟨d.2⟩
    exact one_ne_zero
  encode _ x := x.val.bits
  encode_injective d x y h := by
    let _ : NeZero d.1 := ⟨d.2.ne_zero⟩
    exact ZMod.val_injective d.1 (encNat.injective h)
  add := zmodAddEncoded
  add_encode d x y := by
    let _ : NeZero d.1 := ⟨d.2.ne_zero⟩
    simp only [zmodAddEncoded, ofBits_bits, ZMod.val_add]
  smul := zmodSmulEncoded
  smul_encode d a x := by
    let _ : NeZero d.1 := ⟨d.2.ne_zero⟩
    simp only [zmodSmulEncoded, ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.of_eq fun _ ↦ rfl
  computableInPolyTime_generator := by
    have hconst : ComputableInPolyTime (fun _ : PrimeModDesc ↦ (1 : ℕ).bits)
        encPrimeModDesc encBits := by fun_prop
    exact hconst.of_enc_eq fun d ↦ by
      let _ : Fact (1 < d.1) := ⟨d.2.one_lt⟩
      simp only [ZMod.val_one]
  computableInPolyTime_add := by
    change ComputableInPolyTime (fun p ↦ zmodAddEncoded p) _ _
    have hval : ComputableInPolyTime (Subtype.val : PrimeModDesc → ℕ) encPrimeModDesc encNat :=
      ComputableInPolyTime.of_eq fun _ ↦ rfl
    simpa only [zmodAddEncoded, encNat_apply, Function.comp_def] using
      (ComputableInPolyTime.binary_mod'
        (input := encPair encPrimeModDesc (encPair encBits encBits))
        (left := fun p ↦ ofBits p.2.1 + ofBits p.2.2) (right := fun p ↦ p.1.1)
        (by fun_prop) (by fun_prop)).encoding_comp
  computableInPolyTime_smul := by
    change ComputableInPolyTime (fun p ↦ zmodSmulEncoded p) _ _
    have hval : ComputableInPolyTime (Subtype.val : PrimeModDesc → ℕ) encPrimeModDesc encNat :=
      ComputableInPolyTime.of_eq fun _ ↦ rfl
    simpa only [zmodSmulEncoded, encNat_apply, Function.comp_def] using
      (ComputableInPolyTime.binary_mod'
        (input := encPair encPrimeModDesc (encPair encNat encBits))
        (left := fun p ↦ p.2.1 * ofBits p.2.2) (right := fun p ↦ p.1.1)
        (by fun_prop) (by fun_prop)).encoding_comp

/-- Concrete prime-order `Cslib.Crypto.PairingGroupFamily` indexed by all primes `q`, with
`G₀ = G₁ = G_T = ZMod q` and non-degenerate bilinear pairing `e(a, b) = a * b`. -/
def zmodPairingGroupFamily : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator
    zmodPrimeOrderGroupFamily
    zmodPrimeOrderGroupFamily.self
    zmodPrimeOrderGroupFamily.self
    (fun (d : PrimeModDesc) (a b : ZMod d.1) ↦ a * b)
    (fun (d : PrimeModDesc) (α β : ZMod d.1) ↦ by
      change (α • (1 : ZMod d.1)) * (β • (1 : ZMod d.1)) = (α * β) • (1 : ZMod d.1)
      simp only [smul_eq_mul, mul_one])
    zmodPairEncoded
    (fun (d : PrimeModDesc) (u v : ZMod d.1) ↦ by
      let _ : NeZero d.1 := ⟨d.2.ne_zero⟩
      simp only [zmodPairEncoded, zmodPrimeOrderGroupFamily, ofBits_bits, ZMod.val_mul])
    (by
      change ComputableInPolyTime (fun p ↦ zmodPairEncoded p)
        (encPair encPrimeModDesc (encPair encBits encBits)) encBits
      have hval : ComputableInPolyTime (Subtype.val : PrimeModDesc → ℕ) encPrimeModDesc encNat :=
        ComputableInPolyTime.of_eq fun _ ↦ rfl
      simpa only [zmodPairEncoded, encNat_apply, Function.comp_def] using
        (ComputableInPolyTime.binary_mod'
          (input := encPair encPrimeModDesc (encPair encBits encBits))
          (left := fun p ↦ ofBits p.2.1 * ofBits p.2.2) (right := fun p ↦ p.1.1)
          (by fun_prop) (by fun_prop)).encoding_comp)

/-- Concrete prime descriptor `q = 23` for `zmodPairingGroupFamily`. -/
def descPrime23 : zmodPairingGroupFamily.G₀.Desc :=
  ⟨23, by decide⟩

/-- **Unconditional non-degenerate witness for Lemma 6.4 (`Verifiability.lean`)**: on the prime-23
pairing group with secret key `sk = 3 ≠ 0`,
1. an honest broadcast `(7 • 1, 7 • 1)` passes `verifyClient`, certifies `s = 21` uniquely via
   `verifyShare`, and rejects tampered share `s' = 20`;
2. a dishonest broadcast `(7 • 1, 5 • 1)` (`7 ≠ 5`) fails both `verifyShare` and `verifyClient`,
   publicly identifying the client as dishonest. -/
theorem nonvacuity_verifiability_honest_and_malicious :
    let P := zmodPairingGroupFamily
    let d := descPrime23
    let sk : ZMod (P.G₀.order d) := 3
    let pk := publicKey P d sk
    let a : P.G₀.Carrier d := (7 : ZMod (P.G₀.order d)) • P.G₀.generator d
    let bGood : P.G₁.Carrier d := (7 : ZMod (P.G₀.order d)) • P.G₁.generator d
    let bBad : P.G₁.Carrier d := (5 : ZMod (P.G₀.order d)) • P.G₁.generator d
    let s := holderShare P d a sk
    (verifyClient P d a bGood ∧ verifyShare P d pk bGood s ∧
        ¬ verifyShare P d pk bGood ((20 : ZMod (P.G₀.order d)) • P.G₀.generator d)) ∧
      (¬ verifyShare P d pk bBad s ∧ ¬ verifyClient P d a bBad) := by
  let P := zmodPairingGroupFamily
  let d := descPrime23
  refine ⟨?_, ?_⟩
  · have hclient : verifyClient P d
        ((7 : ZMod (P.G₀.order d)) • P.G₀.generator d)
        ((7 : ZMod (P.G₀.order d)) • P.G₁.generator d) :=
      (verifyClient_iff_scalars_eq P d 7 7).mpr rfl
    have hiff := verifyShare_iff_eq_holderShare_of_verifyClient P d hclient 3
    refine ⟨hclient, (hiff _).mpr rfl, fun hbad ↦ ?_⟩
    have heq := (hiff _).mp hbad
    have hsc : (20 : ZMod (P.G₀.order d)) = 3 * 7 := by
      have h1 : (20 : ZMod (P.G₀.order d)) • P.G₀.generator d =
          ((3 : ZMod (P.G₀.order d)) * 7) • P.G₀.generator d :=
        heq.trans (holderShare_smul_generator P d 7 3)
      exact P.G₀.smul_generator_injective d h1
    exact absurd hsc (by decide)
  · exact not_verifyShare_of_ne_scalars P d
      (r := (7 : ZMod (P.G₀.order d))) (r' := (5 : ZMod (P.G₀.order d)))
      (sk := (3 : ZMod (P.G₀.order d))) (by decide) (by decide)

/-- **Unconditional non-degenerate witness for Lemmas 6.1–6.3 (`SymbolicSecrecy.lean`)**:
in a 4-holder, threshold-3 system (`n = 4 ≥ 3`, `t = 3 > 4/2`), a 2-holder malicious coalition
`C = {0, 1}` derives its own shares `s_0, s_1` yet cannot derive `k` or honest shares `s_2, s_3`;
once honest holder `2` also reveals `s_2`, the threshold-3 reveal set `{0, 1, 2}` derives `k`. -/
theorem nonvacuity_symbolic_secrecy_and_recovery :
    let C : Finset (Fin 4) := {0, 1}
    Derivable 4 3 (coalitionKnowledge 4 3 C) (.g1 (shareExp 0)) ∧
      ¬ Derivable 4 3 (coalitionKnowledge 4 3 C) (.payload secretKeyTerm) ∧
      ¬ Derivable 4 3 (coalitionKnowledge 4 3 C) (.g1 (shareExp 2)) ∧
      Derivable 4 3 (revealedKnowledge 4 3 {0, 1, 2}) (.payload secretKeyTerm) := by
  have hL63 := lemma_6_3_adversarial_secret_holders (n := 4) (t := 3)
    (by decide) (by decide) (by decide) ({0, 1} : Finset (Fin 4)) (by decide)
  refine ⟨coalition_derivable_own_share (by decide), hL63.1,
    (hL63.2.1 2 (by decide)).1, threshold_revealed_derivable_secretKey (by decide)⟩

/-- Three-holder, threshold-3 Shamir parameters over `ZMod 23` matching Lemma 6.1
(`main.tex:349`). -/
def threeHolderParams23 : Shamir.Params (ZMod 23) (Fin 3) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.1 + 1 : ℕ) : ZMod 23)
  point_injective := by decide
  point_nonzero := by decide

/-- **Unconditional non-degenerate witness for `ComputationalSecrecy.lean`**: over the prime-23
pairing group with 3 holders and threshold 3 (`main.tex:349`), the trivial zero-returning adversary
satisfies the exact co-CDH advantage identity. -/
theorem nonvacuity_computational_three_holders :
    externalShareAdvantage zmodPairingGroupFamily descPrime23 (F := ZMod 23) threeHolderParams23
      (id : zmodPairingGroupFamily.G₀.Carrier descPrime23 → ZMod 23) 0
      (fun _ _ _ _ ↦ pure (0 : zmodPairingGroupFamily.G₀.Carrier descPrime23)) =
    coCdhAdvantage (zmodPairingGroupFamily.G₀.order descPrime23)
      (zmodPairingGroupFamily.G₀.generator descPrime23)
      (zmodPairingGroupFamily.G₁.generator descPrime23)
      (externalToCoCDH zmodPairingGroupFamily descPrime23 (F := ZMod 23) (n := 2) 0
        (fun _ _ _ _ ↦ pure (0 : zmodPairingGroupFamily.G₀.Carrier descPrime23))) :=
  lemma_6_1_computational_three_holders zmodPairingGroupFamily descPrime23 (F := ZMod 23)
    threeHolderParams23 rfl
    (id : zmodPairingGroupFamily.G₀.Carrier descPrime23 → ZMod 23) 0
    (fun _ _ _ _ ↦ pure (0 : zmodPairingGroupFamily.G₀.Carrier descPrime23))

end Papers.arxiv_2401_05947
