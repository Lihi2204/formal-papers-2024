module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Yue Ju, Zhongwen Zhu, Ashish
   Khisti, "Secure Inference for Vertically Partitioned Data Using Multiparty Homomorphic
   Encryption", arXiv:2405.03775, https://arxiv.org/abs/2405.03775. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption
public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Core Definitions for RLWE-Based Multiparty Homomorphic Encryption (`arXiv:2405.03775`)

This module defines the ciphertext polynomial ring `R_{Q_L} = ℤ_{Q_L}[X] / (X^N + 1)` and the
multiparty homomorphic encryption (MPHE) operations used in Shuangyi Chen, Yue Ju, Zhongwen Zhu,
and Ashish Khisti, *Secure Inference for Vertically Partitioned Data Using Multiparty Homomorphic
Encryption* (`arXiv:2405.03775`, Sections II-A and IV).

The polynomial ring is represented canonically by `Cslib.Negacyclic (ZMod q) n`, which is
algebra-isomorphic to `AdjoinRoot ((X : (ZMod q)[X]) ^ n + 1)` via `Cslib.Crypto.negacyclicEquiv`.
Keys, ciphertexts, and bit-encoding operations bridge directly to the rank-`1` case of
`CslibFrontier.Crypto.Computational.SIS.ModuleEncryption`.

## Main definitions

* `Papers.arxiv_2405_03775.ciphertextModulus`: leveled modulus `Q_L = ∏ i, q_i`.
* `Papers.arxiv_2405_03775.CiphertextRing`: canonical negacyclic ciphertext ring
  `ℤ_q[X] / (X^n + 1)` (`Cslib.Negacyclic (ZMod q) n`).
* `Papers.arxiv_2405_03775.PublicKey`, `Papers.arxiv_2405_03775.Ciphertext`: RLWE public-key
  and ciphertext structures over `CiphertextRing n q`.
* `Papers.arxiv_2405_03775.keyGenShare`, `Papers.arxiv_2405_03775.dKeyGen`,
  `Papers.arxiv_2405_03775.collectiveSecretKey`: distributed key generation (`MPHE.KeyGen` and
  `MPHE.DKeyGen`).
* `Papers.arxiv_2405_03775.encrypt`, `Papers.arxiv_2405_03775.decPhase`,
  `Papers.arxiv_2405_03775.decryptBits`: RLWE encryption (`MPHE.Enc`), CKKS decryption phase, and
  exact threshold bit decryption.
* `Papers.arxiv_2405_03775.evalAdd`, `Papers.arxiv_2405_03775.evalSum`,
  `Papers.arxiv_2405_03775.evalPlainMul`, `Papers.arxiv_2405_03775.evalMul`,
  `Papers.arxiv_2405_03775.galoisAut`, `Papers.arxiv_2405_03775.evalRot`: homomorphic
  evaluation operations (`MPHE.Eval` for `Add`, plaintext/ciphertext `Mul`, and `Rot`).
* `Papers.arxiv_2405_03775.pubKeySwitchShare`, `Papers.arxiv_2405_03775.pubKeySwitchAgg`,
  `Papers.arxiv_2405_03775.aggDecPhase`, `Papers.arxiv_2405_03775.aggDecBits`: collective
  public-key switching and coordinator decryption (`MPHE.PubKeySwitch` and `MPHE.Agg-Dec`).
* `Papers.arxiv_2405_03775.reconstructShare`, `Papers.arxiv_2405_03775.distributedDecPhase`,
  `Papers.arxiv_2405_03775.distributedDecBits`: direct partial-decryption reconstruction
  (`MPHE.Reconstruct` and `MPHE.Dec`).

## Main results

* `Papers.arxiv_2405_03775.neZero_ciphertextModulus`: the product of prime moduli is nonzero.
* `Papers.arxiv_2405_03775.ciphertextRingEquiv`,
  `Papers.arxiv_2405_03775.ciphertextRingEquivPowTwo`: algebra isomorphism between
  `CiphertextRing n q` and `AdjoinRoot ((X : (ZMod q)[X]) ^ n + 1)`.
* `Papers.arxiv_2405_03775.toModuleLWE_rlwePublicKey`,
  `Papers.arxiv_2405_03775.toModuleLWE_encrypt`,
  `Papers.arxiv_2405_03775.decryptBits_eq_moduleLWEDecrypt`: exact correspondence with rank-`1`
  `Cslib.Crypto` Module-LWE encryption.
-/

public section

namespace Papers.arxiv_2405_03775

open Cslib Cslib.Crypto
open scoped Polynomial

/-! ### Ciphertext Modulus and Cyclotomic Ring -/

/-- The initial leveled ciphertext modulus `Q_L = ∏ i : Fin (L + 1), q_i` (Section II-A,
`main.tex:173`). -/
@[expose] def ciphertextModulus {L : ℕ} (q : Fin (L + 1) → ℕ) : ℕ :=
  ∏ i : Fin (L + 1), q i

/-- A product of prime moduli is strictly positive. -/
theorem ciphertextModulus_pos {L : ℕ} {q : Fin (L + 1) → ℕ} (hq : ∀ i, Nat.Prime (q i)) :
    0 < ciphertextModulus q :=
  Finset.prod_pos fun i _ => (hq i).pos

/-- Specialization of `ciphertextModulus` to a two-prime modulus chain `![q0, q1]`. -/
theorem ciphertextModulus_fin_two (q0 q1 : ℕ) :
    ciphertextModulus ![q0, q1] = q0 * q1 := by
  simp [ciphertextModulus, Fin.prod_univ_two]

/-- A product of prime moduli is nonzero. -/
theorem neZero_ciphertextModulus {L : ℕ} {q : Fin (L + 1) → ℕ} (hq : ∀ i, Nat.Prime (q i)) :
    NeZero (ciphertextModulus q) :=
  ⟨Nat.ne_of_gt (ciphertextModulus_pos hq)⟩

/-- A product of `L + 1` prime moduli is at least `2`, making `ZMod (ciphertextModulus q)`
nontrivial. -/
theorem nontrivial_zmod_ciphertextModulus {L : ℕ} {q : Fin (L + 1) → ℕ}
    (hq : ∀ i, Nat.Prime (q i)) : Nontrivial (ZMod (ciphertextModulus q)) := by
  have hge : 2 ≤ ciphertextModulus q := by
    have h0 : 2 ≤ q 0 := (hq 0).two_le
    have h1 : 1 ≤ ∏ i ∈ Finset.univ.erase (0 : Fin (L + 1)), q i :=
      Finset.one_le_prod fun i _ => (hq i).one_le
    have hprod : ciphertextModulus q =
        q 0 * ∏ i ∈ Finset.univ.erase (0 : Fin (L + 1)), q i := by
      rw [ciphertextModulus, Finset.mul_prod_erase Finset.univ q (Finset.mem_univ 0)]
    rw [hprod]
    calc 2 = 2 * 1 := (mul_one 2).symm
      _ ≤ q 0 * ∏ i ∈ Finset.univ.erase (0 : Fin (L + 1)), q i := Nat.mul_le_mul h0 h1
  have : Fact (1 < ciphertextModulus q) := ⟨by omega⟩
  infer_instance

/-- The ciphertext polynomial ring `R_q = ℤ_q[X] / (X^n + 1)`, represented canonically as
`Cslib.Negacyclic (ZMod q) n` (Section II-A, `main.tex:173`). -/
abbrev CiphertextRing (n q : ℕ) : Type :=
  Negacyclic (ZMod q) n

/-- For any `n ≠ 0` and nontrivial `ZMod q`, `CiphertextRing n q` is algebra-isomorphic to
Mathlib's quotient ring `AdjoinRoot ((X : (ZMod q)[X]) ^ n + 1) ≅ ℤ_q[X] / (X^n + 1)`. -/
noncomputable def ciphertextRingEquiv {n q : ℕ} [Nontrivial (ZMod q)] (hn : n ≠ 0) :
    CiphertextRing n q ≃ₐ[ZMod q] AdjoinRoot ((Polynomial.X : (ZMod q)[X]) ^ n + 1) :=
  negacyclicEquiv hn

/-- Power-of-two specialization `R_{Q_L} ≃ₐ ℤ_{Q_L}[X] / (X^{2^k} + 1)` matching Section II-A
(`main.tex:173`), where the cyclotomic dimension is a power of two. -/
noncomputable def ciphertextRingEquivPowTwo (k q : ℕ) [Nontrivial (ZMod q)] :
    CiphertextRing (2 ^ k) q ≃ₐ[ZMod q]
      AdjoinRoot ((Polynomial.X : (ZMod q)[X]) ^ (2 ^ k) + 1) :=
  ciphertextRingEquiv (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k))

/-! ### Public Keys and Ciphertexts -/

/-- An RLWE public key `(a, b)` over `CiphertextRing n q`, consisting of the common random
polynomial `a` (`crs`) and the public ring element `b = a * s + e` (`pub`). -/
@[ext]
structure PublicKey (n q : ℕ) where
  /-- Common random ring element `a ∈ R_q`. -/
  crs : CiphertextRing n q
  /-- Public key component `b = a * s + e ∈ R_q`. -/
  pub : CiphertextRing n q
  deriving DecidableEq

/-- An RLWE / CKKS ciphertext `(c₁, c₀)` over `CiphertextRing n q`, satisfying the decryption
phase relation `c₀ - c₁ * s = m + err`. -/
@[ext]
structure Ciphertext (n q : ℕ) where
  /-- Masking component `c₁ = a * r + e₁ ∈ R_q`. -/
  c1 : CiphertextRing n q
  /-- Body component `c₀ = b * r + e₂ + m ∈ R_q`. -/
  c0 : CiphertextRing n q
  deriving DecidableEq

namespace Ciphertext

variable {n q : ℕ}

instance : Zero (Ciphertext n q) := ⟨⟨0, 0⟩⟩
instance : Add (Ciphertext n q) := ⟨fun x y => ⟨x.c1 + y.c1, x.c0 + y.c0⟩⟩
instance : Neg (Ciphertext n q) := ⟨fun x => ⟨-x.c1, -x.c0⟩⟩
instance : Sub (Ciphertext n q) := ⟨fun x y => ⟨x.c1 - y.c1, x.c0 - y.c0⟩⟩
instance : SMul ℕ (Ciphertext n q) := ⟨fun k x => ⟨k • x.c1, k • x.c0⟩⟩
instance : SMul ℤ (Ciphertext n q) := ⟨fun k x => ⟨k • x.c1, k • x.c0⟩⟩

@[simp] theorem zero_c1 : (0 : Ciphertext n q).c1 = 0 := rfl
@[simp] theorem zero_c0 : (0 : Ciphertext n q).c0 = 0 := rfl
@[simp] theorem add_c1 (x y : Ciphertext n q) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c0 (x y : Ciphertext n q) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem neg_c1 (x : Ciphertext n q) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c0 (x : Ciphertext n q) : (-x).c0 = -x.c0 := rfl
@[simp] theorem sub_c1 (x y : Ciphertext n q) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_c0 (x y : Ciphertext n q) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem nsmul_c1 (k : ℕ) (x : Ciphertext n q) : (k • x).c1 = k • x.c1 := rfl
@[simp] theorem nsmul_c0 (k : ℕ) (x : Ciphertext n q) : (k • x).c0 = k • x.c0 := rfl
@[simp] theorem zsmul_c1 (k : ℤ) (x : Ciphertext n q) : (k • x).c1 = k • x.c1 := rfl
@[simp] theorem zsmul_c0 (k : ℤ) (x : Ciphertext n q) : (k • x).c0 = k • x.c0 := rfl

instance : AddCommGroup (Ciphertext n q) :=
  Function.Injective.addCommGroup (fun x : Ciphertext n q => (x.c1, x.c0))
    (fun x y h => by
      cases x
      cases y
      cases h
      rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Projection of the masking component `c₁` of a finite sum of ciphertexts. -/
@[simp] theorem sum_c1 {ι : Type*} (s : Finset ι) (f : ι → Ciphertext n q) :
    (∑ i ∈ s, f i).c1 = ∑ i ∈ s, (f i).c1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Projection of the body component `c₀` of a finite sum of ciphertexts. -/
@[simp] theorem sum_c0 {ι : Type*} (s : Finset ι) (f : ι → Ciphertext n q) :
    (∑ i ∈ s, f i).c0 = ∑ i ∈ s, (f i).c0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Ciphertext

/-! ### Key Generation, Encryption, and Decryption (`MPHE.KeyGen`, `DKeyGen`, `Enc`) -/

section CoreOps

variable {n q : ℕ}

/-- Single-party RLWE public-key share `pk_i = a * sk_i + e_i` under common random polynomial `a`
(`MPHE.KeyGen`, Section II-A, `main.tex:175` and Section IV-A, `main.tex:313`). -/
@[expose] def keyGenShare (a sk err : CiphertextRing n q) : CiphertextRing n q :=
  a * sk + err

/-- Single-party RLWE public key `(a, a * sk + err)` generated under common polynomial `a`. -/
@[expose, simps] def rlwePublicKey (a sk err : CiphertextRing n q) : PublicKey n q :=
  ⟨a, keyGenShare a sk err⟩

/-- Distributed collective public-key aggregation `cpk = (a, ∑ i, pk_i)` (`MPHE.DKeyGen`,
Section II-A, `main.tex:176` and Section IV-A, `main.tex:314`). -/
@[expose, simps] def dKeyGen {N : ℕ} (a : CiphertextRing n q)
    (pkShares : Fin N → CiphertextRing n q) : PublicKey n q :=
  ⟨a, ∑ i : Fin N, pkShares i⟩

/-- The collective secret key `csk = ∑ i, sk_i` shared additively among the `N` clients
(Proposition 4.1, `main.tex:319`). -/
@[expose] def collectiveSecretKey {N : ℕ} (sks : Fin N → CiphertextRing n q) :
    CiphertextRing n q :=
  ∑ i : Fin N, sks i

/-- RLWE / CKKS encryption of plaintext polynomial `m ∈ R_q` under public key `pk = (a, b)` with
ephemeral randomness `r` and fresh errors `e₁, e₂` (`MPHE.Enc`, Section II-A, `main.tex:178`):
`ct = (a * r + e₁, b * r + e₂ + m)`. -/
@[expose, simps] def encrypt (pk : PublicKey n q)
    (r e1 e2 m : CiphertextRing n q) : Ciphertext n q :=
  ⟨pk.crs * r + e1, pk.pub * r + e2 + m⟩

/-- Linear decryption phase `c₀ - c₁ * sk ∈ R_q`, yielding `m + err` in approximate (CKKS)
decryption. -/
@[expose] def decPhase (sk : CiphertextRing n q) (ct : Ciphertext n q) : CiphertextRing n q :=
  ct.c0 - ct.c1 * sk

/-- Encode a binary vector `m : Fin n → Bool` into `CiphertextRing n q` via
`Cslib.Crypto.encodePolyMsg`. -/
@[expose] def encodeBits (m : Fin n → Bool) : CiphertextRing n q :=
  Negacyclic.ofCoeffs (encodePolyMsg q m)

/-- Threshold-decode a ring element in `CiphertextRing n q` back to `Fin n → Bool` via
`Cslib.Crypto.decodePolyMsg`. -/
@[expose] def decodeBits (w : CiphertextRing n q) : Fin n → Bool :=
  decodePolyMsg w.coeffs

/-- Exact bit decryption of a ciphertext under secret key `sk`. -/
@[expose] def decryptBits (sk : CiphertextRing n q) (ct : Ciphertext n q) : Fin n → Bool :=
  decodeBits (decPhase sk ct)

/-! ### Homomorphic Evaluation (`MPHE.Eval`: `Add`, `Mul`, `Rot`) -/

/-- Homomorphic ciphertext addition `MPHE.Eval(Add)` (`main.tex:179`). -/
@[expose] def evalAdd (ct1 ct2 : Ciphertext n q) : Ciphertext n q :=
  ct1 + ct2

/-- Homomorphic finite sum of ciphertexts (used in secure aggregation and encrypted
concatenation, `main.tex:197, 412`). -/
@[expose] def evalSum {ι : Type*} (s : Finset ι) (cts : ι → Ciphertext n q) : Ciphertext n q :=
  ∑ i ∈ s, cts i

/-- Homomorphic plaintext-ciphertext multiplication (used when server model weights are in
plaintext, `main.tex:416`). -/
@[expose, simps] def evalPlainMul (pt : CiphertextRing n q) (ct : Ciphertext n q) :
    Ciphertext n q :=
  ⟨pt * ct.c1, pt * ct.c0⟩

/-- Homomorphic ciphertext-ciphertext multiplication `MPHE.Eval(Mul)` (`main.tex:179`) using a
relinearization key `rlk` encrypting `sk^2` under `sk` (`decPhase sk rlk = sk * sk + e_rlk`). -/
@[expose, simps] def evalMul (rlk ct1 ct2 : Ciphertext n q) : Ciphertext n q :=
  ⟨ct1.c1 * ct2.c0 + ct1.c0 * ct2.c1 + ct1.c1 * ct2.c1 * rlk.c1,
   ct1.c0 * ct2.c0 + ct1.c1 * ct2.c1 * rlk.c0⟩

/-- Gadget-decomposed homomorphic ciphertext-ciphertext multiplication using `d` relinearization
key components `rlk ℓ` encrypting `gadget ℓ * sk^2` under `sk` for a decomposition
`∑ ℓ, digits ℓ * gadget ℓ = ct1.c1 * ct2.c1`. -/
@[expose, simps] def evalMulDecomposed {d : ℕ} (rlk : Fin d → Ciphertext n q)
    (digits : Fin d → CiphertextRing n q) (ct1 ct2 : Ciphertext n q) : Ciphertext n q :=
  ⟨ct1.c1 * ct2.c0 + ct1.c0 * ct2.c1 + ∑ ℓ : Fin d, digits ℓ * (rlk ℓ).c1,
   ct1.c0 * ct2.c0 + ∑ ℓ : Fin d, digits ℓ * (rlk ℓ).c0⟩

/-- Ring endomorphism `X ↦ X^g` on `AdjoinRoot (X^n + 1)` for any odd natural number `g`, well
defined because `(X^g)^n + 1 = (X^n)^g + 1 = (-1)^g + 1 = 0`. -/
noncomputable def adjoinRootGaloisHom (g : ℕ) (hg : Odd g) :
    AdjoinRoot ((Polynomial.X : (ZMod q)[X]) ^ n + 1) →ₐ[ZMod q]
      AdjoinRoot ((Polynomial.X : (ZMod q)[X]) ^ n + 1) :=
  AdjoinRoot.liftAlgHom ((Polynomial.X : (ZMod q)[X]) ^ n + 1)
    (Algebra.ofId (ZMod q) (AdjoinRoot ((Polynomial.X : (ZMod q)[X]) ^ n + 1)))
    (AdjoinRoot.root ((Polynomial.X : (ZMod q)[X]) ^ n + 1) ^ g) <| by
      have hroot : AdjoinRoot.root ((Polynomial.X : (ZMod q)[X]) ^ n + 1) ^ n = -1 := by
        have h0 := AdjoinRoot.eval₂_root ((Polynomial.X : (ZMod q)[X]) ^ n + 1)
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h0
        exact eq_neg_of_add_eq_zero_left h0
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
      rw [← pow_mul, mul_comm g n, pow_mul, hroot, hg.neg_one_pow, neg_add_cancel]

/-- Galois rotation endomorphism `X ↦ X^g` on `CiphertextRing n q` for odd `g`, `n ≠ 0`, and
nontrivial `ZMod q`, implementing SIMD slot permutations in CKKS (`main.tex:179`). -/
noncomputable def galoisAut [Nontrivial (ZMod q)] (hn : n ≠ 0) (g : ℕ) (hg : Odd g) :
    CiphertextRing n q →ₐ[ZMod q] CiphertextRing n q :=
  ((ciphertextRingEquiv hn).symm.toAlgHom.comp (adjoinRootGaloisHom g hg)).comp
    (ciphertextRingEquiv hn).toAlgHom

/-- Homomorphic ciphertext rotation `MPHE.Eval(Rot)` (`main.tex:179`) for any ring endomorphism
`σ : CiphertextRing n q →+* CiphertextRing n q` (in particular `galoisAut hn g hg`) and rotation
key `rtk` encrypting `σ sk` under `sk` (`decPhase sk rtk = σ sk + e_rtk`). -/
@[expose, simps] def evalRot (σ : CiphertextRing n q →+* CiphertextRing n q)
    (rtk ct : Ciphertext n q) : Ciphertext n q :=
  ⟨-(σ ct.c1 * rtk.c1), σ ct.c0 - σ ct.c1 * rtk.c0⟩

/-! ### Collective Public-Key Switching and Distributed Decryption -/

/-- Client `i`'s share `h_i` in collective public-key switching `MPHE.PubKeySwitch(ct, sk_i, tpk)`
(Section II-A, `main.tex:182`, and Section IV-B-2, `main.tex:418`). Client `0` includes `ct.c0` so
that `∑ i, h_i` is directly a ciphertext under `tpk` with zero extra arguments to `aggDecPhase`. -/
@[expose, simps] def pubKeySwitchShare {N : ℕ} (ct : Ciphertext n q)
    (skShare : CiphertextRing n q) (tpk : PublicKey n q)
    (r' e1' e2' : CiphertextRing n q) (i : Fin N) : Ciphertext n q :=
  ⟨tpk.crs * r' + e1',
   tpk.pub * r' + e2' - ct.c1 * skShare + if i.val = 0 then ct.c0 else 0⟩

/-- Aggregation of public-key-switched shares `ct' = ∑ i, h_i` (`MPHE.PubKeySwitch` /
`MPHE.Agg-Dec`, `main.tex:182-183`). -/
@[expose] def pubKeySwitchAgg {N : ℕ} (shares : Fin N → Ciphertext n q) : Ciphertext n q :=
  ∑ i : Fin N, shares i

/-- Coordinator aggregate decryption phase `MPHE.Agg-Dec({h_i}, tsk)` (`main.tex:183, 418`). -/
@[expose] def aggDecPhase (tsk : CiphertextRing n q) {N : ℕ}
    (shares : Fin N → Ciphertext n q) : CiphertextRing n q :=
  decPhase tsk (pubKeySwitchAgg shares)

/-- Coordinator exact bit decryption after aggregating public-key-switched shares. -/
@[expose] def aggDecBits (tsk : CiphertextRing n q) {N : ℕ}
    (shares : Fin N → Ciphertext n q) : Fin n → Bool :=
  decodeBits (aggDecPhase tsk shares)

/-- Client `i`'s partial decryption share `pd_i = ct.c1 * sk_i + e_i` in `MPHE.Reconstruct`
(Section II-A, `main.tex:184`, and Section IV-C, `main.tex:462-463`). -/
@[expose] def reconstructShare (ct : Ciphertext n q)
    (skShare err : CiphertextRing n q) : CiphertextRing n q :=
  ct.c1 * skShare + err

/-- Public partial-decryption aggregation `MPHE.Dec({pd_i}, ct)` (Section II-A, `main.tex:185`,
and Section IV-C, `main.tex:463`), requiring no secret key once `{pd_i}` and `ct` are known. -/
@[expose] def distributedDecPhase (ct : Ciphertext n q) {N : ℕ}
    (pds : Fin N → CiphertextRing n q) : CiphertextRing n q :=
  ct.c0 - ∑ i : Fin N, pds i

/-- Exact bit decoding of `distributedDecPhase`. -/
@[expose] def distributedDecBits (ct : Ciphertext n q) {N : ℕ}
    (pds : Fin N → CiphertextRing n q) : Fin n → Bool :=
  decodeBits (distributedDecPhase ct pds)

/-! ### Exact Bridges to `Cslib.Crypto` Rank-1 Module-LWE -/

/-- Convert a `PublicKey n q` to a rank-`1` `Cslib.Crypto.ModuleLWEPublicKey 1 n q`. -/
@[expose] def PublicKey.toModuleLWE (pk : PublicKey n q) : ModuleLWEPublicKey 1 n q :=
  (Matrix.of fun _ _ => pk.crs.coeffs, fun _ => pk.pub.coeffs)

/-- Convert a `Ciphertext n q` to a rank-`1` `Cslib.Crypto.ModuleLWECiphertext 1 n q`. -/
@[expose] def Ciphertext.toModuleLWE (ct : Ciphertext n q) : ModuleLWECiphertext 1 n q :=
  (fun _ => ct.c1.coeffs, ct.c0.coeffs)

/-- `rlwePublicKey` matches `Cslib.Crypto.moduleLWEKeyGen` at module rank `k = 1`. -/
theorem toModuleLWE_rlwePublicKey (a sk err : CiphertextRing n q) :
    (rlwePublicKey a sk err).toModuleLWE =
      moduleLWEKeyGen (Matrix.of fun _ _ => a.coeffs) (fun _ => sk.coeffs)
        (fun _ => err.coeffs) := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i
  simp [PublicKey.toModuleLWE, rlwePublicKey, keyGenShare, moduleLWEKeyGen, moduleSISMap]

/-- `encrypt` matches `Cslib.Crypto.moduleLWEEncrypt` at module rank `k = 1` for bit-encoded
messages. -/
theorem toModuleLWE_encrypt (pk : PublicKey n q) (r e1 e2 : CiphertextRing n q)
    (m : Fin n → Bool) :
    (encrypt pk r e1 e2 (encodeBits m)).toModuleLWE =
      moduleLWEEncrypt pk.toModuleLWE (fun _ => r.coeffs) (fun _ => e1.coeffs) e2.coeffs m := by
  rcases pk with ⟨a, b⟩
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i
    simp [Ciphertext.toModuleLWE, PublicKey.toModuleLWE, encrypt, moduleLWEEncrypt, moduleSISMap,
      innerPoly]
  · simp [Ciphertext.toModuleLWE, PublicKey.toModuleLWE, encrypt, encodeBits, moduleLWEEncrypt,
      innerPoly]

/-- `decryptBits` agrees identically with `Cslib.Crypto.moduleLWEDecrypt` at module rank `k = 1`. -/
theorem decryptBits_eq_moduleLWEDecrypt (sk : CiphertextRing n q) (ct : Ciphertext n q) :
    decryptBits sk ct = moduleLWEDecrypt (fun _ => sk.coeffs) ct.toModuleLWE := by
  rcases ct with ⟨c1, c0⟩
  simp [decryptBits, decodeBits, decPhase, moduleLWEDecrypt, Ciphertext.toModuleLWE, innerPoly]

/-! ### Semantic Projection and Algebraic API Lemmas -/

/-- Coefficient vector of an RLWE public-key share `keyGenShare a sk err`. -/
theorem coeffs_keyGenShare (a sk err : CiphertextRing n q) :
    (keyGenShare a sk err).coeffs = negacyclicMul a.coeffs sk.coeffs + err.coeffs := by
  simp [keyGenShare]

/-- Public-key aggregation identity for `keyGenShare`: summing `a * sk_i + e_i` yields
`a * collectiveSecretKey sks + ∑ i, e_i`. -/
theorem sum_keyGenShare {N : ℕ} (a : CiphertextRing n q)
    (sks errs : Fin N → CiphertextRing n q) :
    ∑ i : Fin N, keyGenShare a (sks i) (errs i) =
      a * collectiveSecretKey sks + ∑ i : Fin N, errs i := by
  simp only [keyGenShare, collectiveSecretKey, Finset.sum_add_distrib, Finset.mul_sum]

/-- Coefficient vector of `collectiveSecretKey sks`. -/
theorem coeffs_collectiveSecretKey {N : ℕ} (sks : Fin N → CiphertextRing n q) :
    (collectiveSecretKey sks).coeffs = ∑ i : Fin N, (sks i).coeffs := by
  simp [collectiveSecretKey]

/-- Left distributivity over `collectiveSecretKey`. -/
theorem mul_collectiveSecretKey {N : ℕ} (x : CiphertextRing n q)
    (sks : Fin N → CiphertextRing n q) :
    x * collectiveSecretKey sks = ∑ i : Fin N, x * sks i := by
  simp [collectiveSecretKey, Finset.mul_sum]

/-- Constructor elimination for `decPhase`. -/
@[simp] theorem decPhase_mk (sk c1 c0 : CiphertextRing n q) :
    decPhase sk ⟨c1, c0⟩ = c0 - c1 * sk := rfl

/-- General RLWE decryption-phase identity for `encrypt pk r e1 e2 m`. -/
theorem decPhase_encrypt_gen (pk : PublicKey n q) (sk r e1 e2 m : CiphertextRing n q) :
    decPhase sk (encrypt pk r e1 e2 m) =
      m + ((pk.pub - pk.crs * sk) * r - e1 * sk + e2) := by
  rcases pk with ⟨a, b⟩
  simp only [decPhase, encrypt_c0, encrypt_c1]
  ring

/-- Difference between `keyGenShare a sk err` and `a * sk`. -/
theorem keyGenShare_sub_mul (a sk err : CiphertextRing n q) :
    keyGenShare a sk err - a * sk = err := by
  simp only [keyGenShare]
  ring

/-- Coefficient vector of `encodeBits m`. -/
@[simp] theorem coeffs_encodeBits (m : Fin n → Bool) :
    (encodeBits (q := q) m).coeffs = encodePolyMsg q m := rfl

/-- Masking component of `evalAdd`. -/
@[simp] theorem evalAdd_c1 (ct1 ct2 : Ciphertext n q) :
    (evalAdd ct1 ct2).c1 = ct1.c1 + ct2.c1 := rfl

/-- Body component of `evalAdd`. -/
@[simp] theorem evalAdd_c0 (ct1 ct2 : Ciphertext n q) :
    (evalAdd ct1 ct2).c0 = ct1.c0 + ct2.c0 := rfl

/-- Masking component of `evalSum`. -/
@[simp] theorem evalSum_c1 {ι : Type*} (s : Finset ι) (cts : ι → Ciphertext n q) :
    (evalSum s cts).c1 = ∑ i ∈ s, (cts i).c1 :=
  Ciphertext.sum_c1 s cts

/-- Body component of `evalSum`. -/
@[simp] theorem evalSum_c0 {ι : Type*} (s : Finset ι) (cts : ι → Ciphertext n q) :
    (evalSum s cts).c0 = ∑ i ∈ s, (cts i).c0 :=
  Ciphertext.sum_c0 s cts

/-- Masking component of `pubKeySwitchAgg`. -/
@[simp] theorem pubKeySwitchAgg_c1 {N : ℕ} (shares : Fin N → Ciphertext n q) :
    (pubKeySwitchAgg shares).c1 = ∑ i : Fin N, (shares i).c1 :=
  Ciphertext.sum_c1 Finset.univ shares

/-- Body component of `pubKeySwitchAgg`. -/
@[simp] theorem pubKeySwitchAgg_c0 {N : ℕ} (shares : Fin N → Ciphertext n q) :
    (pubKeySwitchAgg shares).c0 = ∑ i : Fin N, (shares i).c0 :=
  Ciphertext.sum_c0 Finset.univ shares

/-- Rewriting `aggDecPhase` once `pubKeySwitchAgg shares` is identified with `ct'`. -/
theorem aggDecPhase_of_agg_eq {N : ℕ} (tsk : CiphertextRing n q)
    {shares : Fin N → Ciphertext n q} {ct' : Ciphertext n q}
    (h : pubKeySwitchAgg shares = ct') :
    aggDecPhase tsk shares = decPhase tsk ct' := by
  rw [aggDecPhase, h]

/-- Exact bit decryption from a bounded centered-integer noise decomposition of `decPhase`. -/
theorem decryptBits_of_phase_coeffs_eq {B : ℕ} (hq : 4 * B + 2 < q)
    {sk : CiphertextRing n q} {ct : Ciphertext n q} {m : Fin n → Bool} {err : Fin n → ℤ}
    (h : (decPhase sk ct).coeffs = encodePolyMsg q m + fun i => (err i : ZMod q))
    (herr : ∀ i, |err i| ≤ B) :
    decryptBits sk ct = m := by
  rw [decryptBits, decodeBits, h]
  exact decodePolyMsg_encodePolyMsg_add_noise_of_abs_le hq m herr

/-- Exact coordinator bit decryption from a bounded noise decomposition of `aggDecPhase`. -/
theorem aggDecBits_of_phase_coeffs_eq {N B : ℕ} (hq : 4 * B + 2 < q)
    {tsk : CiphertextRing n q} {shares : Fin N → Ciphertext n q}
    {m : Fin n → Bool} {err : Fin n → ℤ}
    (h : (aggDecPhase tsk shares).coeffs = encodePolyMsg q m + fun i => (err i : ZMod q))
    (herr : ∀ i, |err i| ≤ B) :
    aggDecBits tsk shares = m := by
  rw [aggDecBits, decodeBits, h]
  exact decodePolyMsg_encodePolyMsg_add_noise_of_abs_le hq m herr

/-- Aggregating partial-decryption shares `reconstructShare ct (sks i) (eDec i)` yields
`ct.c1 * collectiveSecretKey sks + ∑ i, eDec i`. -/
theorem sum_reconstructShare {N : ℕ} (ct : Ciphertext n q)
    (sks eDec : Fin N → CiphertextRing n q) :
    ∑ i : Fin N, reconstructShare ct (sks i) (eDec i) =
      ct.c1 * collectiveSecretKey sks + ∑ i : Fin N, eDec i := by
  rcases ct with ⟨c1, c0⟩
  simp only [reconstructShare, collectiveSecretKey, Finset.sum_add_distrib, Finset.mul_sum]

/-- Computing `distributedDecPhase` from an explicit sum identity for the partial decryptions. -/
theorem distributedDecPhase_of_sum_eq {N : ℕ} (ct : Ciphertext n q)
    {pds : Fin N → CiphertextRing n q} {s : CiphertextRing n q}
    (h : ∑ i : Fin N, pds i = s) :
    distributedDecPhase ct pds = ct.c0 - s := by
  rcases ct with ⟨c1, c0⟩
  rw [distributedDecPhase, h]

end CoreOps

end Papers.arxiv_2405_03775
