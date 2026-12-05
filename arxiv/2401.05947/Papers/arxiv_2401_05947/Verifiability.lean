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

import Papers.arxiv_2401_05947.Protocol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Verifiability of Correct Decryption Under Malicious Clients (Lemma 6.4)

This module formalizes Section 6.2.1 ("Verifiability of Correct Decryption", `main.tex:380-393`)
of Li, Majumdar, and Pournaras (`arXiv:2401.05947`) over `Cslib.Crypto.PairingGroupFamily`.

When a potentially malicious client publishes arbitrary group elements `a ∈ G₁` and `b ∈ G₂`,
and an honest secret holder with key pair `(sk, pk = sk • g₁)` computes and submits `s = sk • a`,
any verifier can publicly check `e(a, g₂) = e(g₁, b)` and `e(s, g₂) = e(pk, b)` without knowing
`sk`. Either the client broadcast is well-formed (`a = r • g₁`, `b = r • g₂` for a common `r`),
in which case `e(s', g₂) = e(pk, b)` holds if and only if `s' = sk • a`, or the public test
`e(a, g₂) ≠ e(g₁, b)` identifies that the client is dishonest.

## Main definitions

- `Papers.arxiv_2401_05947.publicCheckClient`: computable boolean check of `e(a, g₂) = e(g₁, b)`
  on encoded group elements.
- `Papers.arxiv_2401_05947.publicCheckShare`: computable boolean check of `e(s, g₂) = e(pk, b)`
  on encoded group elements.

## Main results

- `Papers.arxiv_2401_05947.verifyClient_iff_exists_common_scalar`: `e(a, g₂) = e(g₁, b)` holds
  iff `a` and `b` share a common discrete logarithm `r`.
- `Papers.arxiv_2401_05947.verifyShare_iff_eq_holderShare_of_verifyClient`: for any consistent
  broadcast `(a, b)`, `e(s', g₂) = e(pk, b)` uniquely characterizes `s' = sk • a`.
- `Papers.arxiv_2401_05947.not_verifyShare_of_ne_scalars`: when `a = r • g₁`, `b = r' • g₂`
  with `r ≠ r'` and `sk ≠ 0`, both `e(pk, b) ≠ e(s, g₂)` and `e(a, g₂) ≠ e(g₁, b)` hold.
- `Papers.arxiv_2401_05947.lemma_6_4_verifiability_under_malicious_client`: formalization of the
  unlabelled Lemma in Section 6.2.1 (`main.tex:385-391`).
- `Papers.arxiv_2401_05947.computableInPolyTime_publicCheckClient` and
  `computableInPolyTime_publicCheckShare`: both public verification checks run in polynomial time.
-/

namespace Papers.arxiv_2401_05947

open Cslib.Crypto Turing.MultiTapeTM

section AlgebraicVerifiability

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- For `a = r • g₁` and `b = r' • g₂`, the client consistency check `e(a, g₂) = e(g₁, b)` holds
if and only if `r = r'` (`main.tex:390`). -/
theorem verifyClient_iff_scalars_eq (r r' : ZMod (P.G₀.order d)) :
    verifyClient P d (r • P.G₀.generator d) (r' • P.G₁.generator d) ↔ r = r' := by
  rw [verifyClient_iff]
  simp only [map_smul, LinearMap.smul_apply, P.pair_generator]
  exact (P.GT.toFamily.smul_generator_injective d).eq_iff

/-- The public pairing check `e(a, g₂) = e(g₁, b)` holds if and only if `(a, b) = (r • g₁, r • g₂)`
for some common scalar `r` (`main.tex:390`). -/
theorem verifyClient_iff_exists_common_scalar (a : P.G₀.Carrier d) (b : P.G₁.Carrier d) :
    verifyClient P d a b ↔
      ∃ r : ZMod (P.G₀.order d), a = r • P.G₀.generator d ∧ b = r • P.G₁.generator d := by
  obtain ⟨r, rfl⟩ := P.G₀.smul_generator_surjective d a
  obtain ⟨r', rfl⟩ := P.G₁.toFamily.smul_generator_surjective d b
  rw [verifyClient_iff_scalars_eq]
  constructor
  · rintro rfl
    exact ⟨r, rfl, rfl⟩
  · rintro ⟨s, hs₁, hs₂⟩
    have h₁ : r = s := P.G₀.smul_generator_injective d hs₁
    have h₂ : r' = s := P.G₁.toFamily.smul_generator_injective d hs₂
    exact h₁.trans h₂.symm

/-- Whenever a client broadcast `(a, b)` satisfies `verifyClient P d a b`, a submitted share `s'`
passes `verifyShare P d (publicKey P d sk) b s'` if and only if `s' = holderShare P d a sk`
(`main.tex:386, 390`). -/
theorem verifyShare_iff_eq_holderShare_of_verifyClient {a : P.G₀.Carrier d} {b : P.G₁.Carrier d}
    (hclient : verifyClient P d a b) (sk : ZMod (P.G₀.order d)) (s' : P.G₀.Carrier d) :
    verifyShare P d (publicKey P d sk) b s' ↔ s' = holderShare P d a sk := by
  obtain ⟨r, rfl, rfl⟩ := (verifyClient_iff_exists_common_scalar P d a b).mp hclient
  have hb : r • P.G₁.generator d = (clientBroadcast P d r).2 := rfl
  have ha : r • P.G₀.generator d = (clientBroadcast P d r).1 := rfl
  rw [hb, ha, verifyShare_iff_eq_clientShare, holderShare_eq_clientShare]

/-- Exact failure case of the proof of Lemma 6.4 (`main.tex:390`): if a malicious client publishes
`a = r • g₁` and `b = r' • g₂` with `r ≠ r'`, and the holder's secret key satisfies `sk ≠ 0`,
then the honest share `s = sk • a` fails `e(pk, b) = e(s, g₂)` and the public test
`e(a, g₂) ≠ e(g₁, b)` identifies the client as dishonest. -/
theorem not_verifyShare_of_ne_scalars {r r' sk : ZMod (P.G₀.order d)} (hrr' : r ≠ r')
    (hsk : sk ≠ 0) :
    ¬ verifyShare P d (publicKey P d sk) (r' • P.G₁.generator d)
        (holderShare P d (r • P.G₀.generator d) sk) ∧
      ¬ verifyClient P d (r • P.G₀.generator d) (r' • P.G₁.generator d) := by
  refine ⟨?_, fun hc ↦ hrr' ((verifyClient_iff_scalars_eq P d r r').mp hc)⟩
  intro hshare
  have hmul := (verifyShare_holderShare_smul_iff P d sk r r').mp hshare
  exact hrr' (mul_left_cancel₀ hsk hmul)

/-- **Lemma 6.4 (Verifiability of Correct Decryption Under Malicious Clients)**
(`main.tex:385-391`): for a malicious client publishing any `a ∈ G₁` and `b ∈ G₂`, and a secret
holder with key pair `(sk, pk = sk • g₁)` submitting `s = sk • a`, any party using only public
pairing checks (without knowing `sk`) either:
1. confirms the client broadcast is well-formed (`verifyClient P d a b`) and certifies
   `verifyShare P d pk b s`, which uniquely identifies `s = sk • a` among all candidates `s'`; or
2. identifies via `¬ verifyClient P d a b` that the client is dishonest (no common scalar `r`
   satisfies `a = r • g₁` and `b = r • g₂`). -/
theorem lemma_6_4_verifiability_under_malicious_client (a : P.G₀.Carrier d) (b : P.G₁.Carrier d)
    (sk : ZMod (P.G₀.order d)) :
    let pk := publicKey P d sk
    let s := holderShare P d a sk
    (verifyClient P d a b ∧ verifyShare P d pk b s ∧
        ∀ s' : P.G₀.Carrier d, verifyShare P d pk b s' ↔ s' = s) ∨
      (¬ verifyClient P d a b ∧
        ¬ ∃ r : ZMod (P.G₀.order d), a = r • P.G₀.generator d ∧ b = r • P.G₁.generator d) := by
  intro pk s
  by_cases hclient : verifyClient P d a b
  · left
    have hiff : ∀ s' : P.G₀.Carrier d, verifyShare P d pk b s' ↔ s' = s :=
      verifyShare_iff_eq_holderShare_of_verifyClient P d hclient sk
    exact ⟨hclient, (hiff s).mpr rfl, hiff⟩
  · right
    exact ⟨hclient, fun hex ↦ hclient ((verifyClient_iff_exists_common_scalar P d a b).mpr hex)⟩

end AlgebraicVerifiability

/-! ### Computable polynomial-time public verifiers on encoded group elements -/

section ComputableVerifiers

variable (P : PairingGroupFamily)

/-- Public boolean check of `e(a, g₂) = e(g₁, b)` on encoded group elements `(d, aEnc, bEnc)`,
requiring no secret key (`main.tex:386, 390`). -/
def publicCheckClient (input : P.G₀.Desc × List Bool × List Bool) : Bool :=
  decide (P.pairEncoded (input.1, input.2.1, P.G₁.encode input.1 (P.G₁.generator input.1)) =
    P.pairEncoded (input.1, P.G₀.encode input.1 (P.G₀.generator input.1), input.2.2))

/-- Public boolean check of `e(s, g₂) = e(pk, b)` on encoded group elements
`(d, pkEnc, bEnc, sEnc)`, requiring no secret key (`main.tex:291, 326, 383`). -/
def publicCheckShare (input : P.G₀.Desc × List Bool × List Bool × List Bool) : Bool :=
  decide (P.pairEncoded (input.1, input.2.2.2, P.G₁.encode input.1 (P.G₁.generator input.1)) =
    P.pairEncoded (input.1, input.2.1, input.2.2.1))

/-- `publicCheckClient` decides `verifyClient` on valid group encodings. -/
theorem publicCheckClient_encode_eq_true_iff (d : P.G₀.Desc) (a : P.G₀.Carrier d)
    (b : P.G₁.Carrier d) :
    publicCheckClient P (d, P.G₀.encode d a, P.G₁.encode d b) = true ↔ verifyClient P d a b := by
  rw [verifyClient_iff]
  simp only [publicCheckClient, P.pairEncoded_encode, decide_eq_true_eq]
  exact (P.GT.encode_injective d).eq_iff

/-- `publicCheckShare` decides `verifyShare` on valid group encodings. -/
theorem publicCheckShare_encode_eq_true_iff (d : P.G₀.Desc) (pk s : P.G₀.Carrier d)
    (b : P.G₁.Carrier d) :
    publicCheckShare P (d, P.G₀.encode d pk, P.G₁.encode d b, P.G₀.encode d s) = true ↔
      verifyShare P d pk b s := by
  rw [verifyShare_iff]
  simp only [publicCheckShare, P.pairEncoded_encode, decide_eq_true_eq]
  exact (P.GT.encode_injective d).eq_iff

/-- `publicCheckClient` is computable in uniform polynomial time. -/
theorem computableInPolyTime_publicCheckClient :
    ComputableInPolyTime (publicCheckClient P) (encDescBitsPair P.G₀.encDesc) encBool := by
  have hd : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool ↦ x.1)
      (encDescBitsPair P.G₀.encDesc) P.G₀.encDesc := by fun_prop
  have ha : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool ↦ x.2.1)
      (encDescBitsPair P.G₀.encDesc) encBits := by fun_prop
  have hb : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool ↦ x.2.2)
      (encDescBitsPair P.G₀.encDesc) encBits := by fun_prop
  have h1 := P.computableInPolyTime_pairEncoded.comp
    (hd.prod (ha.prod (P.G₁.computableInPolyTime_encode_generator hd)))
  have h2 := P.computableInPolyTime_pairEncoded.comp
    (hd.prod ((P.G₀.computableInPolyTime_encode_generator hd).prod hb))
  exact (h1.beq h2).of_enc_eq fun x ↦ by simp [publicCheckClient, beq_eq_decide]

/-- `publicCheckShare` is computable in uniform polynomial time. -/
theorem computableInPolyTime_publicCheckShare :
    ComputableInPolyTime (publicCheckShare P)
      (encPair P.G₀.encDesc (encPair encBits (encPair encBits encBits))) encBool := by
  have hd : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool × List Bool ↦ x.1)
      (encPair P.G₀.encDesc (encPair encBits (encPair encBits encBits))) P.G₀.encDesc := by
    fun_prop
  have hpk : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool × List Bool ↦ x.2.1)
      (encPair P.G₀.encDesc (encPair encBits (encPair encBits encBits))) encBits := by
    fun_prop
  have hb : ComputableInPolyTime
      (fun x : P.G₀.Desc × List Bool × List Bool × List Bool ↦ x.2.2.1)
      (encPair P.G₀.encDesc (encPair encBits (encPair encBits encBits))) encBits := by
    fun_prop
  have hs : ComputableInPolyTime
      (fun x : P.G₀.Desc × List Bool × List Bool × List Bool ↦ x.2.2.2)
      (encPair P.G₀.encDesc (encPair encBits (encPair encBits encBits))) encBits := by
    fun_prop
  have h1 := P.computableInPolyTime_pairEncoded.comp
    (hd.prod (hs.prod (P.G₁.computableInPolyTime_encode_generator hd)))
  have h2 := P.computableInPolyTime_pairEncoded.comp (hd.prod (hpk.prod hb))
  exact (h1.beq h2).of_enc_eq fun x ↦ by simp [publicCheckShare, beq_eq_decide]

end ComputableVerifiers

end Papers.arxiv_2401_05947
