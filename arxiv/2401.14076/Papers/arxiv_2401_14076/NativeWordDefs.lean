module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import Papers.arxiv_2401_14076.NativeInvPolyTime
public import Papers.arxiv_2401_14076.NativeTreePolyTime
public import Papers.arxiv_2401_14076.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Certified Turing-Machine Word Reductions for Theorem 5

Defines the word-level CP-ABE adaptive adversary interface `WordCPABEAdversary`, its uniform
strict oracle PPT predicate `WordCPABEAdversary.IsPPT`, the embedding
`WordCPABEAdversary.toAdaptiveAdversary` into `AdaptiveAdversary`, and both native word-level
Ring-LWE reductions `nativeKeyHopReduction` and `nativeCtHopReduction`, together with uniform
strict-PPT certificates `isPPT_nativeKeyHopReduction` and `isPPT_nativeCtHopReduction` derived
directly from the CP-ABE adversary's Turing machine.

## Main definitions

* `Papers.arxiv_2401_14076.WordCPABEAdversary`, `Papers.arxiv_2401_14076.WordCPABEAdversary.IsPPT`
* `Papers.arxiv_2401_14076.WordCPABEAdversary.toAdaptiveAdversary`
* `Papers.arxiv_2401_14076.nativeKeyHopReduction`,
  `Papers.arxiv_2401_14076.nativeCtHopReduction`

## Main results

* `Papers.arxiv_2401_14076.isPPT_nativeKeyHopReduction`,
  `Papers.arxiv_2401_14076.isPPT_nativeCtHopReduction`: strict PPT certificates for both
  Ring-LWE reductions derived from `WordCPABEAdversary.IsPPT` and `IsPPTOn` noise sampling.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

local instance instNeZeroParamsQ' (P : ℕ → CPABEParams) (κ : ℕ) : NeZero (P κ).q :=
  (P κ).neZero_q

/-! ### Word Encodings and Word-Level CP-ABE Adversary -/

/-- Challenge payload at word level: pre-order tree instructions and two message residue lists. -/
abbrev WordChallenge : Type := List TreeOp × List ℕ × List ℕ

/-- Public key payload at word level: `(a', pk0, pkAttr)` as polynomial residue lists. -/
abbrev WordPublicKey : Type := List ℕ × List ℕ × List (List ℕ)

/-- Ciphertext payload at word level: `(treeOps, cLeaf, cPrime, cMain)`. -/
abbrev WordCiphertext : Type := List TreeOp × List (List ℕ) × List ℕ × List ℕ

/-- Framing encoding for `WordChallenge`. -/
abbrev encWordChallenge : WordChallenge ↪ List Bool :=
  encPair (encList encTreeOp) (encPair (encList encNat) (encList encNat))

/-- Framing encoding for `WordPublicKey`. -/
abbrev encWordPublicKey : WordPublicKey ↪ List Bool :=
  encPair (encList encNat) (encPair (encList encNat) (encList (encList encNat)))

/-- Framing encoding for `WordCiphertext`. -/
abbrev encWordCiphertext : WordCiphertext ↪ List Bool :=
  encPair (encList encTreeOp)
    (encPair (encList (encList encNat)) (encPair (encList encNat) (encList encNat)))

/-- Equation lemma for `encWordChallenge`. -/
theorem encWordChallenge_eq (w : WordChallenge) :
    encWordChallenge w =
      encPair (encList encTreeOp) (encPair (encList encNat) (encList encNat)) w := by rfl

/-- Equation lemma for `encWordPublicKey`. -/
theorem encWordPublicKey_eq (w : WordPublicKey) :
    encWordPublicKey w =
      encPair (encList encNat) (encPair (encList encNat) (encList (encList encNat))) w := by rfl

/-- Equation lemma for `encWordCiphertext`. -/
theorem encWordCiphertext_eq (w : WordCiphertext) :
    encWordCiphertext w =
      encPair (encList encTreeOp)
        (encPair (encList (encList encNat)) (encPair (encList encNat) (encList encNat))) w := by
  rfl

/-- Decode a coefficient list (zero-padded or truncated to `n`) as a coefficient vector in
`Fin n → ZMod q`. -/
def coeffsVecOfList (n q : ℕ) (l : List ℕ) : Fin n → ZMod q :=
  fun i => ((l.getD i.val 0 : ℕ) : ZMod q)

/-- Equation lemma for `coeffsVecOfList`. -/
theorem coeffsVecOfList_eq (n q : ℕ) (l : List ℕ) :
    coeffsVecOfList n q l = fun i : Fin n => ((l.getD i.val 0 : ℕ) : ZMod q) := by rfl

/-- Decode a list of residues into `Rq n q`. -/
def coeffsOfResidues (n q : ℕ) (l : List ℕ) : Rq n q :=
  Negacyclic.ofCoeffs (coeffsVecOfList n q l)

/-- Equation lemma for `coeffsOfResidues`. -/
theorem coeffsOfResidues_eq (n q : ℕ) (l : List ℕ) :
    coeffsOfResidues n q l = Negacyclic.ofCoeffs (coeffsVecOfList n q l) := by rfl

/-- Serialize an `AccessTree (Fin U)` directly into its flat pre-order instruction list. -/
def preOrderOfFinTree {U : ℕ} : AccessTree (Fin U) → List TreeOp
  | .leaf a => [(false, a.val, 0)]
  | .node k cs => (true, k, cs.length) :: cs.flatMap preOrderOfFinTree

/-- Equation lemma for `preOrderOfFinTree` at a leaf. -/
theorem preOrderOfFinTree_leaf {U : ℕ} (a : Fin U) :
    preOrderOfFinTree (.leaf a) = [(false, a.val, 0)] := by
  rw [preOrderOfFinTree]

/-- Equation lemma for `preOrderOfFinTree` at a node. -/
theorem preOrderOfFinTree_node {U : ℕ} (k : ℕ) (cs : List (AccessTree (Fin U))) :
    preOrderOfFinTree (.node k cs) = (true, k, cs.length) :: cs.flatMap preOrderOfFinTree := by
  rw [preOrderOfFinTree]

/-- Encode `PublicKey params.n params.q params.numAttrs` into bits. -/
def encodePublicKey {n q U : ℕ} (pk : PublicKey n q U) : List Bool :=
  encWordPublicKey (polyResidues pk.a'.coeffs, polyResidues pk.pk0.coeffs,
    List.ofFn fun i => polyResidues (pk.pkAttr i).coeffs)

/-- Equation lemma for `encodePublicKey`. -/
theorem encodePublicKey_eq {n q U : ℕ} (pk : PublicKey n q U) :
    encodePublicKey pk = encWordPublicKey (polyResidues pk.a'.coeffs, polyResidues pk.pk0.coeffs,
      List.ofFn fun i => polyResidues (pk.pkAttr i).coeffs) := by rfl

/-- Encode `Ciphertext params.n params.q params.numAttrs` into bits. -/
def encodeCiphertext {n q U : ℕ} (ct : Ciphertext n q U) : List Bool :=
  encWordCiphertext (preOrderOfFinTree ct.tree,
    List.ofFn fun i => polyResidues (ct.cLeaf i).coeffs,
    polyResidues ct.cPrime.coeffs, polyResidues ct.cMain.coeffs)

/-- Equation lemma for `encodeCiphertext`. -/
theorem encodeCiphertext_eq {n q U : ℕ} (ct : Ciphertext n q U) :
    encodeCiphertext ct = encWordCiphertext (preOrderOfFinTree ct.tree,
      List.ofFn fun i => polyResidues (ct.cLeaf i).coeffs,
      polyResidues ct.cPrime.coeffs, polyResidues ct.cMain.coeffs) := by rfl

/-- Two-phase adaptive CP-ABE adversary operating directly on framed Turing-machine words with
`WordOracleComp Unit` access to `O_KeyGen`. -/
structure WordCPABEAdversary where
  /-- Phase 1: given security parameter `κ` and encoded public key `pkWords`, query `O_KeyGen`
  and output `(chWord, stateWord)`. -/
  phase1 : ℕ → List Bool → WordOracleComp Unit (WordChallenge × List Bool)
  /-- Phase 2: given `κ`, saved state `stateWord`, and encoded ciphertext `ctWords`, query
  `O_KeyGen` and output a guess bit. -/
  phase2 : ℕ → List Bool → List Bool → WordOracleComp Unit Bool

/-- Uniform strict oracle PPT admissibility of a `WordCPABEAdversary`. -/
structure WordCPABEAdversary.IsPPT (adv : WordCPABEAdversary) : Prop where
  /-- Phase 1 runs as a single uniform strict oracle PPT machine on `(κ, pkWords)`. -/
  phase1 : IsOraclePPT (Operation := Unit) (encPair encWordChallenge encBits) adv.phase1
  /-- Phase 2 runs as a single uniform strict oracle PPT machine on `(κ, stateWord, ctWords)`. -/
  phase2 : IsOraclePPTOn (Operation := Unit)
    (encPair encUnary (encPair encBits encBits)) encBool
    (fun x => adv.phase2 x.1 x.2.1 x.2.2)

/-- Decode a validated pre-order tree into `AccessTree (Fin U)`, returning an invalid tree
`.node 0 []` on malformed inputs. -/
noncomputable def decodeTreeFromPreOrder (q U : ℕ) (hU : 0 < U) (ops : List TreeOp) :
    AccessTree (Fin U) :=
  if h : isWellFormedPreOrder q U ops = true ∧ hasDistinctLeavesPreOrder ops = true then
    toFinTree U hU
      (Classical.choose ((isValidPreOrder_eq_true_iff ops).mp
        (isValidPreOrder_of_isWellFormedPreOrder h.1)))
  else
    .node 0 []

/-- Equation lemma for `decodeTreeFromPreOrder`. -/
theorem decodeTreeFromPreOrder_eq (q U : ℕ) (hU : 0 < U) (ops : List TreeOp) :
    decodeTreeFromPreOrder q U hU ops =
      if h : isWellFormedPreOrder q U ops = true ∧ hasDistinctLeavesPreOrder ops = true then
        toFinTree U hU
          (Classical.choose ((isValidPreOrder_eq_true_iff ops).mp
            (isValidPreOrder_of_isWellFormedPreOrder h.1)))
      else
        .node 0 [] := by rfl

/-- Embed a word-level `WordCPABEAdversary` into the ideal typed `AdaptiveAdversary` for
parameters `(params, Q, κ)` by simulating `O_KeyGen` word queries against `KeyGenSpec`. -/
noncomputable def WordCPABEAdversary.toAdaptiveAdversary (adv : WordCPABEAdversary)
    (params : CPABEParams) (Q κ : ℕ) : AdaptiveAdversary params Q (List Bool) where
  phase1 pk := do
    let simHandler : Unit × List Bool →
        ProbOracleComp (KeyGenSpec Q params.numAttrs params.n params.q) (List Bool) :=
      fun req =>
        let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode req.2
        if h : decoded.1 < Q ∧ decoded.2 < params.numAttrs then do
          let reply ← ProbOracleComp.query (⟨decoded.1, h.1⟩, ⟨decoded.2, h.2⟩)
          return encPair (encList encNat) (encList encNat)
            (polyResidues reply.1.coeffs, polyResidues reply.2.coeffs)
        else
          return []
    let (chWord, st) ← ProbOracleComp.simulate simHandler (adv.phase1 κ (encodePublicKey pk))
    let ch : Challenge params.n params.q params.numAttrs :=
      { tree := decodeTreeFromPreOrder params.q params.numAttrs params.hU chWord.1
        msg₀ := coeffsOfResidues params.n params.q chWord.2.1
        msg₁ := coeffsOfResidues params.n params.q chWord.2.2 }
    return (ch, st)
  phase2 st ct := do
    let simHandler : Unit × List Bool →
        ProbOracleComp (KeyGenSpec Q params.numAttrs params.n params.q) (List Bool) :=
      fun req =>
        let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode req.2
        if h : decoded.1 < Q ∧ decoded.2 < params.numAttrs then do
          let reply ← ProbOracleComp.query (⟨decoded.1, h.1⟩, ⟨decoded.2, h.2⟩)
          return encPair (encList encNat) (encList encNat)
            (polyResidues reply.1.coeffs, polyResidues reply.2.coeffs)
        else
          return []
    ProbOracleComp.simulate simHandler (adv.phase2 κ st (encodeCiphertext ct))

/-- Equation lemma for `WordCPABEAdversary.toAdaptiveAdversary` Phase 1. -/
theorem toAdaptiveAdversary_phase1 (adv : WordCPABEAdversary)
    (params : CPABEParams) (Q κ : ℕ) (pk : PublicKey params.n params.q params.numAttrs) :
    (adv.toAdaptiveAdversary params Q κ).phase1 pk = (do
      let simHandler : Unit × List Bool →
          ProbOracleComp (KeyGenSpec Q params.numAttrs params.n params.q) (List Bool) :=
        fun req =>
          let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode req.2
          if h : decoded.1 < Q ∧ decoded.2 < params.numAttrs then do
            let reply ← ProbOracleComp.query (⟨decoded.1, h.1⟩, ⟨decoded.2, h.2⟩)
            return encPair (encList encNat) (encList encNat)
              (polyResidues reply.1.coeffs, polyResidues reply.2.coeffs)
          else
            return []
      let (chWord, st) ← ProbOracleComp.simulate simHandler (adv.phase1 κ (encodePublicKey pk))
      let ch : Challenge params.n params.q params.numAttrs :=
        { tree := decodeTreeFromPreOrder params.q params.numAttrs params.hU chWord.1
          msg₀ := coeffsOfResidues params.n params.q chWord.2.1
          msg₁ := coeffsOfResidues params.n params.q chWord.2.2 }
      return (ch, st)) := by rfl

/-- Equation lemma for `WordCPABEAdversary.toAdaptiveAdversary` Phase 2. -/
theorem toAdaptiveAdversary_phase2 (adv : WordCPABEAdversary)
    (params : CPABEParams) (Q κ : ℕ) (st : List Bool)
    (ct : Ciphertext params.n params.q params.numAttrs) :
    (adv.toAdaptiveAdversary params Q κ).phase2 st ct = (do
      let simHandler : Unit × List Bool →
          ProbOracleComp (KeyGenSpec Q params.numAttrs params.n params.q) (List Bool) :=
        fun req =>
          let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode req.2
          if h : decoded.1 < Q ∧ decoded.2 < params.numAttrs then do
            let reply ← ProbOracleComp.query (⟨decoded.1, h.1⟩, ⟨decoded.2, h.2⟩)
            return encPair (encList encNat) (encList encNat)
              (polyResidues reply.1.coeffs, polyResidues reply.2.coeffs)
          else
            return []
      ProbOracleComp.simulate simHandler (adv.phase2 κ st (encodeCiphertext ct))) := by rfl

private theorem length_encList_nat_lt_bound (l : List ℕ) (n q : ℕ)
    (hlen : l.length ≤ n) (hlt : ∀ z ∈ l, z < q) :
    (encList encNat l).length ≤ n * (2 * (encNat q).length + 1) := by
  have h1 : ∀ a ∈ l, (encNat a).length ≤ (encNat q).length := by
    intro a ha
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_size (hlt a ha).le
  exact (length_encList_le encNat l h1).trans (Nat.mul_le_mul_right _ hlen)

/-! ### Native Word-Level Deterministic Building Blocks & Polytime Certificates -/

/-- Approximate uniform bit width `(encNat q).length + κ` for `sampleModNat`, yielding error
`≤ q / 2^((encNat q).length + κ) ≤ 1 / 2^κ`. -/
def sampleBitWidth (q κ : ℕ) : ℕ :=
  (encNat q).length + κ

/-- Equation lemma for `sampleBitWidth`. -/
theorem sampleBitWidth_eq (q κ : ℕ) : sampleBitWidth q κ = (encNat q).length + κ := by rfl

/-- Decode column-0 residue lists of an `m × 1` expanded Module-LWE matrix `rowsBits`. -/
def decodeMatrixCol (m n : ℕ) (rowsBits : List Bool) : List (List ℕ) :=
  (ModuleLWE.entryResidues m 1 n ((Decoder.list (Decoder.list Decoder.nat)).decode rowsBits)).map
    fun row => row.headD []

/-- Equation lemma for `decodeMatrixCol`. -/
theorem decodeMatrixCol_eq (m n : ℕ) (rowsBits : List Bool) :
    decodeMatrixCol m n rowsBits =
      (ModuleLWE.entryResidues m 1 n
        ((Decoder.list (Decoder.list Decoder.nat)).decode rowsBits)).map
        fun row => row.headD [] := by rfl

/-- Decode flattened target vector residue lists of an `m`-vector `flat`. -/
def decodeVecChunk (m n : ℕ) (flat : List ℕ) : List (List ℕ) :=
  ModuleLWE.chunkResidues m n flat

/-- Equation lemma for `decodeVecChunk`. -/
theorem decodeVecChunk_eq (m n : ℕ) (flat : List ℕ) :
    decodeVecChunk m n flat = ModuleLWE.chunkResidues m n flat := by rfl

/-- Precompute `[a_i]_p⁻¹` for `i ∈ {0, ..., U - 1}` in residue-list form. -/
def computeInvAttrVec (p n U : ℕ) (aAttr : List (List ℕ)) : List (List ℕ) :=
  (List.range U).map fun i => invModPList p n (aAttr.getD i [])

/-- Equation lemma for `computeInvAttrVec`. -/
theorem computeInvAttrVec_eq (p n U : ℕ) (aAttr : List (List ℕ)) :
    computeInvAttrVec p n U aAttr =
      (List.range U).map fun i => invModPList p n (aAttr.getD i []) := by rfl

/-- Compute ciphertext leaf components `(C_0, ..., C_{U-1})` natively on residue lists. -/
def computeLeafCiphertexts (n q U : ℕ) (pkAttr : List (List ℕ)) (ops : List TreeOp)
    (r : List ℕ) (tailTape addTerms : List (List ℕ)) : List (List ℕ) :=
  let shares := sharePreOrderDet n q r ops tailTape
  let leaves := preOrderLeaves ops
  (List.range U).map fun i =>
    if i ∈ leaves then
      let delta := lookupLeafShare n shares i
      let prod := Cslib.negacyclicMulResidues n q (pkAttr.getD i []) delta
      addResiduesPad n q prod (addTerms.getD i [])
    else
      zerosList n

/-- Equation lemma for `computeLeafCiphertexts`. -/
theorem computeLeafCiphertexts_eq (n q U : ℕ) (pkAttr : List (List ℕ)) (ops : List TreeOp)
    (r : List ℕ) (tailTape addTerms : List (List ℕ)) :
    computeLeafCiphertexts n q U pkAttr ops r tailTape addTerms =
      let shares := sharePreOrderDet n q r ops tailTape
      let leaves := preOrderLeaves ops
      (List.range U).map fun i =>
        if i ∈ leaves then
          let delta := lookupLeafShare n shares i
          let prod := Cslib.negacyclicMulResidues n q (pkAttr.getD i []) delta
          addResiduesPad n q prod (addTerms.getD i [])
        else
          zerosList n := by rfl

/-- Admissibility check on the word-level `(id_u, attr)` query log `log : List (ℕ × ℕ)`. -/
def isLogAdmissibleWords (Q : ℕ) (ops : List TreeOp) (log : List (ℕ × ℕ)) : Bool :=
  (List.range Q).all fun id =>
    !evalSatPreOrder ops ((log.filter fun p => p.1 == id).map Prod.snd)

/-- Equation lemma for `isLogAdmissibleWords`. -/
theorem isLogAdmissibleWords_eq (Q : ℕ) (ops : List TreeOp) (log : List (ℕ × ℕ)) :
    isLogAdmissibleWords Q ops log =
      (List.range Q).all fun id =>
        !evalSatPreOrder ops ((log.filter fun p => p.1 == id).map Prod.snd) := by rfl

/-- Word-level `O_KeyGen` reply given `req : List Bool` and external noise draw `e : List ℕ`. -/
def keyGenWordReply (n q p U Q : ℕ) (invAttrVec uVec skUVec : List (List ℕ))
    (req : List Bool) (e : List ℕ) : List Bool :=
  let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode req
  if decoded.1 < Q ∧ decoded.2 < U then
    let skU := skUVec.getD decoded.1 (zerosList n)
    let invA := invAttrVec.getD decoded.2 (zerosList n)
    let u := uVec.getD decoded.1 (zerosList n)
    let prod := Cslib.negacyclicMulResidues n q invA u
    let skAttr := addResiduesPad n q prod (smulResidues n q p e)
    encPair (encList encNat) (encList encNat) (skU, skAttr)
  else
    []

/-- Equation lemma for `keyGenWordReply`. -/
theorem keyGenWordReply_eq (n q p U Q : ℕ) (invAttrVec uVec skUVec : List (List ℕ))
    (req : List Bool) (e : List ℕ) :
    keyGenWordReply n q p U Q invAttrVec uVec skUVec req e =
      let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode req
      if decoded.1 < Q ∧ decoded.2 < U then
        let skU := skUVec.getD decoded.1 (zerosList n)
        let invA := invAttrVec.getD decoded.2 (zerosList n)
        let u := uVec.getD decoded.1 (zerosList n)
        let prod := Cslib.negacyclicMulResidues n q invA u
        let skAttr := addResiduesPad n q prod (smulResidues n q p e)
        encPair (encList encNat) (encList encNat) (skU, skAttr)
      else
        [] := by rfl

/-- Word-level stateful `O_KeyGen` oracle handler backed by a closed polynomial-time noise
sampler `noiseWordSampler`. -/
noncomputable def keyGenWordOracle (n q p U Q κ : ℕ) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (invAttrVec uVec skUVec : List (List ℕ)) (request : Unit × List Bool) :
    StateT (List (ℕ × ℕ)) ProbComp (List Bool) := fun log => do
  let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode request.2
  if decoded.1 < Q ∧ decoded.2 < U then
    let e ← noiseWordSampler κ
    let r := keyGenWordReply n q p U Q invAttrVec uVec skUVec request.2 e
    return (r, decoded :: log)
  else
    return ([], log)

/-- Equation lemma for `keyGenWordOracle`. -/
theorem keyGenWordOracle_eq (n q p U Q κ : ℕ) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (invAttrVec uVec skUVec : List (List ℕ)) (request : Unit × List Bool) (log : List (ℕ × ℕ)) :
    keyGenWordOracle n q p U Q κ noiseWordSampler invAttrVec uVec skUVec request log = do
      let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode request.2
      if decoded.1 < Q ∧ decoded.2 < U then
        let e ← noiseWordSampler κ
        let r := keyGenWordReply n q p U Q invAttrVec uVec skUVec request.2 e
        return (r, decoded :: log)
      else
        return ([], log) := by rfl

/-- Sample a single `n`-coefficient residue list modulo `q` at bit width `width`. -/
noncomputable def samplePolyMod (width n q : ℕ) : ProbComp (List ℕ) :=
  (List.replicate n ()).mapM fun _ => ProbComp.sampleModNat width q

/-- Equation lemma for `samplePolyMod`. -/
theorem samplePolyMod_eq (width n q : ℕ) :
    samplePolyMod width n q =
      (List.replicate n ()).mapM fun _ => ProbComp.sampleModNat width q := by
  rfl

/-- Sample `k` independent `n`-coefficient residue lists modulo `q` at bit width `width`. -/
noncomputable def samplePolyListMod (width n q k : ℕ) : ProbComp (List (List ℕ)) :=
  (List.replicate k ()).mapM fun _ => samplePolyMod width n q

/-- Equation lemma for `samplePolyListMod`. -/
theorem samplePolyListMod_eq (width n q k : ℕ) :
    samplePolyListMod width n q k =
      (List.replicate k ()).mapM fun _ => samplePolyMod width n q := by rfl

/-- Sample `k` independent noise vectors from `noiseWordSampler κ`. -/
noncomputable def sampleNoiseList (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (κ k : ℕ) : ProbComp (List (List ℕ)) :=
  (List.replicate k ()).mapM fun _ => noiseWordSampler κ

/-- Equation lemma for `sampleNoiseList`. -/
theorem sampleNoiseList_eq (noiseWordSampler : ℕ → ProbComp (List ℕ)) (κ k : ℕ) :
    sampleNoiseList noiseWordSampler κ k =
      (List.replicate k ()).mapM fun _ => noiseWordSampler κ := by rfl

theorem computableInPolyTime_sampleBitWidth {γ : Type} {encIn : γ ↪ List Bool}
    {q κ : γ → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hκ : ComputableInPolyTime κ encIn encUnary) :
    ComputableInPolyTime (fun x => sampleBitWidth (q x) (κ x)) encIn encUnary := by
  have heq : (fun x => sampleBitWidth (q x) (κ x)) =
      fun x => (encNat (q x)).length + κ x := rfl
  rw [heq]
  have hlen : ComputableInPolyTime (fun x => (encNat (q x)).length) encIn encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp hq
  exact hlen.unary_add' hκ

theorem computableInPolyTime_decodeMatrixCol {γ : Type} {encIn : γ ↪ List Bool}
    {m n : γ → ℕ} {rowsBits : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hrows : ComputableInPolyTime rowsBits encIn encBits) :
    ComputableInPolyTime (fun x => decodeMatrixCol (m x) (n x) (rowsBits x))
      encIn (encList (encList encNat)) := by
  have heq : (fun x => decodeMatrixCol (m x) (n x) (rowsBits x)) =
      fun x =>
        (ModuleLWE.entryResidues (m x) 1 (n x)
          ((Decoder.list (Decoder.list Decoder.nat)).decode (rowsBits x))).map
          fun row => row.headD [] := rfl
  rw [heq]
  have hdec : ComputableInPolyTime
      (fun x => (Decoder.list (Decoder.list Decoder.nat)).decode (rowsBits x))
      encIn (encList (encList encNat)) :=
    (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hrows
  have hent := ComputableInPolyTime.entryResidues hm (ComputableInPolyTime.const 1) hn hdec
  exact ComputableInPolyTime.mapWithInput (encB := encList encNat) hent
    (ComputableInPolyTime.listHeadDWithInput
      (ComputableInPolyTime.snd encIn (encList (encList encNat)))
      (ComputableInPolyTime.const []))

theorem computableInPolyTime_decodeVecChunk {γ : Type} {encIn : γ ↪ List Bool}
    {m n : γ → ℕ} {flat : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hflat : ComputableInPolyTime flat encIn (encList encNat)) :
    ComputableInPolyTime (fun x => decodeVecChunk (m x) (n x) (flat x))
      encIn (encList (encList encNat)) :=
  ComputableInPolyTime.chunkResidues hm hn hflat

theorem computableInPolyTime_scalePolyVecResidues {γ : Type} {encIn : γ ↪ List Bool}
    {n q p : γ → ℕ} {l : γ → List (List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hp : ComputableInPolyTime p encIn encNat)
    (hl : ComputableInPolyTime l encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => (l x).map (smulResidues (n x) (q x) (p x)))
      encIn (encList (encList encNat)) := by
  let encP := encPair encUnary (encPair encNat encNat)
  have hy1 := ComputableInPolyTime.fst encP (encList encNat)
  have hy2 := ComputableInPolyTime.snd encP (encList encNat)
  have harg := (hy1.fst'.prod hy1.snd'.fst').prod (hy1.snd'.snd'.prod hy2)
  have hf := computableInPolyTime_smulResidues.comp harg
  exact ComputableInPolyTime.mapWith hf (hn.prod (hq.prod hp)) hl

theorem computableInPolyTime_computeInvAttrVec {γ : Type} {encIn : γ ↪ List Bool}
    {p n U : γ → ℕ} {aAttr : γ → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encNat)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hU : ComputableInPolyTime U encIn encUnary)
    (ha : ComputableInPolyTime aAttr encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => computeInvAttrVec (p x) (n x) (U x) (aAttr x))
      encIn (encList (encList encNat)) := by
  have heq : (fun x => computeInvAttrVec (p x) (n x) (U x) (aAttr x)) =
      fun x => (List.range (U x)).map fun i => invModPList (p x) (n x) ((aAttr x).getD i []) :=
    rfl
  rw [heq]
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hU) ?_
  have hget : ComputableInPolyTime (fun p : γ × ℕ => (aAttr p.1).getD p.2 [])
      (encPair encIn encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput
      (ha.comp (ComputableInPolyTime.fst encIn encUnary))
      (ComputableInPolyTime.snd encIn encUnary) []
  exact computableInPolyTime_invModPList'
    (hp.comp (ComputableInPolyTime.fst encIn encUnary))
    (hn.comp (ComputableInPolyTime.fst encIn encUnary)) hget

theorem computableInPolyTime_computeLeafCiphertexts {γ : Type} {encIn : γ ↪ List Bool}
    {n q U : γ → ℕ} {pkAttr : γ → List (List ℕ)} {ops : γ → List TreeOp}
    {r : γ → List ℕ} {tailTape addTerms : γ → List (List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hU : ComputableInPolyTime U encIn encUnary)
    (hpk : ComputableInPolyTime pkAttr encIn (encList (encList encNat)))
    (hops : ComputableInPolyTime ops encIn (encList encTreeOp))
    (hr : ComputableInPolyTime r encIn (encList encNat))
    (htail : ComputableInPolyTime tailTape encIn (encList (encList encNat)))
    (hadd : ComputableInPolyTime addTerms encIn (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => computeLeafCiphertexts (n x) (q x) (U x) (pkAttr x) (ops x)
        (r x) (tailTape x) (addTerms x))
      encIn (encList (encList encNat)) := by
  have hfst := ComputableInPolyTime.fst encIn encUnary
  have hsnd := ComputableInPolyTime.snd encIn encUnary
  have hn1 := hn.comp hfst
  have hq1 := hq.comp hfst
  have hpk1 := hpk.comp hfst
  have hops1 := hops.comp hfst
  have hr1 := hr.comp hfst
  have htail1 := htail.comp hfst
  have hadd1 := hadd.comp hfst
  have hleaves := computableInPolyTime_preOrderLeaves.comp hops1
  have hshares := computableInPolyTime_sharePreOrderDet.comp
    ((hn1.prod hq1).prod (hr1.prod (hops1.prod htail1)))
  have hcond := ComputableInPolyTime.decide_mem hleaves hsnd
  have hdelta := computableInPolyTime_lookupLeafShare.comp ((hn1.prod hshares).prod hsnd)
  have hpkGet := ComputableInPolyTime.listGetDWithInput hpk1 hsnd ([] : List ℕ)
  have haddGet := ComputableInPolyTime.listGetDWithInput hadd1 hsnd ([] : List ℕ)
  have hprod := Cslib.computableInPolyTime_negacyclicMulResidues.comp
    ((hn1.prod hq1).prod (hpkGet.prod hdelta))
  have hthen := computableInPolyTime_addResiduesPad.comp ((hn1.prod hq1).prod (hprod.prod haddGet))
  have helse := computableInPolyTime_zerosList.comp hn1
  have hbody := ComputableInPolyTime.ite hcond hthen helse
  dsimp only [Function.comp_def] at hbody
  have hmap := ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encNat)
    (f := fun x i =>
      if decide (i ∈ preOrderLeaves (ops x)) = true then
        addResiduesPad (n x) (q x)
          (Cslib.negacyclicMulResidues (n x) (q x) ((pkAttr x).getD i [])
            (lookupLeafShare (n x)
              (sharePreOrderDet (n x) (q x) (r x) (ops x) (tailTape x)) i))
          ((addTerms x).getD i [])
      else zerosList (n x))
    (ComputableInPolyTime.range.comp hU) hbody
  have hrew :
      (fun x => computeLeafCiphertexts (n x) (q x) (U x) (pkAttr x) (ops x)
        (r x) (tailTape x) (addTerms x)) =
      fun x => (List.range (U x)).map fun i =>
        if decide (i ∈ preOrderLeaves (ops x)) = true then
          addResiduesPad (n x) (q x)
            (Cslib.negacyclicMulResidues (n x) (q x) ((pkAttr x).getD i [])
              (lookupLeafShare (n x)
                (sharePreOrderDet (n x) (q x) (r x) (ops x) (tailTape x)) i))
            ((addTerms x).getD i [])
        else zerosList (n x) := by
    funext x
    simp only [computeLeafCiphertexts, decide_eq_true_eq]
  rw [hrew]
  exact hmap

theorem computableInPolyTime_isLogAdmissibleWords {γ : Type} {encIn : γ ↪ List Bool}
    {Q : γ → ℕ} {ops : γ → List TreeOp} {log : γ → List (ℕ × ℕ)}
    (hQ : ComputableInPolyTime Q encIn encUnary)
    (hops : ComputableInPolyTime ops encIn (encList encTreeOp))
    (hlog : ComputableInPolyTime log encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => isLogAdmissibleWords (Q x) (ops x) (log x)) encIn encBool := by
  unfold isLogAdmissibleWords
  refine ComputableInPolyTime.allWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp hQ) ?_
  refine ComputableInPolyTime.bool_not.comp ?_
  have hfst := ComputableInPolyTime.fst encIn encUnary
  have hsnd := ComputableInPolyTime.snd encIn encUnary
  have hfilt : ComputableInPolyTime
      (fun y : γ × ℕ => (log y.1).filter fun p => p.1 == y.2)
      (encPair encIn encUnary) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput (hlog.comp hfst) ?_
    have hq1 : ComputableInPolyTime (fun p : (γ × ℕ) × (ℕ × ℕ) => p.2.1)
        (encPair (encPair encIn encUnary) (encPair encNat encNat)) encNat :=
      (ComputableInPolyTime.snd (encPair encIn encUnary) (encPair encNat encNat)).fst'
    have hq2 : ComputableInPolyTime (fun p : (γ × ℕ) × (ℕ × ℕ) => p.1.2)
        (encPair (encPair encIn encUnary) (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (hsnd.comp (ComputableInPolyTime.fst _ (encPair encNat encNat)))
    exact ComputableInPolyTime.beq hq1 hq2
  have hsndList : ComputableInPolyTime
      (fun y : γ × ℕ => ((log y.1).filter fun p => p.1 == y.2).map Prod.snd)
      (encPair encIn encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput hfilt
      (ComputableInPolyTime.snd (encPair encIn encUnary) (encPair encNat encNat)).snd'
  exact computableInPolyTime_evalSatPreOrder.comp ((hops.comp hfst).prod hsndList)

theorem isPPTOn_samplePolyMod {γ : Type} {encIn : γ ↪ List Bool}
    {width n q : γ → ℕ}
    (hw : ComputableInPolyTime width encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat) :
    IsPPTOn encIn (encList encNat) (fun x => samplePolyMod (width x) (n x) (q x)) := by
  unfold samplePolyMod
  refine IsPPTOn.mapMWith (element := encUnit) ?_ ?_
  · exact isPPTOn_sampleModNat
      (hw.comp (ComputableInPolyTime.fst encIn encUnit))
      (hq.comp (ComputableInPolyTime.fst encIn encUnit))
  · exact ComputableInPolyTime.replicate hn (ComputableInPolyTime.const ())

theorem isPPTOn_samplePolyListMod {γ : Type} {encIn : γ ↪ List Bool}
    {width n q k : γ → ℕ}
    (hw : ComputableInPolyTime width encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary) :
    IsPPTOn encIn (encList (encList encNat))
      (fun x => samplePolyListMod (width x) (n x) (q x) (k x)) := by
  unfold samplePolyListMod
  refine IsPPTOn.mapMWith (element := encUnit) ?_ ?_
  · exact isPPTOn_samplePolyMod
      (hw.comp (ComputableInPolyTime.fst encIn encUnit))
      (hn.comp (ComputableInPolyTime.fst encIn encUnit))
      (hq.comp (ComputableInPolyTime.fst encIn encUnit))
  · exact ComputableInPolyTime.replicate hk (ComputableInPolyTime.const ())

theorem isPPTOn_sampleNoiseList {γ : Type} {encIn : γ ↪ List Bool}
    {noiseWordSampler : ℕ → ProbComp (List ℕ)}
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    {κ k : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    IsPPTOn encIn (encList (encList encNat))
      (fun x => sampleNoiseList noiseWordSampler (κ x) (k x)) := by
  unfold sampleNoiseList
  refine IsPPTOn.mapMWith (element := encUnit) ?_ ?_
  · exact hnoise.preprocess (hκ.comp (ComputableInPolyTime.fst encIn encUnit))
  · exact ComputableInPolyTime.replicate hk (ComputableInPolyTime.const ())

/-! ### Native Word-Level Reductions -/

/-- Native word-level Hybrid 0 → Hybrid 1 Ring-LWE distinguisher constructed from
`WordCPABEAdversary` and noise sampler `noiseWordSampler`. -/
noncomputable def nativeKeyHopWordReduction
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) : Crypto.Distinguisher := fun κ sampleWord => do
  let n := (P κ).n
  let q := (P κ).q
  let p := (P κ).p
  let U := (P κ).numAttrs
  let qCnt := Q κ
  let width := sampleBitWidth q κ
  let pair := ModuleLWE.sampleDecoder.decode sampleWord
  let aUnpack := decodeMatrixCol (1 + U + qCnt) n pair.1
  let bRaw := decodeVecChunk (1 + U + qCnt) n pair.2
  let bScaled := bRaw.map (smulResidues n q p)
  let aAttr := (aUnpack.drop 1).take U
  let uVec := aUnpack.drop (1 + U)
  let pk0 := bScaled.getD 0 (zerosList n)
  let pkAttr := (bScaled.drop 1).take U
  let skUVec := bScaled.drop (1 + U)
  let invAttrVec := computeInvAttrVec p n U aAttr
  let a' ← samplePolyMod width n q
  let pkWords := encWordPublicKey (a', pk0, pkAttr)
  let p1Out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
    (adv.phase1 κ pkWords)).run []
  let chWord := p1Out.1.1
  let st := p1Out.1.2
  let log₁ := p1Out.2
  if isWellFormedPreOrder q U chWord.1 && hasDistinctLeavesPreOrder chWord.1 &&
      isLogAdmissibleWords qCnt chWord.1 log₁ then
    let bit ← ProbComp.uniform Bool
    let r ← samplePolyMod width n q
    let tailTape ← samplePolyListMod width n q (tailCountPreOrder chWord.1)
    let e'' ← noiseWordSampler κ
    let e''' ← noiseWordSampler κ
    let eLeaf ← sampleNoiseList noiseWordSampler κ U
    let msg := if bit then chWord.2.2 else chWord.2.1
    let cLeaf := computeLeafCiphertexts n q U pkAttr chWord.1 r tailTape
      (eLeaf.map (smulResidues n q p))
    let cPrime := addResiduesPad n q (Cslib.negacyclicMulResidues n q a' r)
      (smulResidues n q p e'')
    let cMain := addResiduesPad n q
      (addResiduesPad n q (Cslib.negacyclicMulResidues n q pk0 r) (smulResidues n q p e''')) msg
    let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
    let p2Out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
      (adv.phase2 κ st ctWords)).run log₁
    if isLogAdmissibleWords qCnt chWord.1 p2Out.2 then
      return p2Out.1 == bit
    else
      return false
  else
    return false

/-- Equation lemma for `nativeKeyHopWordReduction`. -/
theorem nativeKeyHopWordReduction_eq
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (κ : ℕ) (sampleWord : List Bool) :
    nativeKeyHopWordReduction P noiseWordSampler Q adv κ sampleWord = do
      let n := (P κ).n
      let q := (P κ).q
      let p := (P κ).p
      let U := (P κ).numAttrs
      let qCnt := Q κ
      let width := sampleBitWidth q κ
      let pair := ModuleLWE.sampleDecoder.decode sampleWord
      let aUnpack := decodeMatrixCol (1 + U + qCnt) n pair.1
      let bRaw := decodeVecChunk (1 + U + qCnt) n pair.2
      let bScaled := bRaw.map (smulResidues n q p)
      let aAttr := (aUnpack.drop 1).take U
      let uVec := aUnpack.drop (1 + U)
      let pk0 := bScaled.getD 0 (zerosList n)
      let pkAttr := (bScaled.drop 1).take U
      let skUVec := bScaled.drop (1 + U)
      let invAttrVec := computeInvAttrVec p n U aAttr
      let a' ← samplePolyMod width n q
      let pkWords := encWordPublicKey (a', pk0, pkAttr)
      let p1Out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
        (adv.phase1 κ pkWords)).run []
      let chWord := p1Out.1.1
      let st := p1Out.1.2
      let log₁ := p1Out.2
      if isWellFormedPreOrder q U chWord.1 && hasDistinctLeavesPreOrder chWord.1 &&
          isLogAdmissibleWords qCnt chWord.1 log₁ then
        let bit ← ProbComp.uniform Bool
        let r ← samplePolyMod width n q
        let tailTape ← samplePolyListMod width n q (tailCountPreOrder chWord.1)
        let e'' ← noiseWordSampler κ
        let e''' ← noiseWordSampler κ
        let eLeaf ← sampleNoiseList noiseWordSampler κ U
        let msg := if bit then chWord.2.2 else chWord.2.1
        let cLeaf := computeLeafCiphertexts n q U pkAttr chWord.1 r tailTape
          (eLeaf.map (smulResidues n q p))
        let cPrime := addResiduesPad n q (Cslib.negacyclicMulResidues n q a' r)
          (smulResidues n q p e'')
        let cMain := addResiduesPad n q
          (addResiduesPad n q (Cslib.negacyclicMulResidues n q pk0 r) (smulResidues n q p e'''))
          msg
        let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
        let p2Out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
          (adv.phase2 κ st ctWords)).run log₁
        if isLogAdmissibleWords qCnt chWord.1 p2Out.2 then
          return p2Out.1 == bit
        else
          return false
      else
        return false := by rfl

/-- Native typed Hybrid 0 → Hybrid 1 Module-LWE distinguisher wrapped via
`Distinguisher.ofWords`. -/
noncomputable def nativeKeyHopReduction
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) :
    ModuleLWE.Distinguisher (fun κ => 1 + (P κ).numAttrs + Q κ) (fun _ => 1)
      (fun κ => (P κ).n) (fun κ => (P κ).q) :=
  ModuleLWE.Distinguisher.ofWords (nativeKeyHopWordReduction P noiseWordSampler Q adv)

/-- Equation lemma for `nativeKeyHopReduction`. -/
theorem nativeKeyHopReduction_eq
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (κ : ℕ)
    (A : Matrix (Fin (1 + (P κ).numAttrs + Q κ)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q))
    (b : Fin (1 + (P κ).numAttrs + Q κ) → Fin (P κ).n → ZMod (P κ).q) :
    nativeKeyHopReduction P noiseWordSampler Q adv κ A b =
      nativeKeyHopWordReduction P noiseWordSampler Q adv κ (ModuleLWE.encodeSample (A, b)) := by rfl

/-- Native word-level Hybrid 1 → Hybrid 2 Ring-LWE distinguisher constructed from
`WordCPABEAdversary` and noise sampler `noiseWordSampler`. -/
noncomputable def nativeCtHopWordReduction
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) : Crypto.Distinguisher := fun κ sampleWord => do
  let n := (P κ).n
  let q := (P κ).q
  let p := (P κ).p
  let U := (P κ).numAttrs
  let qCnt := Q κ
  let width := sampleBitWidth q κ
  let pair := ModuleLWE.sampleDecoder.decode sampleWord
  let cUnpack := decodeMatrixCol (2 + U) n pair.1
  let dRaw := decodeVecChunk (2 + U) n pair.2
  let dScaled := dRaw.map (smulResidues n q p)
  let a' := cUnpack.getD 0 (zerosList n)
  let pk0 := cUnpack.getD 1 (zerosList n)
  let pkAttr := cUnpack.drop 2
  let dPrime := dScaled.getD 0 (zerosList n)
  let dMain := dScaled.getD 1 (zerosList n)
  let dLeaf := dScaled.drop 2
  let aAttr ← samplePolyListMod width n q U
  let uVec ← samplePolyListMod width n q qCnt
  let skUVec ← samplePolyListMod width n q qCnt
  let invAttrVec := computeInvAttrVec p n U aAttr
  let pkWords := encWordPublicKey (a', pk0, pkAttr)
  let p1Out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
    (adv.phase1 κ pkWords)).run []
  let chWord := p1Out.1.1
  let st := p1Out.1.2
  let log₁ := p1Out.2
  if isWellFormedPreOrder q U chWord.1 && hasDistinctLeavesPreOrder chWord.1 &&
      isLogAdmissibleWords qCnt chWord.1 log₁ then
    let bit ← ProbComp.uniform Bool
    let tailTape ← samplePolyListMod width n q (tailCountPreOrder chWord.1)
    let msg := if bit then chWord.2.2 else chWord.2.1
    let cLeaf := computeLeafCiphertexts n q U pkAttr chWord.1 (zerosList n) tailTape dLeaf
    let cPrime := dPrime
    let cMain := addResiduesPad n q dMain msg
    let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
    let p2Out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
      (adv.phase2 κ st ctWords)).run log₁
    if isLogAdmissibleWords qCnt chWord.1 p2Out.2 then
      return p2Out.1 == bit
    else
      return false
  else
    return false

/-- Equation lemma for `nativeCtHopWordReduction`. -/
theorem nativeCtHopWordReduction_eq
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (κ : ℕ) (sampleWord : List Bool) :
    nativeCtHopWordReduction P noiseWordSampler Q adv κ sampleWord = do
      let n := (P κ).n
      let q := (P κ).q
      let p := (P κ).p
      let U := (P κ).numAttrs
      let qCnt := Q κ
      let width := sampleBitWidth q κ
      let pair := ModuleLWE.sampleDecoder.decode sampleWord
      let cUnpack := decodeMatrixCol (2 + U) n pair.1
      let dRaw := decodeVecChunk (2 + U) n pair.2
      let dScaled := dRaw.map (smulResidues n q p)
      let a' := cUnpack.getD 0 (zerosList n)
      let pk0 := cUnpack.getD 1 (zerosList n)
      let pkAttr := cUnpack.drop 2
      let dPrime := dScaled.getD 0 (zerosList n)
      let dMain := dScaled.getD 1 (zerosList n)
      let dLeaf := dScaled.drop 2
      let aAttr ← samplePolyListMod width n q U
      let uVec ← samplePolyListMod width n q qCnt
      let skUVec ← samplePolyListMod width n q qCnt
      let invAttrVec := computeInvAttrVec p n U aAttr
      let pkWords := encWordPublicKey (a', pk0, pkAttr)
      let p1Out ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
        (adv.phase1 κ pkWords)).run []
      let chWord := p1Out.1.1
      let st := p1Out.1.2
      let log₁ := p1Out.2
      if isWellFormedPreOrder q U chWord.1 && hasDistinctLeavesPreOrder chWord.1 &&
          isLogAdmissibleWords qCnt chWord.1 log₁ then
        let bit ← ProbComp.uniform Bool
        let tailTape ← samplePolyListMod width n q (tailCountPreOrder chWord.1)
        let msg := if bit then chWord.2.2 else chWord.2.1
        let cLeaf := computeLeafCiphertexts n q U pkAttr chWord.1 (zerosList n) tailTape dLeaf
        let cPrime := dPrime
        let cMain := addResiduesPad n q dMain msg
        let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
        let p2Out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
          (adv.phase2 κ st ctWords)).run log₁
        if isLogAdmissibleWords qCnt chWord.1 p2Out.2 then
          return p2Out.1 == bit
        else
          return false
      else
        return false := by rfl

/-- Native typed Hybrid 1 → Hybrid 2 Module-LWE distinguisher wrapped via
`Distinguisher.ofWords`. -/
noncomputable def nativeCtHopReduction
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) :
    ModuleLWE.Distinguisher (fun κ => 2 + (P κ).numAttrs) (fun _ => 1)
      (fun κ => (P κ).n) (fun κ => (P κ).q) :=
  ModuleLWE.Distinguisher.ofWords (nativeCtHopWordReduction P noiseWordSampler Q adv)

/-- Equation lemma for `nativeCtHopReduction`. -/
theorem nativeCtHopReduction_eq
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (κ : ℕ)
    (C : Matrix (Fin (2 + (P κ).numAttrs)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q))
    (D : Fin (2 + (P κ).numAttrs) → Fin (P κ).n → ZMod (P κ).q) :
    nativeCtHopReduction P noiseWordSampler Q adv κ C D =
      nativeCtHopWordReduction P noiseWordSampler Q adv κ (ModuleLWE.encodeSample (C, D)) := by rfl

/-! ### Turing-Machine Strict PPT Certificates for Both Reductions -/

private noncomputable def keyGenOracleResources
    {Caller : Type} (n q : Caller → ℕ) (skUVec : Caller → List (List ℕ))
    (c : Caller) (req : List Bool) : ℕ :=
  let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode req
  let skU := (skUVec c).getD decoded.1 (zerosList (n c))
  2 * (encList encNat skU).length + 2 + (n c) * (2 * (encNat (q c)).length + 1) +
    (2 * (encPair encNat encNat decoded).length + 2)

theorem computableInPolyTime_listGetD_dyn {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {l : γ → List α} {idx : γ → ℕ} {d : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) (d x)) encIn encA := by
  have heq : (fun x => (l x).getD (idx x) (d x)) = fun x => ((l x)[idx x]?).getD (d x) := by
    funext x
    simp [List.getD]
  rw [heq]
  exact ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.getElem? hl hidx) hd

theorem computableInPolyTime_boolAndDecide {γ : Type} {encIn : γ ↪ List Bool}
    {p q : γ → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (q x)]
    (hp : ComputableInPolyTime (fun x => decide (p x)) encIn encBool)
    (hq : ComputableInPolyTime (fun x => decide (q x)) encIn encBool) :
    ComputableInPolyTime (fun x => decide (p x ∧ q x)) encIn encBool := by
  have heq : (fun x => decide (p x ∧ q x)) = fun x => decide (p x) && decide (q x) := by
    funext x
    by_cases hx : p x <;> by_cases hy : q x <;> simp [hx, hy]
  rw [heq]
  exact ComputableInPolyTime.bool_and' hp hq

theorem computableInPolyTime_keyGenWordReply
    {γ : Type} {encIn : γ ↪ List Bool}
    {n q p U Q : γ → ℕ} {invAttrVec uVec skUVec : γ → List (List ℕ)}
    {req : γ → List Bool} {e : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hp : ComputableInPolyTime p encIn encNat)
    (hU : ComputableInPolyTime U encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn encUnary)
    (hinv : ComputableInPolyTime invAttrVec encIn (encList (encList encNat)))
    (hu : ComputableInPolyTime uVec encIn (encList (encList encNat)))
    (hskU : ComputableInPolyTime skUVec encIn (encList (encList encNat)))
    (hreq : ComputableInPolyTime req encIn encBits)
    (he : ComputableInPolyTime e encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => keyGenWordReply (n x) (q x) (p x) (U x) (Q x)
        (invAttrVec x) (uVec x) (skUVec x) (req x) (e x))
      encIn encBits := by
  have hrew :
      (fun x => keyGenWordReply (n x) (q x) (p x) (U x) (Q x)
        (invAttrVec x) (uVec x) (skUVec x) (req x) (e x)) =
      fun x =>
        if decide (((Decoder.pair Decoder.unary Decoder.unary).decode (req x)).1 < Q x ∧
            ((Decoder.pair Decoder.unary Decoder.unary).decode (req x)).2 < U x) = true then
          let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode (req x)
          let skU := (skUVec x).getD decoded.1 (zerosList (n x))
          let invA := (invAttrVec x).getD decoded.2 (zerosList (n x))
          let u := (uVec x).getD decoded.1 (zerosList (n x))
          let prod := Cslib.negacyclicMulResidues (n x) (q x) invA u
          let skAttr := addResiduesPad (n x) (q x) prod (smulResidues (n x) (q x) (p x) (e x))
          encPair (encList encNat) (encList encNat) (skU, skAttr)
        else [] := by
    funext x
    simp only [keyGenWordReply, decide_eq_true_eq]
  rw [hrew]
  have hdec : ComputableInPolyTime
      (fun x => (Decoder.pair Decoder.unary Decoder.unary).decode (req x))
      encIn (encPair encUnary encUnary) :=
    (Decoder.pair Decoder.unary Decoder.unary).computableInPolyTime.comp hreq
  have hcond := computableInPolyTime_boolAndDecide
    (ComputableInPolyTime.unary_lt' hdec.fst' hQ)
    (ComputableInPolyTime.unary_lt' hdec.snd' hU)
  have hzeros := computableInPolyTime_zerosList.comp hn
  have hskU' := computableInPolyTime_listGetD_dyn hskU hdec.fst' hzeros
  have hinvA' := computableInPolyTime_listGetD_dyn hinv hdec.snd' hzeros
  have hu' := computableInPolyTime_listGetD_dyn hu hdec.fst' hzeros
  have hprod := Cslib.computableInPolyTime_negacyclicMulResidues.comp
    ((hn.prod hq).prod (hinvA'.prod hu'))
  have hsmul := computableInPolyTime_smulResidues.comp ((hn.prod hq).prod (hp.prod he))
  have hskAttr := computableInPolyTime_addResiduesPad.comp ((hn.prod hq).prod (hprod.prod hsmul))
  have hthen : ComputableInPolyTime
      (fun x =>
        let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode (req x)
        let skU := (skUVec x).getD decoded.1 (zerosList (n x))
        let invA := (invAttrVec x).getD decoded.2 (zerosList (n x))
        let u := (uVec x).getD decoded.1 (zerosList (n x))
        let prod := Cslib.negacyclicMulResidues (n x) (q x) invA u
        let skAttr := addResiduesPad (n x) (q x) prod (smulResidues (n x) (q x) (p x) (e x))
        encPair (encList encNat) (encList encNat) (skU, skAttr))
      encIn encBits :=
    ComputableInPolyTime.encoding_comp (hskU'.prod hskAttr)
  exact ComputableInPolyTime.ite hcond hthen (ComputableInPolyTime.const [])

theorem isPPTOn_run_keyGenWordOracle
    {Caller : Type} {encIn : Caller ↪ List Bool}
    {α β : Type} {source : α ↪ List Bool} {output : β ↪ List Bool}
    {prog : α → WordOracleComp Unit β}
    (hprog : IsOraclePPTOn (Operation := Unit) source output prog)
    {n q p U Q κ : Caller → ℕ} {invAttrVec uVec skUVec : Caller → List (List ℕ)}
    {prepare : Caller → α} {initLog : Caller → List (ℕ × ℕ)}
    {noiseWordSampler : ℕ → ProbComp (List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hp : ComputableInPolyTime p encIn encNat)
    (hU : ComputableInPolyTime U encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn encUnary)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hinv : ComputableInPolyTime invAttrVec encIn (encList (encList encNat)))
    (hu : ComputableInPolyTime uVec encIn (encList (encList encNat)))
    (hskU : ComputableInPolyTime skUVec encIn (encList (encList encNat)))
    (hprepare : ComputableInPolyTime prepare encIn source)
    (hinitLog : ComputableInPolyTime initLog encIn (encList (encPair encNat encNat)))
    (hq_pos : ∀ c, 0 < q c)
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler) :
    IsPPTOn encIn (encPair output (encList (encPair encNat encNat)))
      fun c =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (keyGenWordOracle (n c) (q c) (p c) (U c) (Q c) (κ c) noiseWordSampler
              (invAttrVec c) (uVec c) (skUVec c)))
          (prog (prepare c))).run (initLog c) := by
  let stateEnc := encList (encPair encNat encNat)
  let resources : Caller → List Bool → ℕ := keyGenOracleResources n q skUVec
  have hfstP := ComputableInPolyTime.fst encIn encBits
  have hsndP := ComputableInPolyTime.snd encIn encBits
  have hdec : ComputableInPolyTime
      (fun pair : Caller × List Bool => (Decoder.pair Decoder.unary Decoder.unary).decode pair.2)
      (encPair encIn encBits) (encPair encUnary encUnary) :=
    (Decoder.pair Decoder.unary Decoder.unary).computableInPolyTime.comp hsndP
  have hdecNat : ComputableInPolyTime
      (fun pair : Caller × List Bool => (Decoder.pair Decoder.unary Decoder.unary).decode pair.2)
      (encPair encIn encBits) (encPair encNat encNat) :=
    (ComputableInPolyTime.unary_to_binary.comp hdec.fst').prod
      (ComputableInPolyTime.unary_to_binary.comp hdec.snd')
  have hskU_val : ComputableInPolyTime
      (fun pair : Caller × List Bool =>
        (skUVec pair.1).getD
          ((Decoder.pair Decoder.unary Decoder.unary).decode pair.2).1
          (zerosList (n pair.1)))
      (encPair encIn encBits) (encList encNat) :=
    computableInPolyTime_listGetD_dyn (hskU.comp hfstP) hdec.fst'
      (computableInPolyTime_zerosList.comp (hn.comp hfstP))
  have hskU_len : ComputableInPolyTime
      (fun pair : Caller × List Bool =>
        (encList encNat ((skUVec pair.1).getD
          ((Decoder.pair Decoder.unary Decoder.unary).decode pair.2).1
          (zerosList (n pair.1)))).length)
      (encPair encIn encBits) encUnary :=
    (ComputableInPolyTime.encoding_length (encList encNat)).comp hskU_val
  have hq_len : ComputableInPolyTime (fun pair : Caller × List Bool => (encNat (q pair.1)).length)
      (encPair encIn encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp (hq.comp hfstP)
  have hpair_len : ComputableInPolyTime
      (fun pair : Caller × List Bool =>
        (encPair encNat encNat
          ((Decoder.pair Decoder.unary Decoder.unary).decode pair.2)).length)
      (encPair encIn encBits) encUnary :=
    (ComputableInPolyTime.encoding_length (encPair encNat encNat)).comp hdecNat
  have hres_pt : ComputableInPolyTime (fun pair : Caller × List Bool => resources pair.1 pair.2)
      (encPair encIn encBits) encUnary := by
    have hc2 := ComputableInPolyTime.const (encIn := encPair encIn encBits) (encOut := encUnary) 2
    have hc1 := ComputableInPolyTime.const (encIn := encPair encIn encBits) (encOut := encUnary) 1
    have t1 := (hc2.unary_mul' hskU_len).unary_add' hc2
    have t2 := (hn.comp hfstP).unary_mul' ((hc2.unary_mul' hq_len).unary_add' hc1)
    have t3 := (hc2.unary_mul' hpair_len).unary_add' hc2
    exact (t1.unary_add' t2).unary_add' t3
  let encH := encPair encIn (encPair (encPair encUnit encBits) stateEnc)
  have hH_caller : ComputableInPolyTime (fun x : Caller × (Unit × List Bool) × List (ℕ × ℕ) => x.1)
      encH encIn := ComputableInPolyTime.fst _ _
  have hH_req : ComputableInPolyTime
      (fun x : Caller × (Unit × List Bool) × List (ℕ × ℕ) => x.2.1.2) encH encBits :=
    (ComputableInPolyTime.snd encIn _).fst'.snd'
  have hH_log : ComputableInPolyTime
      (fun x : Caller × (Unit × List Bool) × List (ℕ × ℕ) => x.2.2) encH stateEnc :=
    (ComputableInPolyTime.snd encIn _).snd'
  have hH_dec : ComputableInPolyTime
      (fun x : Caller × (Unit × List Bool) × List (ℕ × ℕ) =>
        (Decoder.pair Decoder.unary Decoder.unary).decode x.2.1.2)
      encH (encPair encUnary encUnary) :=
    (Decoder.pair Decoder.unary Decoder.unary).computableInPolyTime.comp hH_req
  have hH_decNat : ComputableInPolyTime
      (fun x : Caller × (Unit × List Bool) × List (ℕ × ℕ) =>
        (Decoder.pair Decoder.unary Decoder.unary).decode x.2.1.2)
      encH (encPair encNat encNat) :=
    (ComputableInPolyTime.unary_to_binary.comp hH_dec.fst').prod
      (ComputableInPolyTime.unary_to_binary.comp hH_dec.snd')
  have hH_cond : ComputableInPolyTime
      (fun x : Caller × (Unit × List Bool) × List (ℕ × ℕ) =>
        decide (((Decoder.pair Decoder.unary Decoder.unary).decode x.2.1.2).1 < Q x.1 ∧
          ((Decoder.pair Decoder.unary Decoder.unary).decode x.2.1.2).2 < U x.1))
      encH encBool :=
    computableInPolyTime_boolAndDecide
      (ComputableInPolyTime.unary_lt' hH_dec.fst' (hQ.comp hH_caller))
      (ComputableInPolyTime.unary_lt' hH_dec.snd' (hU.comp hH_caller))
  have hH_else : IsPPTOn encH (encPair encBits stateEnc)
      (fun x => pure ([], x.2.2)) :=
    ((ComputableInPolyTime.const []).prod hH_log).isPPTOn
  have hH_then : IsPPTOn encH (encPair encBits stateEnc)
      (fun x => do
        let e ← noiseWordSampler (κ x.1)
        pure (keyGenWordReply (n x.1) (q x.1) (p x.1) (U x.1) (Q x.1)
          (invAttrVec x.1) (uVec x.1) (skUVec x.1) x.2.1.2 e,
          (Decoder.pair Decoder.unary Decoder.unary).decode x.2.1.2 :: x.2.2)) := by
    refine (hnoise.preprocess (hκ.comp hH_caller)).bind_with ?_
    let encHE := encPair encH (encList encNat)
    have hF := ComputableInPolyTime.fst encH (encList encNat)
    have hS := ComputableInPolyTime.snd encH (encList encNat)
    have hc := hH_caller.comp hF
    have hrep := computableInPolyTime_keyGenWordReply (hn.comp hc) (hq.comp hc) (hp.comp hc)
      (hU.comp hc) (hQ.comp hc) (hinv.comp hc) (hu.comp hc) (hskU.comp hc) (hH_req.comp hF) hS
    have hlogNext := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hH_decNat.comp hF).prod (hH_log.comp hF))
    exact (hrep.prod hlogNext).isPPTOn
  refine hprog.run_interpret_preprocess (operationEncoding := encUnit)
    (stateEncoding := stateEnc)
    (prepare := prepare)
    (initial := initLog)
    (resources := resources)
    hprepare ?_ hinitLog (fun _ _ => True) (fun _ => trivial) hres_pt ?_
  · dsimp only [keyGenWordOracle]
    exact IsPPTOn.ite hH_cond hH_then hH_else
  · intro c req state _ result hresult
    dsimp only [keyGenWordOracle] at hresult
    split_ifs at hresult with hcond
    · rw [ProbComp.eval_bind] at hresult
      rcases (PMF.mem_support_bind_iff _ _ _).mp hresult with ⟨e, _, hres_pure⟩
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres_pure
      subst hres_pure
      dsimp only [keyGenWordReply]
      simp only [hcond, and_self, ↓reduceIte]
      have hskAttr_bound := length_encList_nat_lt_bound
        (addResiduesPad (n c) (q c)
          (Cslib.negacyclicMulResidues (n c) (q c)
            ((invAttrVec c).getD ((Decoder.pair Decoder.unary Decoder.unary).decode req.2).2
              (zerosList (n c)))
            ((uVec c).getD ((Decoder.pair Decoder.unary Decoder.unary).decode req.2).1
              (zerosList (n c))))
          (smulResidues (n c) (q c) (p c) e))
        (n c) (q c) (length_addResiduesPad _ _ _ _).le
        (mem_addResiduesPad_lt (hq_pos c) _ _)
      refine ⟨trivial, ?_, ?_⟩
      · dsimp only [resources, keyGenOracleResources]
        enc_len
      · dsimp only [stateEnc, resources, keyGenOracleResources]
        enc_len
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
      subst hresult
      refine ⟨trivial, Nat.zero_le _, Nat.le_add_right _ _⟩


end Papers.arxiv_2401_14076
