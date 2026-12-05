module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Yue Ju, Zhongwen Zhu, Ashish
   Khisti, "Secure Inference for Vertically Partitioned Data Using Multiparty Homomorphic
   Encryption", arXiv:2405.03775, https://arxiv.org/abs/2405.03775. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_03775/README.md.
-/

public import Papers.arxiv_2405_03775.Privacy
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible

/-!
# Asymptotic Uniform Strict-PPT Privacy Analysis (`arXiv:2405.03775`, Theorem 4.1)

This module lifts the concrete Ring-LWE hybrid identities from `Privacy.lean` to the full
asymptotic uniform strict-PPT computational security theorem for **Theorem 4.1**
(, `main.tex:451-453`):

> For any subsets of at most colluded `N - 1` clients by the adversary, for any two messages
> `m₁` and `m₂`, no adversary has an advantage (better than `1/2` chance) in distinguishing
> between distributions `MPHE.Enc(cpk, m₁)` and `MPHE.Enc(cpk, m₂)`.

Assuming polynomial-time parameters `(N, n, q)`, a polynomial-time coalition family `C(κ)` of size
`|C(κ)| ≤ N(κ) - 1`, PPT key/encryption samplers, and the Decision Ring-LWE assumption
(`Cslib.Crypto.DecisionModuleLWEWith` at module rank `d = 1` for `1 × 1` key samples and `2 × 1`
ciphertext samples, per Section II-A, `main.tex:173`), we construct explicit uniform strict-PPT
word-level postprocessing programs `keyHopWordProg` and `ctHopWordProg`, verify their exact
distributional agreement with `keyHopKernel` and `ctHopKernel`, and conclude:

1. `ComputationallyIndistinguishable` between the encoded passive `(N - 1)`-collusion views for
   `m₁` and `m₂` (`mphe_collusion_indistinguishable_of_decisionRingLWE`); and
2. `Negligible` hidden-bit guessing advantage `|Pr[win] - 1/2|` for every uniform strict-PPT
   adversary (`mphe_collusion_guessingAdvantage_negligible`).

## Main definitions

* `Papers.arxiv_2405_03775.sumResidues`: coefficientwise residue-list polynomial sum modulo `q`.
* `Papers.arxiv_2405_03775.corruptIdxList`, `Papers.arxiv_2405_03775.firstHonestIdx`:
  canonical polynomial-time enumeration of colluding clients and selection of an honest client
  `h ∉ C`.
* `Papers.arxiv_2405_03775.encodeCollusionView`,
  `Papers.arxiv_2405_03775.collusionEncEnsemble`: bitstring encoding of `CollusionView` and
  asymptotic view ensemble.
* `Papers.arxiv_2405_03775.collusionEnsembleHiddenBitGame`: asymptotic hidden-bit guessing game.

## Main results

* `Papers.arxiv_2405_03775.mphe_collusion_indistinguishable_of_decisionRingLWE`: asymptotic
  Theorem 4.1 proving computational indistinguishability of
  `MPHE.Enc(cpk, m₁)` and `MPHE.Enc(cpk, m₂)` against all uniform strict-PPT adversaries
  corrupting up to `N - 1` clients under Decision Ring-LWE.
* `Papers.arxiv_2405_03775.mphe_collusion_guessingAdvantage_negligible`: Theorem 4.1 stated
  explicitly as negligible bias `|Pr[win] - 1/2|` in the hidden-bit distinguishing game.
-/

public section

namespace Papers.arxiv_2405_03775

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Native Residue-List Polynomial Summation and Coalition Helpers -/

/-- Coefficientwise sum modulo `q` of a list of degree-`< n` residue lists. -/
@[expose] def sumResidues (n q : ℕ) (ps : List (List ℕ)) : List ℕ :=
  (List.range n).map fun i => (ps.map fun p => p.getD i 0).sum % q

/-- Native `sumResidues` computes the residue list of a finite sum of polynomials in
`CiphertextRing n q`. -/
theorem sumResidues_ofFn {N n q : ℕ} [NeZero q] (f : Fin N → CiphertextRing n q) :
    sumResidues n q (List.ofFn fun j => polyResidues (f j).coeffs) =
      polyResidues (∑ j : Fin N, f j).coeffs := by
  apply List.ext_getElem (by simp [sumResidues, polyResidues]) fun i h1 _ => ?_
  have hi : i < n := by simpa [sumResidues] using h1
  simp only [sumResidues, polyResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    Negacyclic.coeffs_sum, Finset.sum_apply, List.map_ofFn, Function.comp_def,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, List.sum_ofFn, ← ZMod.val_natCast,
    Nat.cast_sum]
  exact congrArg ZMod.val (Finset.sum_congr rfl fun _ _ => by simp [hi])

/-- `sumResidues` is computable in polynomial time with unary degree `n` and binary modulus `q`. -/
private theorem computableInPolyTime_sumResidues {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {ps : α → List (List ℕ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hps : ComputableInPolyTime ps input encPolyVecResidues) :
    ComputableInPolyTime (fun x => sumResidues (n x) (q x) (ps x)) input (encList encNat) := by
  unfold sumResidues
  have hcol := ComputableInPolyTime.mapWithInput
    (f := fun (y : α × ℕ) (p : List ℕ) => p.getD y.2 0)
    (hps.comp (ComputableInPolyTime.fst input encUnary))
    ((ComputableInPolyTime.listGetD (encA := encNat) 0).comp
      ((ComputableInPolyTime.snd (encPair input encUnary) (encList encNat)).prod
        ((ComputableInPolyTime.snd input encUnary).comp
          (ComputableInPolyTime.fst (encPair input encUnary) (encList encNat)))))
  have hsum := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sum.comp hcol)
    (hq.comp (ComputableInPolyTime.fst input encUnary))
  have hrange := ComputableInPolyTime.range.comp hn
  simp only [Function.comp_def] at hsum hrange
  exact ComputableInPolyTime.mapWithInput hrange hsum

/-- Canonical ordered list of colluding client indices `< N` determined by Boolean indicator
`inC`. -/
@[expose] def corruptIdxList (N : ℕ) (inC : ℕ → Bool) : List ℕ :=
  (List.range N).filter inC

/-- First honest client index `< N` not selected by `inC` (defaults to `0` if none exists). -/
@[expose] def firstHonestIdx (N : ℕ) (inC : ℕ → Bool) : ℕ :=
  ((List.range N).filter fun i => !inC i).headD 0

/-- Whenever `0 < N`, `C.card ≤ N - 1`, and `inC` decides `C`, `firstHonestIdx N inC` is strictly
less than `N` and lies outside `C`. -/
theorem firstHonestIdx_spec {N : ℕ} (hN : 0 < N) (C : Finset (Fin N)) (hC : C.card ≤ N - 1)
    (inC : ℕ → Bool) (hinC : ∀ i : Fin N, i ∈ C ↔ inC i.val = true) :
    ∃ hlt : firstHonestIdx N inC < N, (⟨firstHonestIdx N inC, hlt⟩ : Fin N) ∉ C := by
  have hltCard : C.card < (Finset.univ : Finset (Fin N)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨h0, -, hh0⟩ := Finset.exists_mem_notMem_of_card_lt_card hltCard
  set L := (List.range N).filter fun i => !inC i
  have hmem0 : h0.val ∈ L := by
    simp only [L, List.mem_filter, List.mem_range, Bool.not_eq_true']
    refine ⟨h0.isLt, ?_⟩
    cases hval : inC h0.val with
    | false => rfl
    | true => exact absurd ((hinC h0).mpr hval) hh0
  cases hL : L with
  | nil =>
    rw [hL] at hmem0
    cases hmem0
  | cons x xs =>
    have hxMem : x ∈ L := by rw [hL]; simp
    simp only [L, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hxMem
    have hEq : firstHonestIdx N inC = x := by simp [firstHonestIdx, L, hL]
    refine ⟨hEq ▸ hxMem.1, ?_⟩
    intro hmem
    have htrue := (hinC ⟨firstHonestIdx N inC, hEq ▸ hxMem.1⟩).mp hmem
    simp only [hEq, hxMem.2, Bool.false_eq_true] at htrue

/-! ### Bitstring Encoding of `CollusionView` and Ensemble Definitions -/

/-- Canonical framing encoding of the 5-tuple `(a, pkShares, cpk.pub, corruptSE, (ct.c1, ct.c0))`
representing a `CollusionView`. -/
abbrev encCollusionViewTuple :
    (List ℕ × List (List ℕ) × List ℕ × List (List ℕ × List ℕ) × (List ℕ × List ℕ)) ↪ List Bool :=
  encPair (encList encNat)
    (encPair (encList (encList encNat))
      (encPair (encList encNat)
        (encPair (encList (encPair (encList encNat) (encList encNat)))
          (encPair (encList encNat) (encList encNat)))))

/-- Encode a `CollusionView N n q C` into a framed bitstring `List Bool` using the canonical
residue lists of all ring elements and the ordered coalition index list `corruptIdxList N inC`. -/
@[expose] def encodeCollusionView {N n q : ℕ} {C : Finset (Fin N)}
    (inC : ℕ → Bool) (v : CollusionView N n q C) : List Bool :=
  encCollusionViewTuple
    (polyResidues v.crs.coeffs,
      (List.ofFn fun i => polyResidues (v.pkShares i).coeffs,
        (polyResidues v.cpk.pub.coeffs,
          ((corruptIdxList N inC).map fun idx =>
            if h : idx < N then
              if hC : (⟨idx, h⟩ : Fin N) ∈ C then
                (polyResidues (v.corruptSecrets ⟨⟨idx, h⟩, hC⟩).coeffs,
                 polyResidues (v.corruptErrors ⟨⟨idx, h⟩, hC⟩).coeffs)
              else ([], [])
            else ([], []),
          (polyResidues v.ciphertext.c1.coeffs, polyResidues v.ciphertext.c0.coeffs)))))

/-- Encoded asymptotic passive `(N - 1)`-collusion view ensemble for plaintext family `m`. -/
noncomputable def collusionEncEnsemble (N n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (C : (κ : ℕ) → Finset (Fin (N κ))) (inC : ℕ → ℕ → Bool)
    (secretLaw keyNoise ephemeralLaw encNoise : (κ : ℕ) → PMF (CiphertextRing (n κ) (q κ)))
    (m : (κ : ℕ) → CiphertextRing (n κ) (q κ)) (κ : ℕ) : PMF (List Bool) :=
  (collusionEncView (C κ) (secretLaw κ) (keyNoise κ) (ephemeralLaw κ) (encNoise κ) (m κ)).map
    (encodeCollusionView (inC κ))

/-- Asymptotic hidden-bit guessing game for distinguishing two ensembles `X1` and `X2` with a
uniform distinguisher `A`: draw a uniform bit `b`, give `A κ` a sample from `X1 κ` (if `b = false`)
or `X2 κ` (if `b = true`), and output `guess == b`. -/
noncomputable def collusionEnsembleHiddenBitGame (X1 X2 : ℕ → PMF (List Bool))
    (A : Cslib.Crypto.Distinguisher) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (distinguishingGame (if b then X2 κ else X1 κ) (A κ)).map (fun guess => guess == b)

/-! ### Native Word-Level Reduction Programs and Exact Alignment -/

section WordReductions

/-- Residue lists of the `N` public-key shares with honest index `h` substituted by `bh`. -/
private def pkSharesResidues (N n q h : ℕ) (a bh : List ℕ)
    (sks errs : List (List ℕ)) : List (List ℕ) :=
  (List.range N).map fun i =>
    if i == h then bh
    else addResidues q (negacyclicMulResidues n q a (sks.getD i [])) (errs.getD i [])

/-- Residue-list pairs `(sk_i, e_i)` for all corrupt clients `i ∈ corruptIdxList N inC`. -/
private def corruptSEResidues (N : ℕ) (inC : ℕ → Bool)
    (sks errs : List (List ℕ)) : List (List ℕ × List ℕ) :=
  (corruptIdxList N inC).map fun i => (sks.getD i [], errs.getD i [])

/-- Reconstructed honest public-key share `bAgg - ∑_{i ≠ h} (a * sk_i + e_i)` on residues. -/
private def ctHopHonestShare (N n q h : ℕ) (a bAgg : List ℕ)
    (sks errs : List (List ℕ)) : List ℕ :=
  let otherPks := ((List.range N).filter fun i => !(i == h)).map fun i =>
    addResidues q (negacyclicMulResidues n q a (sks.getD i [])) (errs.getD i [])
  subResidues q bAgg (sumResidues n q otherPks)

/-- Core polynomial-time assembly for the `1 × 1` Ring-LWE key-hop reduction given decoded
`(a, bh)`. -/
private def keyHopCore (N n q h : ℕ) (inC : ℕ → Bool) (mRes a bh : List ℕ)
    (sks errs : List (List ℕ)) (r e1 e2 : List ℕ) : List Bool :=
  let pkShares := pkSharesResidues N n q h a bh sks errs
  let bAgg := sumResidues n q pkShares
  let corruptSE := corruptSEResidues N inC sks errs
  let c1 := addResidues q (negacyclicMulResidues n q a r) e1
  let c0 := addResidues q (addResidues q (negacyclicMulResidues n q bAgg r) e2) mRes
  encCollusionViewTuple (a, (pkShares, (bAgg, (corruptSE, (c1, c0)))))

/-- Deterministic assembly for the `1 × 1` Ring-LWE key-hop reduction. -/
private def keyHopAssemble (N n q h : ℕ) (inC : ℕ → Bool) (mRes : List ℕ)
    (sampleWord : List Bool) (sks errs : List (List ℕ)) (r e1 e2 : List ℕ) : List Bool :=
  let dec := ModuleLWE.sampleDecoder.decode sampleWord
  let M := ModuleLWE.entryResidues 1 1 n ((Decoder.list (Decoder.list Decoder.nat)).decode dec.1)
  let a := (M.getD 0 []).getD 0 []
  let bh := (ModuleLWE.chunkResidues 1 n dec.2).getD 0 []
  keyHopCore N n q h inC mRes a bh sks errs r e1 e2

/-- Core polynomial-time assembly for the `2 × 1` Ring-LWE ciphertext-hop reduction given decoded
`(a, bAgg, w0, w1)`. -/
private def ctHopCore (N n q h : ℕ) (inC : ℕ → Bool) (mRes a bAgg w0 w1 : List ℕ)
    (sks errs : List (List ℕ)) : List Bool :=
  let bh := ctHopHonestShare N n q h a bAgg sks errs
  let pkShares := pkSharesResidues N n q h a bh sks errs
  let corruptSE := corruptSEResidues N inC sks errs
  let c0 := addResidues q w1 mRes
  encCollusionViewTuple (a, (pkShares, (bAgg, (corruptSE, (w0, c0)))))

/-- Deterministic assembly for the `2 × 1` Ring-LWE ciphertext-hop reduction. -/
private def ctHopAssemble (N n q h : ℕ) (inC : ℕ → Bool) (mRes : List ℕ)
    (sampleWord : List Bool) (sks errs : List (List ℕ)) : List Bool :=
  let dec := ModuleLWE.sampleDecoder.decode sampleWord
  let M := ModuleLWE.entryResidues 2 1 n ((Decoder.list (Decoder.list Decoder.nat)).decode dec.1)
  let a := (M.getD 0 []).getD 0 []
  let bAgg := (M.getD 1 []).getD 0 []
  let w := ModuleLWE.chunkResidues 2 n dec.2
  let w0 := w.getD 0 []
  let w1 := w.getD 1 []
  ctHopCore N n q h inC mRes a bAgg w0 w1 sks errs

/-- Exact alignment between `keyHopAssemble` and `encodeCollusionView` on an encoded `1 × 1`
Module-LWE sample. -/
private theorem keyHopAssemble_encodeSample {N n q : ℕ} [NeZero q] (C : Finset (Fin N))
    (inC : ℕ → Bool) (hinC : ∀ i : Fin N, i ∈ C ↔ inC i.val = true)
    (h : Fin N) (m : CiphertextRing n q)
    (A : Matrix (Fin 1) (Fin 1) (Fin n → ZMod q)) (bVec : Fin 1 → Fin n → ZMod q)
    (sks errs : Fin N → CiphertextRing n q) (r e1 e2 : CiphertextRing n q) :
    keyHopAssemble N n q h.val inC (polyResidues m.coeffs)
      (ModuleLWE.encodeSample (A, bVec))
      (List.ofFn fun i => polyResidues (sks i).coeffs)
      (List.ofFn fun i => polyResidues (errs i).coeffs)
      (polyResidues r.coeffs) (polyResidues e1.coeffs) (polyResidues e2.coeffs) =
      encodeCollusionView inC
        (let a := Negacyclic.ofCoeffs (A 0 0)
         let bh := Negacyclic.ofCoeffs (bVec 0)
         let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h bh
         let cpk := dKeyGen a pkShares
         CollusionView.mk (C := C) a pkShares cpk (fun i => sks i.1) (fun i => errs i.1)
           (encrypt cpk r e1 e2 m)) := by
  set a := Negacyclic.ofCoeffs (A 0 0)
  set bh := Negacyclic.ofCoeffs (bVec 0)
  set pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h bh
  set cpk := dKeyGen a pkShares
  have hdec : ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, bVec)) =
      (ModuleSIS.encodeMatrix A, List.ofFn fun c : Fin (1 * n) => (flattenPolyVec bVec c).val) :=
    ModuleLWE.sampleDecoder.decode_enc _
  have hM : ModuleLWE.entryResidues 1 1 n
      ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix A)) =
      List.ofFn fun i => polyVecResidues (A i) :=
    ModuleLWE.entryResidues_encodeMatrix A
  have ha : ((List.ofFn fun i : Fin 1 => polyVecResidues (A i)).getD 0 []).getD 0 [] =
      polyResidues a.coeffs := by
    simp [polyVecResidues, a]
  have hw : ModuleLWE.chunkResidues 1 n
      (List.ofFn fun c : Fin (1 * n) => (flattenPolyVec bVec c).val) = polyVecResidues bVec :=
    ModuleLWE.chunkResidues_flattenPolyVec bVec
  have hbh : (polyVecResidues bVec).getD 0 [] = polyResidues bh.coeffs := by
    simp [polyVecResidues, bh]
  have hpk : ((List.range N).map fun i =>
        if i == h.val then polyResidues bh.coeffs
        else addResidues q
          (negacyclicMulResidues n q (polyResidues a.coeffs)
            ((List.ofFn fun j => polyResidues (sks j).coeffs).getD i []))
          ((List.ofFn fun j => polyResidues (errs j).coeffs).getD i [])) =
      List.ofFn fun i => polyResidues (pkShares i).coeffs := by
    apply List.ext_getElem (by simp) fun i h1 _ => ?_
    have hi : i < N := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, pkShares]
    by_cases hEq : (⟨i, hi⟩ : Fin N) = h
    · have hv : i = h.val := congrArg Fin.val hEq
      simp [hv]
    · have hv : i ≠ h.val := fun hval => hEq (Fin.ext hval)
      have hgetSk : (List.ofFn fun j => polyResidues (sks j).coeffs).getD i [] =
          polyResidues (sks ⟨i, hi⟩).coeffs := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hgetErr : (List.ofFn fun j => polyResidues (errs j).coeffs).getD i [] =
          polyResidues (errs ⟨i, hi⟩).coeffs := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [beq_false_of_ne hv, ite_eq_right Bool.false_ne_true, hgetSk, hgetErr,
        Function.update_of_ne hEq, coeffs_keyGenShare]
      rw [polyResidues, polyResidues, negacyclicMulResidues_ofFn (NeZero.pos q), ← polyResidues,
        addResidues_polyResidues]
  have hbAgg : sumResidues n q (List.ofFn fun i => polyResidues (pkShares i).coeffs) =
      polyResidues cpk.pub.coeffs := sumResidues_ofFn pkShares
  have hcor : (corruptIdxList N inC).map
      (fun i => ((List.ofFn fun j => polyResidues (sks j).coeffs).getD i [],
        (List.ofFn fun j => polyResidues (errs j).coeffs).getD i [])) =
      (corruptIdxList N inC).map fun idx =>
        if h : idx < N then
          if hC : (⟨idx, h⟩ : Fin N) ∈ C then
            (polyResidues (sks ⟨idx, h⟩).coeffs, polyResidues (errs ⟨idx, h⟩).coeffs)
          else ([], [])
        else ([], []) := by
    refine List.map_congr_left fun idx hidx => ?_
    simp only [corruptIdxList, List.mem_filter, List.mem_range] at hidx
    have hCmem : (⟨idx, hidx.1⟩ : Fin N) ∈ C := (hinC ⟨idx, hidx.1⟩).mpr hidx.2
    simp [List.getD_eq_getElem?_getD, hidx.1, hCmem]
  have hc1 : addResidues q (negacyclicMulResidues n q (polyResidues a.coeffs)
      (polyResidues r.coeffs)) (polyResidues e1.coeffs) =
      polyResidues (encrypt cpk r e1 e2 m).c1.coeffs := by
    simp only [encrypt_c1, cpk, dKeyGen_crs, Negacyclic.coeffs_add, Negacyclic.coeffs_mul]
    rw [polyResidues, polyResidues, negacyclicMulResidues_ofFn (NeZero.pos q), ← polyResidues,
      addResidues_polyResidues]
  have hc0 : addResidues q (addResidues q
      (negacyclicMulResidues n q (polyResidues cpk.pub.coeffs) (polyResidues r.coeffs))
      (polyResidues e2.coeffs)) (polyResidues m.coeffs) =
      polyResidues (encrypt cpk r e1 e2 m).c0.coeffs := by
    simp only [encrypt_c0, Negacyclic.coeffs_add, Negacyclic.coeffs_mul]
    rw [polyResidues, polyResidues, negacyclicMulResidues_ofFn (NeZero.pos q), ← polyResidues,
      addResidues_polyResidues, addResidues_polyResidues]
  unfold keyHopAssemble keyHopCore pkSharesResidues corruptSEResidues encodeCollusionView
  simp only [hdec, hM, ha, hw, hbh, hpk, hbAgg, hcor, hc1, hc0]
  rfl

/-- Exact alignment between `ctHopAssemble` and `encodeCollusionView` on an encoded `2 × 1`
Module-LWE sample. -/
private theorem ctHopAssemble_encodeSample {N n q : ℕ} [NeZero q] (C : Finset (Fin N))
    (inC : ℕ → Bool) (hinC : ∀ i : Fin N, i ∈ C ↔ inC i.val = true)
    (h : Fin N) (m : CiphertextRing n q)
    (M : Matrix (Fin 2) (Fin 1) (Fin n → ZMod q)) (w : Fin 2 → Fin n → ZMod q)
    (sks errs : Fin N → CiphertextRing n q) :
    ctHopAssemble N n q h.val inC (polyResidues m.coeffs)
      (ModuleLWE.encodeSample (M, w))
      (List.ofFn fun i => polyResidues (sks i).coeffs)
      (List.ofFn fun i => polyResidues (errs i).coeffs) =
      encodeCollusionView inC
        (let a := Negacyclic.ofCoeffs (M 0 0)
         let bAgg := Negacyclic.ofCoeffs (M 1 0)
         let ct : Ciphertext n q := ⟨Negacyclic.ofCoeffs (w 0), Negacyclic.ofCoeffs (w 1) + m⟩
         let otherSum := ∑ i ∈ Finset.univ.erase h, keyGenShare a (sks i) (errs i)
         let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h
           (bAgg - otherSum)
         let cpk := dKeyGen a pkShares
         CollusionView.mk (C := C) a pkShares cpk (fun i => sks i.1) (fun i => errs i.1) ct) := by
  set a := Negacyclic.ofCoeffs (M 0 0)
  set bAgg := Negacyclic.ofCoeffs (M 1 0)
  set otherSum := ∑ i ∈ Finset.univ.erase h, keyGenShare a (sks i) (errs i)
  set pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h (bAgg - otherSum)
  set cpk := dKeyGen a pkShares
  have hdec : ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (M, w)) =
      (ModuleSIS.encodeMatrix M, List.ofFn fun c : Fin (2 * n) => (flattenPolyVec w c).val) :=
    ModuleLWE.sampleDecoder.decode_enc _
  have hM : ModuleLWE.entryResidues 2 1 n
      ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix M)) =
      List.ofFn fun i => polyVecResidues (M i) :=
    ModuleLWE.entryResidues_encodeMatrix M
  have ha : ((List.ofFn fun i : Fin 2 => polyVecResidues (M i)).getD 0 []).getD 0 [] =
      polyResidues a.coeffs := by
    simp [polyVecResidues, a]
  have hbAggM : ((List.ofFn fun i : Fin 2 => polyVecResidues (M i)).getD 1 []).getD 0 [] =
      polyResidues bAgg.coeffs := by
    simp [polyVecResidues, bAgg]
  have hw : ModuleLWE.chunkResidues 2 n
      (List.ofFn fun c : Fin (2 * n) => (flattenPolyVec w c).val) = polyVecResidues w :=
    ModuleLWE.chunkResidues_flattenPolyVec w
  have hw0 : (polyVecResidues w).getD 0 [] = polyResidues (w 0) := by
    simp [polyVecResidues]
  have hw1 : (polyVecResidues w).getD 1 [] = polyResidues (w 1) := by
    simp [polyVecResidues]
  have hotherSum :
      sumResidues n q (((List.range N).filter fun i => !(i == h.val)).map fun i =>
        addResidues q
          (negacyclicMulResidues n q (polyResidues a.coeffs)
            ((List.ofFn fun j => polyResidues (sks j).coeffs).getD i []))
          ((List.ofFn fun j => polyResidues (errs j).coeffs).getD i [])) =
      polyResidues otherSum.coeffs := by
    -- Compute each coordinate `k < n` directly via `List.sum_toFinset` over `Fin N`.
    apply List.ext_getElem (by simp [sumResidues, polyResidues]) fun k hk _ => ?_
    have hkn : k < n := by simpa [sumResidues] using hk
    have hlist :
        ((((List.range N).filter fun i => !(i == h.val)).map fun i =>
          addResidues q
            (negacyclicMulResidues n q (polyResidues a.coeffs)
              ((List.ofFn fun j => polyResidues (sks j).coeffs).getD i []))
            ((List.ofFn fun j => polyResidues (errs j).coeffs).getD i [])).map
              fun p => p.getD k 0).sum =
        ∑ i ∈ Finset.univ.erase h, ((keyGenShare a (sks i) (errs i)).coeffs ⟨k, hkn⟩).val := by
      have hfin : (List.range N).filter (fun i => !(i == h.val)) =
          ((List.finRange N).filter (fun i : Fin N => i ≠ h)).map Fin.val := by
        have hrg : List.range N = (List.finRange N).map Fin.val :=
          List.ext_getElem (by simp) fun i hi _ => by simp
        rw [hrg, List.filter_map]
        rfl
      rw [hfin, List.map_map, List.map_map]
      have hterm :
          ((List.finRange N).filter (fun i : Fin N => i ≠ h)).map
            (((fun p => p.getD k 0) ∘ (fun i =>
              addResidues q
                (negacyclicMulResidues n q (polyResidues a.coeffs)
                  ((List.ofFn fun j => polyResidues (sks j).coeffs).getD i []))
                ((List.ofFn fun j => polyResidues (errs j).coeffs).getD i []))) ∘
              Fin.val) =
          ((List.finRange N).filter (fun i : Fin N => i ≠ h)).map
            (fun i : Fin N => ((keyGenShare a (sks i) (errs i)).coeffs ⟨k, hkn⟩).val) := by
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply]
        have hgetSk : (List.ofFn fun j => polyResidues (sks j).coeffs).getD i.val [] =
            polyResidues (sks i).coeffs := by
          simp [List.getD_eq_getElem?_getD, i.isLt]
        have hgetErr : (List.ofFn fun j => polyResidues (errs j).coeffs).getD i.val [] =
            polyResidues (errs i).coeffs := by
          simp [List.getD_eq_getElem?_getD, i.isLt]
        rw [hgetSk, hgetErr]
        have hres : addResidues q
            (negacyclicMulResidues n q (polyResidues a.coeffs) (polyResidues (sks i).coeffs))
            (polyResidues (errs i).coeffs) =
            polyResidues (keyGenShare a (sks i) (errs i)).coeffs := by
          rw [coeffs_keyGenShare, polyResidues, polyResidues,
            negacyclicMulResidues_ofFn (NeZero.pos q), ← polyResidues,
            addResidues_polyResidues]
        rw [hres]
        simp [polyResidues, List.getD_eq_getElem?_getD, hkn]
      rw [hterm]
      have hnodup : ((List.finRange N).filter (fun i : Fin N => i ≠ h)).Nodup :=
        (List.nodup_finRange N).filter _
      rw [← List.sum_toFinset _ hnodup]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp
    have hL : (sumResidues n q (((List.range N).filter fun i => !(i == h.val)).map fun i =>
        addResidues q
          (negacyclicMulResidues n q (polyResidues a.coeffs)
            ((List.ofFn fun j => polyResidues (sks j).coeffs).getD i []))
          ((List.ofFn fun j => polyResidues (errs j).coeffs).getD i [])))[k] =
        ((((List.range N).filter fun i => !(i == h.val)).map fun i =>
          addResidues q
            (negacyclicMulResidues n q (polyResidues a.coeffs)
              ((List.ofFn fun j => polyResidues (sks j).coeffs).getD i []))
            ((List.ofFn fun j => polyResidues (errs j).coeffs).getD i [])).map
              fun p => p.getD k 0).sum % q := by
      simp [sumResidues]
    have hR : (polyResidues otherSum.coeffs)[k]'(by simpa [polyResidues] using hkn) =
        (otherSum.coeffs ⟨k, hkn⟩).val := by
      simp [polyResidues]
    rw [hL, hR, hlist, ← ZMod.val_natCast, Nat.cast_sum]
    simp only [otherSum, Negacyclic.coeffs_sum, Finset.sum_apply]
    exact congrArg ZMod.val (Finset.sum_congr rfl fun _ _ => by simp)
  have hbh : subResidues q (polyResidues bAgg.coeffs) (polyResidues otherSum.coeffs) =
      polyResidues (bAgg - otherSum).coeffs := by
    simpa only [Negacyclic.coeffs_sub] using subResidues_polyResidues bAgg.coeffs otherSum.coeffs
  have hpk : ((List.range N).map fun i =>
        if i == h.val then polyResidues (bAgg - otherSum).coeffs
        else addResidues q
          (negacyclicMulResidues n q (polyResidues a.coeffs)
            ((List.ofFn fun j => polyResidues (sks j).coeffs).getD i []))
          ((List.ofFn fun j => polyResidues (errs j).coeffs).getD i [])) =
      List.ofFn fun i => polyResidues (pkShares i).coeffs := by
    apply List.ext_getElem (by simp) fun i h1 _ => ?_
    have hi : i < N := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, pkShares]
    by_cases hEq : (⟨i, hi⟩ : Fin N) = h
    · have hv : i = h.val := congrArg Fin.val hEq
      simp [hv]
    · have hv : i ≠ h.val := fun hval => hEq (Fin.ext hval)
      have hgetSk : (List.ofFn fun j => polyResidues (sks j).coeffs).getD i [] =
          polyResidues (sks ⟨i, hi⟩).coeffs := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hgetErr : (List.ofFn fun j => polyResidues (errs j).coeffs).getD i [] =
          polyResidues (errs ⟨i, hi⟩).coeffs := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [beq_false_of_ne hv, ite_eq_right Bool.false_ne_true, hgetSk, hgetErr,
        Function.update_of_ne hEq, coeffs_keyGenShare]
      rw [polyResidues, polyResidues, negacyclicMulResidues_ofFn (NeZero.pos q), ← polyResidues,
        addResidues_polyResidues]
  have hcpkPub : cpk.pub = bAgg := by
    simp only [cpk, dKeyGen_pub, pkShares]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h), Function.update_self]
    have hsum : ∑ i ∈ Finset.univ.erase h,
        Function.update (fun j => keyGenShare a (sks j) (errs j)) h (bAgg - otherSum) i =
        otherSum :=
      Finset.sum_congr rfl fun i hi =>
        Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hsum, sub_add_cancel]
  have hcor : (corruptIdxList N inC).map
      (fun i => ((List.ofFn fun j => polyResidues (sks j).coeffs).getD i [],
        (List.ofFn fun j => polyResidues (errs j).coeffs).getD i [])) =
      (corruptIdxList N inC).map fun idx =>
        if h : idx < N then
          if hC : (⟨idx, h⟩ : Fin N) ∈ C then
            (polyResidues (sks ⟨idx, h⟩).coeffs, polyResidues (errs ⟨idx, h⟩).coeffs)
          else ([], [])
        else ([], []) := by
    refine List.map_congr_left fun idx hidx => ?_
    simp only [corruptIdxList, List.mem_filter, List.mem_range] at hidx
    have hCmem : (⟨idx, hidx.1⟩ : Fin N) ∈ C := (hinC ⟨idx, hidx.1⟩).mpr hidx.2
    simp [List.getD_eq_getElem?_getD, hidx.1, hCmem]
  have hc0 : addResidues q (polyResidues (w 1)) (polyResidues m.coeffs) =
      polyResidues (Negacyclic.ofCoeffs (w 1) + m).coeffs := by
    simpa only [Negacyclic.coeffs_add, Negacyclic.coeffs_ofCoeffs] using
      addResidues_polyResidues (w 1) m.coeffs
  unfold ctHopAssemble ctHopCore ctHopHonestShare pkSharesResidues corruptSEResidues
    encodeCollusionView
  simp only [hdec, hM, ha, hbAggM, hw, hw0, hw1, hotherSum, hbh, hpk, hcor, hc0]
  change encCollusionViewTuple (_, (_, (polyResidues bAgg.coeffs, (_, _)))) =
    encCollusionViewTuple (_, (_, (polyResidues cpk.pub.coeffs, (_, _))))
  rw [hcpkPub]

/-! ### Polynomial-Time Certificates for `keyHopAssemble` and `ctHopAssemble` -/

/-- Boolean negation is computable in polynomial time. -/
private theorem computableInPolyTime_not {α : Type} {input : α ↪ List Bool} {b : α → Bool}
    (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun x => !b x) input encBool := by
  have h : (fun x => !b x) = fun x => if b x then false else true := by
    funext x; cases b x <;> rfl
  rw [h]
  exact ComputableInPolyTime.ite' hb (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const true)

/-- Framing the 6 residue components into `encCollusionViewTuple` is computable in polynomial
time. Factoring this out keeps `whnf` linear in the component proofs. -/
private theorem computableInPolyTime_encCollusionViewTuple
    {α : Type} {input : α ↪ List Bool}
    {a : α → List ℕ} {pkShares : α → List (List ℕ)} {bAgg : α → List ℕ}
    {corruptSE : α → List (List ℕ × List ℕ)} {c1 c0 : α → List ℕ}
    (ha : ComputableInPolyTime a input (encList encNat))
    (hpkShares : ComputableInPolyTime pkShares input (encList (encList encNat)))
    (hbAgg : ComputableInPolyTime bAgg input (encList encNat))
    (hcorSE : ComputableInPolyTime corruptSE input
      (encList (encPair (encList encNat) (encList encNat))))
    (hc1 : ComputableInPolyTime c1 input (encList encNat))
    (hc0 : ComputableInPolyTime c0 input (encList encNat)) :
    ComputableInPolyTime
      (fun x => encCollusionViewTuple
        (a x, (pkShares x, (bAgg x, (corruptSE x, (c1 x, c0 x))))))
      input encBits :=
  (ha.prod (hpkShares.prod (hbAgg.prod (hcorSE.prod (hc1.prod hc0))))).encoding_comp
    (output := encCollusionViewTuple)

/-- Polytime wrapper for `negacyclicMulResidues` avoiding `Function.comp` higher-order unfolding. -/
private theorem computableInPolyTime_negacyclicMul
    {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {a b : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime a input (encList encNat))
    (hb : ComputableInPolyTime b input (encList encNat)) :
    ComputableInPolyTime (fun x => negacyclicMulResidues (n x) (q x) (a x) (b x))
      input (encList encNat) := by
  simpa only [Function.comp_def] using
    Cslib.computableInPolyTime_negacyclicMulResidues.comp ((hn.prod hq).prod (ha.prod hb))

/-- `pkSharesResidues` is computable in polynomial time. -/
private theorem computableInPolyTime_pkSharesResidues
    {α : Type} {input : α ↪ List Bool}
    {N n q h : α → ℕ} {a bh : α → List ℕ} {sks errs : α → List (List ℕ)}
    (hN : ComputableInPolyTime N input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime h input encUnary)
    (ha : ComputableInPolyTime a input (encList encNat))
    (hbh : ComputableInPolyTime bh input (encList encNat))
    (hsks : ComputableInPolyTime sks input encPolyVecResidues)
    (herrs : ComputableInPolyTime errs input encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => pkSharesResidues (N x) (n x) (q x) (h x) (a x) (bh x) (sks x) (errs x))
      input (encList (encList encNat)) := by
  unfold pkSharesResidues
  have hFst := ComputableInPolyTime.fst input encUnary
  have hSnd := ComputableInPolyTime.snd input encUnary
  have hrange : ComputableInPolyTime (fun x => List.range (N x)) input (encList encUnary) := by
    simpa only [Function.comp_def] using ComputableInPolyTime.range.comp hN
  have hskI : ComputableInPolyTime (fun p : α × ℕ => (sks p.1).getD p.2 [])
      (encPair input encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput (hsks.comp hFst) hSnd []
  have herrI : ComputableInPolyTime (fun p : α × ℕ => (errs p.1).getD p.2 [])
      (encPair input encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput (herrs.comp hFst) hSnd []
  have hmul : ComputableInPolyTime
      (fun p : α × ℕ => negacyclicMulResidues (n p.1) (q p.1) (a p.1) ((sks p.1).getD p.2 []))
      (encPair input encUnary) (encList encNat) :=
    computableInPolyTime_negacyclicMul (hn.comp hFst) (hq.comp hFst) (ha.comp hFst) hskI
  have hadd : ComputableInPolyTime
      (fun p : α × ℕ =>
        addResidues (q p.1)
          (negacyclicMulResidues (n p.1) (q p.1) (a p.1) ((sks p.1).getD p.2 []))
          ((errs p.1).getD p.2 []))
      (encPair input encUnary) (encList encNat) :=
    ComputableInPolyTime.addResidues (hq.comp hFst) hmul herrI
  have hterm : ComputableInPolyTime
      (fun p : α × ℕ =>
        if (p.2 == h p.1) then bh p.1
        else addResidues (q p.1)
          (negacyclicMulResidues (n p.1) (q p.1) (a p.1) ((sks p.1).getD p.2 []))
          ((errs p.1).getD p.2 []))
      (encPair input encUnary) (encList encNat) :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq hSnd (hh.comp hFst))
      (hbh.comp hFst) hadd
  exact ComputableInPolyTime.mapWithInput
    (f := fun (x : α) (i : ℕ) =>
      if (i == h x) then bh x
      else addResidues (q x)
        (negacyclicMulResidues (n x) (q x) (a x) ((sks x).getD i []))
        ((errs x).getD i []))
    hrange hterm

/-- `corruptSEResidues` is computable in polynomial time. -/
private theorem computableInPolyTime_corruptSEResidues
    {α : Type} {input : α ↪ List Bool}
    {N : α → ℕ} {inC : α → ℕ → Bool} {sks errs : α → List (List ℕ)}
    (hN : ComputableInPolyTime N input encUnary)
    (hinC : ComputableInPolyTime (fun p : α × ℕ => inC p.1 p.2) (encPair input encUnary) encBool)
    (hsks : ComputableInPolyTime sks input encPolyVecResidues)
    (herrs : ComputableInPolyTime errs input encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => corruptSEResidues (N x) (inC x) (sks x) (errs x))
      input (encList (encPair (encList encNat) (encList encNat))) := by
  unfold corruptSEResidues
  have hFst := ComputableInPolyTime.fst input encUnary
  have hSnd := ComputableInPolyTime.snd input encUnary
  have hcorIdx : ComputableInPolyTime (fun x => corruptIdxList (N x) (inC x)) input
      (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (test := inC) (ComputableInPolyTime.range.comp hN) hinC
  exact ComputableInPolyTime.mapWithInput
    (f := fun (x : α) (i : ℕ) => ((sks x).getD i [], (errs x).getD i []))
    hcorIdx
    ((ComputableInPolyTime.listGetDWithInput (hsks.comp hFst) hSnd []).prod
      (ComputableInPolyTime.listGetDWithInput (herrs.comp hFst) hSnd []))

/-- `ctHopHonestShare` is computable in polynomial time. -/
private theorem computableInPolyTime_ctHopHonestShare
    {α : Type} {input : α ↪ List Bool}
    {N n q h : α → ℕ} {a bAgg : α → List ℕ} {sks errs : α → List (List ℕ)}
    (hN : ComputableInPolyTime N input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime h input encUnary)
    (ha : ComputableInPolyTime a input (encList encNat))
    (hbAgg : ComputableInPolyTime bAgg input (encList encNat))
    (hsks : ComputableInPolyTime sks input encPolyVecResidues)
    (herrs : ComputableInPolyTime errs input encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => ctHopHonestShare (N x) (n x) (q x) (h x) (a x) (bAgg x) (sks x) (errs x))
      input (encList encNat) := by
  unfold ctHopHonestShare
  have hFst := ComputableInPolyTime.fst input encUnary
  have hSnd := ComputableInPolyTime.snd input encUnary
  have hrange : ComputableInPolyTime (fun x => List.range (N x)) input (encList encUnary) := by
    simpa only [Function.comp_def] using ComputableInPolyTime.range.comp hN
  have hnotEq : ComputableInPolyTime (fun p : α × ℕ => !(p.2 == h p.1))
      (encPair input encUnary) encBool :=
    computableInPolyTime_not (ComputableInPolyTime.unary_beq hSnd (hh.comp hFst))
  have hotherIdx := ComputableInPolyTime.filterWithInput
    (test := fun x i => !(i == h x)) hrange hnotEq
  have hskI : ComputableInPolyTime (fun p : α × ℕ => (sks p.1).getD p.2 [])
      (encPair input encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput (hsks.comp hFst) hSnd []
  have herrI : ComputableInPolyTime (fun p : α × ℕ => (errs p.1).getD p.2 [])
      (encPair input encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput (herrs.comp hFst) hSnd []
  have hmul : ComputableInPolyTime
      (fun p : α × ℕ => negacyclicMulResidues (n p.1) (q p.1) (a p.1) ((sks p.1).getD p.2 []))
      (encPair input encUnary) (encList encNat) :=
    computableInPolyTime_negacyclicMul (hn.comp hFst) (hq.comp hFst) (ha.comp hFst) hskI
  have hshareTerm : ComputableInPolyTime
      (fun p : α × ℕ =>
        addResidues (q p.1)
          (negacyclicMulResidues (n p.1) (q p.1) (a p.1) ((sks p.1).getD p.2 []))
          ((errs p.1).getD p.2 []))
      (encPair input encUnary) (encList encNat) :=
    ComputableInPolyTime.addResidues (hq.comp hFst) hmul herrI
  have hotherPks := ComputableInPolyTime.mapWithInput
    (f := fun (x : α) (i : ℕ) =>
      addResidues (q x)
        (negacyclicMulResidues (n x) (q x) (a x) ((sks x).getD i []))
        ((errs x).getD i []))
    hotherIdx hshareTerm
  have hotherSum := computableInPolyTime_sumResidues hn hq hotherPks
  exact ComputableInPolyTime.subResidues hq hbAgg hotherSum

/-- `keyHopCore` is computable in polynomial time. -/
private theorem computableInPolyTime_keyHopCore
    {α : Type} {input : α ↪ List Bool}
    {N n q h : α → ℕ} {inC : α → ℕ → Bool} {mRes a bh : α → List ℕ}
    {sks errs : α → List (List ℕ)} {r e1 e2 : α → List ℕ}
    (hN : ComputableInPolyTime N input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime h input encUnary)
    (hinC : ComputableInPolyTime (fun p : α × ℕ => inC p.1 p.2) (encPair input encUnary) encBool)
    (hmRes : ComputableInPolyTime mRes input (encList encNat))
    (ha : ComputableInPolyTime a input (encList encNat))
    (hbh : ComputableInPolyTime bh input (encList encNat))
    (hsks : ComputableInPolyTime sks input encPolyVecResidues)
    (herrs : ComputableInPolyTime errs input encPolyVecResidues)
    (hr : ComputableInPolyTime r input (encList encNat))
    (he1 : ComputableInPolyTime e1 input (encList encNat))
    (he2 : ComputableInPolyTime e2 input (encList encNat)) :
    ComputableInPolyTime
      (fun x => keyHopCore (N x) (n x) (q x) (h x) (inC x) (mRes x)
        (a x) (bh x) (sks x) (errs x) (r x) (e1 x) (e2 x))
      input encBits := by
  unfold keyHopCore
  have hpkShares := computableInPolyTime_pkSharesResidues hN hn hq hh ha hbh hsks herrs
  have hbAgg := computableInPolyTime_sumResidues hn hq hpkShares
  have hcorSE := computableInPolyTime_corruptSEResidues hN hinC hsks herrs
  have hmulAR :=
    Cslib.computableInPolyTime_negacyclicMulResidues.comp ((hn.prod hq).prod (ha.prod hr))
  have hc1 := ComputableInPolyTime.addResidues hq hmulAR he1
  have hmulBR :=
    Cslib.computableInPolyTime_negacyclicMulResidues.comp ((hn.prod hq).prod (hbAgg.prod hr))
  have hc0 := ComputableInPolyTime.addResidues hq
    (ComputableInPolyTime.addResidues hq hmulBR he2) hmRes
  exact computableInPolyTime_encCollusionViewTuple ha hpkShares hbAgg hcorSE hc1 hc0

/-- `keyHopAssemble` is computable in polynomial time. -/
private theorem computableInPolyTime_keyHopAssemble
    {α : Type} {input : α ↪ List Bool}
    {N n q h : α → ℕ} {inC : α → ℕ → Bool} {mRes : α → List ℕ}
    {sampleWord : α → List Bool} {sks errs : α → List (List ℕ)} {r e1 e2 : α → List ℕ}
    (hN : ComputableInPolyTime N input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime h input encUnary)
    (hinC : ComputableInPolyTime (fun p : α × ℕ => inC p.1 p.2) (encPair input encUnary) encBool)
    (hmRes : ComputableInPolyTime mRes input (encList encNat))
    (hsample : ComputableInPolyTime sampleWord input encBits)
    (hsks : ComputableInPolyTime sks input encPolyVecResidues)
    (herrs : ComputableInPolyTime errs input encPolyVecResidues)
    (hr : ComputableInPolyTime r input (encList encNat))
    (he1 : ComputableInPolyTime e1 input (encList encNat))
    (he2 : ComputableInPolyTime e2 input (encList encNat)) :
    ComputableInPolyTime
      (fun x => keyHopAssemble (N x) (n x) (q x) (h x) (inC x) (mRes x)
        (sampleWord x) (sks x) (errs x) (r x) (e1 x) (e2 x))
      input encBits := by
  dsimp only [keyHopAssemble]
  have hdec := ModuleLWE.sampleDecoder.computableInPolyTime.comp hsample
  have hrows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hdec.fst'
  have hM := ComputableInPolyTime.entryResidues
    (ComputableInPolyTime.const (encOut := encUnary) 1)
    (ComputableInPolyTime.const (encOut := encUnary) 1) hn hrows
  have ha := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hM (ComputableInPolyTime.const 0) [])
    (ComputableInPolyTime.const 0) []
  have hchunk := ComputableInPolyTime.chunkResidues
    (ComputableInPolyTime.const (encOut := encUnary) 1) hn hdec.snd'
  have hbh := ComputableInPolyTime.listGetDWithInput hchunk (ComputableInPolyTime.const 0) []
  exact computableInPolyTime_keyHopCore hN hn hq hh hinC hmRes ha hbh hsks herrs hr he1 he2

/-- `ctHopCore` is computable in polynomial time. -/
private theorem computableInPolyTime_ctHopCore
    {α : Type} {input : α ↪ List Bool}
    {N n q h : α → ℕ} {inC : α → ℕ → Bool} {mRes a bAgg w0 w1 : α → List ℕ}
    {sks errs : α → List (List ℕ)}
    (hN : ComputableInPolyTime N input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime h input encUnary)
    (hinC : ComputableInPolyTime (fun p : α × ℕ => inC p.1 p.2) (encPair input encUnary) encBool)
    (hmRes : ComputableInPolyTime mRes input (encList encNat))
    (ha : ComputableInPolyTime a input (encList encNat))
    (hbAgg : ComputableInPolyTime bAgg input (encList encNat))
    (hw0 : ComputableInPolyTime w0 input (encList encNat))
    (hw1 : ComputableInPolyTime w1 input (encList encNat))
    (hsks : ComputableInPolyTime sks input encPolyVecResidues)
    (herrs : ComputableInPolyTime errs input encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => ctHopCore (N x) (n x) (q x) (h x) (inC x) (mRes x)
        (a x) (bAgg x) (w0 x) (w1 x) (sks x) (errs x))
      input encBits := by
  unfold ctHopCore
  have hbh := computableInPolyTime_ctHopHonestShare hN hn hq hh ha hbAgg hsks herrs
  have hpkShares := computableInPolyTime_pkSharesResidues hN hn hq hh ha hbh hsks herrs
  have hcorSE := computableInPolyTime_corruptSEResidues hN hinC hsks herrs
  have hc0 := ComputableInPolyTime.addResidues hq hw1 hmRes
  exact computableInPolyTime_encCollusionViewTuple ha hpkShares hbAgg hcorSE hw0 hc0

/-- `ctHopAssemble` is computable in polynomial time. -/
private theorem computableInPolyTime_ctHopAssemble
    {α : Type} {input : α ↪ List Bool}
    {N n q h : α → ℕ} {inC : α → ℕ → Bool} {mRes : α → List ℕ}
    {sampleWord : α → List Bool} {sks errs : α → List (List ℕ)}
    (hN : ComputableInPolyTime N input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime h input encUnary)
    (hinC : ComputableInPolyTime (fun p : α × ℕ => inC p.1 p.2) (encPair input encUnary) encBool)
    (hmRes : ComputableInPolyTime mRes input (encList encNat))
    (hsample : ComputableInPolyTime sampleWord input encBits)
    (hsks : ComputableInPolyTime sks input encPolyVecResidues)
    (herrs : ComputableInPolyTime errs input encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => ctHopAssemble (N x) (n x) (q x) (h x) (inC x) (mRes x)
        (sampleWord x) (sks x) (errs x))
      input encBits := by
  dsimp only [ctHopAssemble]
  have hdec := ModuleLWE.sampleDecoder.computableInPolyTime.comp hsample
  have hrows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hdec.fst'
  have hM := ComputableInPolyTime.entryResidues
    (ComputableInPolyTime.const (encOut := encUnary) 2)
    (ComputableInPolyTime.const (encOut := encUnary) 1) hn hrows
  have ha := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hM (ComputableInPolyTime.const 0) [])
    (ComputableInPolyTime.const 0) []
  have hbAgg := ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hM (ComputableInPolyTime.const 1) [])
    (ComputableInPolyTime.const 0) []
  have hw := ComputableInPolyTime.chunkResidues
    (ComputableInPolyTime.const (encOut := encUnary) 2) hn hdec.snd'
  have hw0 := ComputableInPolyTime.listGetDWithInput hw (ComputableInPolyTime.const 0) []
  have hw1 := ComputableInPolyTime.listGetDWithInput hw (ComputableInPolyTime.const 1) []
  exact computableInPolyTime_ctHopCore hN hn hq hh hinC hmRes ha hbAgg hw0 hw1 hsks herrs

/-- Word-level PPT postprocessor realizing `keyHopKernel`. -/
private noncomputable def keyHopWordProg
    (N n q : ℕ → ℕ) (inC : ℕ → ℕ → Bool) (mRes : ℕ → List ℕ)
    (sampleSecret sampleKeyNoise sampleEphemeral sampleEncNoise : ℕ → ProbComp (List ℕ))
    (κ : ℕ) (sampleWord : List Bool) : ProbComp (List Bool) := do
  let sks ← OracleComp.replicate (N κ) (sampleSecret κ)
  let errs ← OracleComp.replicate (N κ) (sampleKeyNoise κ)
  let r ← sampleEphemeral κ
  let e1 ← sampleEncNoise κ
  let e2 ← sampleEncNoise κ
  pure (keyHopAssemble (N κ) (n κ) (q κ) (firstHonestIdx (N κ) (inC κ)) (inC κ) (mRes κ)
    sampleWord sks errs r e1 e2)

/-- Word-level PPT postprocessor realizing `ctHopKernel`. -/
private noncomputable def ctHopWordProg
    (N n q : ℕ → ℕ) (inC : ℕ → ℕ → Bool) (mRes : ℕ → List ℕ)
    (sampleSecret sampleKeyNoise : ℕ → ProbComp (List ℕ))
    (κ : ℕ) (sampleWord : List Bool) : ProbComp (List Bool) := do
  let sks ← OracleComp.replicate (N κ) (sampleSecret κ)
  let errs ← OracleComp.replicate (N κ) (sampleKeyNoise κ)
  pure (ctHopAssemble (N κ) (n κ) (q κ) (firstHonestIdx (N κ) (inC κ)) (inC κ) (mRes κ)
    sampleWord sks errs)

/-- `firstHonestIdx` is computable in polynomial time when `N` and `inC` are. -/
private theorem computableInPolyTime_firstHonestIdx {N : ℕ → ℕ} {inC : ℕ → ℕ → Bool}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hinC : ComputableInPolyTime (fun p : ℕ × ℕ => inC p.1 p.2)
      (encPair encUnary encUnary) encBool) :
    ComputableInPolyTime (fun κ => firstHonestIdx (N κ) (inC κ)) encUnary encUnary := by
  unfold firstHonestIdx
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun κ i => !inC κ i) (ComputableInPolyTime.range.comp hN)
    (computableInPolyTime_not hinC)
  exact ComputableInPolyTime.listHeadDWithInput hfilt (ComputableInPolyTime.const 0)

/-- `keyHopWordProg` is a uniform strict-PPT postprocessor (`IsPPT encBits`). -/
private theorem isPPT_keyHopWordProg
    {N n q : ℕ → ℕ} {inC : ℕ → ℕ → Bool} {mRes : ℕ → List ℕ}
    {sampleSecret sampleKeyNoise sampleEphemeral sampleEncNoise : ℕ → ProbComp (List ℕ)}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hinC : ComputableInPolyTime (fun p : ℕ × ℕ => inC p.1 p.2)
      (encPair encUnary encUnary) encBool)
    (hmRes : ComputableInPolyTime mRes encUnary (encList encNat))
    (hsSk : IsPPTOn encUnary (encList encNat) sampleSecret)
    (hsKey : IsPPTOn encUnary (encList encNat) sampleKeyNoise)
    (hsEph : IsPPTOn encUnary (encList encNat) sampleEphemeral)
    (hsEnc : IsPPTOn encUnary (encList encNat) sampleEncNoise) :
    IsPPT encBits (keyHopWordProg N n q inC mRes sampleSecret sampleKeyNoise sampleEphemeral
      sampleEncNoise) := by
  change IsPPTOn (encPair encUnary encBits) encBits
    (fun p : ℕ × List Bool => keyHopWordProg N n q inC mRes sampleSecret sampleKeyNoise
      sampleEphemeral sampleEncNoise p.1 p.2)
  unfold keyHopWordProg
  have hHon := computableInPolyTime_firstHonestIdx hN hinC
  let e0 : (ℕ × List Bool) ↪ List Bool := encPair encUnary encBits
  let e1 : ((ℕ × List Bool) × List (List ℕ)) ↪ List Bool := encPair e0 encPolyVecResidues
  let e2 : (((ℕ × List Bool) × List (List ℕ)) × List (List ℕ)) ↪ List Bool :=
    encPair e1 encPolyVecResidues
  let e3 : ((((ℕ × List Bool) × List (List ℕ)) × List (List ℕ)) × List ℕ) ↪ List Bool :=
    encPair e2 (encList encNat)
  let e4 : (((((ℕ × List Bool) × List (List ℕ)) × List (List ℕ)) × List ℕ) × List ℕ) ↪
      List Bool := encPair e3 (encList encNat)
  let e5 : ((((((ℕ × List Bool) × List (List ℕ)) × List (List ℕ)) × List ℕ) × List ℕ) ×
      List ℕ) ↪ List Bool := encPair e4 (encList encNat)
  have hSkRep : IsPPTOn e0 encPolyVecResidues
      (fun p => OracleComp.replicate (N p.1) (sampleSecret p.1)) :=
    (hsSk.preprocess (ComputableInPolyTime.fst encUnary encBits)).replicate
      (hN.comp (ComputableInPolyTime.fst encUnary encBits))
  have hErrRep : IsPPTOn e1 encPolyVecResidues
      (fun p => OracleComp.replicate (N p.1.1) (sampleKeyNoise p.1.1)) :=
    (hsKey.preprocess ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst e0 encPolyVecResidues))).replicate
      (hN.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst e0 encPolyVecResidues)))
  have hR : IsPPTOn e2 (encList encNat) (fun p => sampleEphemeral p.1.1.1) :=
    hsEph.preprocess ((ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst e0 encPolyVecResidues).comp
        (ComputableInPolyTime.fst e1 encPolyVecResidues)))
  have hE1 : IsPPTOn e3 (encList encNat) (fun p => sampleEncNoise p.1.1.1.1) :=
    hsEnc.preprocess ((ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst e0 encPolyVecResidues).comp
        ((ComputableInPolyTime.fst e1 encPolyVecResidues).comp
          (ComputableInPolyTime.fst e2 (encList encNat)))))
  have hE2 : IsPPTOn e4 (encList encNat) (fun p => sampleEncNoise p.1.1.1.1.1) :=
    hsEnc.preprocess ((ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst e0 encPolyVecResidues).comp
        ((ComputableInPolyTime.fst e1 encPolyVecResidues).comp
          ((ComputableInPolyTime.fst e2 (encList encNat)).comp
            (ComputableInPolyTime.fst e3 (encList encNat))))))
  have hκ5 : ComputableInPolyTime (fun p : (((((ℕ × List Bool) × List (List ℕ)) ×
        List (List ℕ)) × List ℕ) × List ℕ) × List ℕ => p.1.1.1.1.1.1) e5 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst e0 encPolyVecResidues).comp
        ((ComputableInPolyTime.fst e1 encPolyVecResidues).comp
          ((ComputableInPolyTime.fst e2 (encList encNat)).comp
            ((ComputableInPolyTime.fst e3 (encList encNat)).comp
              (ComputableInPolyTime.fst e4 (encList encNat))))))
  have hsw5 : ComputableInPolyTime (fun p : (((((ℕ × List Bool) × List (List ℕ)) ×
        List (List ℕ)) × List ℕ) × List ℕ) × List ℕ => p.1.1.1.1.1.2) e5 encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      ((ComputableInPolyTime.fst e0 encPolyVecResidues).comp
        ((ComputableInPolyTime.fst e1 encPolyVecResidues).comp
          ((ComputableInPolyTime.fst e2 (encList encNat)).comp
            ((ComputableInPolyTime.fst e3 (encList encNat)).comp
              (ComputableInPolyTime.fst e4 (encList encNat))))))
  have hsks5 : ComputableInPolyTime (fun p : (((((ℕ × List Bool) × List (List ℕ)) ×
        List (List ℕ)) × List ℕ) × List ℕ) × List ℕ => p.1.1.1.1.2) e5 encPolyVecResidues :=
    (ComputableInPolyTime.snd e0 encPolyVecResidues).comp
      ((ComputableInPolyTime.fst e1 encPolyVecResidues).comp
        ((ComputableInPolyTime.fst e2 (encList encNat)).comp
          ((ComputableInPolyTime.fst e3 (encList encNat)).comp
            (ComputableInPolyTime.fst e4 (encList encNat)))))
  have herrs5 : ComputableInPolyTime (fun p : (((((ℕ × List Bool) × List (List ℕ)) ×
        List (List ℕ)) × List ℕ) × List ℕ) × List ℕ => p.1.1.1.2) e5 encPolyVecResidues :=
    (ComputableInPolyTime.snd e1 encPolyVecResidues).comp
      ((ComputableInPolyTime.fst e2 (encList encNat)).comp
        ((ComputableInPolyTime.fst e3 (encList encNat)).comp
          (ComputableInPolyTime.fst e4 (encList encNat))))
  have hr5 : ComputableInPolyTime (fun p : (((((ℕ × List Bool) × List (List ℕ)) ×
        List (List ℕ)) × List ℕ) × List ℕ) × List ℕ => p.1.1.2) e5 (encList encNat) :=
    (ComputableInPolyTime.snd e2 (encList encNat)).comp
      ((ComputableInPolyTime.fst e3 (encList encNat)).comp
        (ComputableInPolyTime.fst e4 (encList encNat)))
  have he15 : ComputableInPolyTime (fun p : (((((ℕ × List Bool) × List (List ℕ)) ×
        List (List ℕ)) × List ℕ) × List ℕ) × List ℕ => p.1.2) e5 (encList encNat) :=
    (ComputableInPolyTime.snd e3 (encList encNat)).comp
      (ComputableInPolyTime.fst e4 (encList encNat))
  have he25 : ComputableInPolyTime (fun p : (((((ℕ × List Bool) × List (List ℕ)) ×
        List (List ℕ)) × List ℕ) × List ℕ) × List ℕ => p.2) e5 (encList encNat) :=
    ComputableInPolyTime.snd e4 (encList encNat)
  have hinC5 : ComputableInPolyTime
      (fun p : ((((((ℕ × List Bool) × List (List ℕ)) × List (List ℕ)) × List ℕ) × List ℕ) ×
        List ℕ) × ℕ => inC p.1.1.1.1.1.1.1 p.2) (encPair e5 encUnary) encBool :=
    hinC.comp ((hκ5.comp (ComputableInPolyTime.fst e5 encUnary)).prod
      (ComputableInPolyTime.snd e5 encUnary))
  have hasm := computableInPolyTime_keyHopAssemble
    (inC := fun p => inC p.1.1.1.1.1.1)
    (hN.comp hκ5) (hn.comp hκ5) (hq.comp hκ5) (hHon.comp hκ5) hinC5 (hmRes.comp hκ5)
    hsw5 hsks5 herrs5 hr5 he15 he25
  exact hSkRep.bind_with (hErrRep.bind_with (hR.bind_with (hE1.bind_with
    (hE2.bind_with hasm.isPPTOn))))

/-- `ctHopWordProg` is a uniform strict-PPT postprocessor (`IsPPT encBits`). -/
private theorem isPPT_ctHopWordProg
    {N n q : ℕ → ℕ} {inC : ℕ → ℕ → Bool} {mRes : ℕ → List ℕ}
    {sampleSecret sampleKeyNoise : ℕ → ProbComp (List ℕ)}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hinC : ComputableInPolyTime (fun p : ℕ × ℕ => inC p.1 p.2)
      (encPair encUnary encUnary) encBool)
    (hmRes : ComputableInPolyTime mRes encUnary (encList encNat))
    (hsSk : IsPPTOn encUnary (encList encNat) sampleSecret)
    (hsKey : IsPPTOn encUnary (encList encNat) sampleKeyNoise) :
    IsPPT encBits (ctHopWordProg N n q inC mRes sampleSecret sampleKeyNoise) := by
  change IsPPTOn (encPair encUnary encBits) encBits
    (fun p : ℕ × List Bool => ctHopWordProg N n q inC mRes sampleSecret sampleKeyNoise p.1 p.2)
  unfold ctHopWordProg
  have hHon := computableInPolyTime_firstHonestIdx hN hinC
  let e0 : (ℕ × List Bool) ↪ List Bool := encPair encUnary encBits
  let e1 : ((ℕ × List Bool) × List (List ℕ)) ↪ List Bool := encPair e0 encPolyVecResidues
  let e2 : (((ℕ × List Bool) × List (List ℕ)) × List (List ℕ)) ↪ List Bool :=
    encPair e1 encPolyVecResidues
  have hSkRep : IsPPTOn e0 encPolyVecResidues
      (fun p => OracleComp.replicate (N p.1) (sampleSecret p.1)) :=
    (hsSk.preprocess (ComputableInPolyTime.fst encUnary encBits)).replicate
      (hN.comp (ComputableInPolyTime.fst encUnary encBits))
  have hErrRep : IsPPTOn e1 encPolyVecResidues
      (fun p => OracleComp.replicate (N p.1.1) (sampleKeyNoise p.1.1)) :=
    (hsKey.preprocess ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst e0 encPolyVecResidues))).replicate
      (hN.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst e0 encPolyVecResidues)))
  have hκ2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List (List ℕ)) × List (List ℕ) =>
        p.1.1.1) e2 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst e0 encPolyVecResidues).comp
        (ComputableInPolyTime.fst e1 encPolyVecResidues))
  have hsw2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List (List ℕ)) × List (List ℕ) =>
        p.1.1.2) e2 encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      ((ComputableInPolyTime.fst e0 encPolyVecResidues).comp
        (ComputableInPolyTime.fst e1 encPolyVecResidues))
  have hsks2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List (List ℕ)) × List (List ℕ) =>
        p.1.2) e2 encPolyVecResidues :=
    (ComputableInPolyTime.snd e0 encPolyVecResidues).comp
      (ComputableInPolyTime.fst e1 encPolyVecResidues)
  have herrs2 : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List (List ℕ)) × List (List ℕ) =>
        p.2) e2 encPolyVecResidues :=
    ComputableInPolyTime.snd e1 encPolyVecResidues
  have hinC2 : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List (List ℕ)) × List (List ℕ)) × ℕ => inC p.1.1.1.1 p.2)
      (encPair e2 encUnary) encBool :=
    hinC.comp ((hκ2.comp (ComputableInPolyTime.fst e2 encUnary)).prod
      (ComputableInPolyTime.snd e2 encUnary))
  have hasm := computableInPolyTime_ctHopAssemble
    (inC := fun p => inC p.1.1.1)
    (hN.comp hκ2) (hn.comp hκ2) (hq.comp hκ2) (hHon.comp hκ2) hinC2 (hmRes.comp hκ2)
    hsw2 hsks2 herrs2
  exact hSkRep.bind_with (hErrRep.bind_with hasm.isPPTOn)

/-- Law of `OracleComp.replicate N prog` when `ProbComp.eval prog = law.map f` on a finite type. -/
private theorem eval_replicate_eq_pi_map {α : Type} [Finite α] {β : Type}
    (N : ℕ) (law : PMF α) (f : α → β) (prog : ProbComp β)
    (hprog : ProbComp.eval prog = law.map f) :
    ProbComp.eval (OracleComp.replicate N prog) =
      (PMF.pi (fun _ : Fin N => law)).map (fun g => List.ofFn fun i => f (g i)) := by
  induction N with
  | zero =>
    simp only [OracleComp.replicate_zero, ProbComp.eval_pure]
    ext l
    rw [PMF.map_apply, tsum_eq_single (Fin.elim0)]
    · have h0 : (PMF.pi (fun _ : Fin 0 => law)) Fin.elim0 = 1 := by simp [PMF.pi_apply]
      simp [h0]
    · intro g hg
      exact absurd (funext fun i => i.elim0) hg
  | succ k ih =>
    rw [OracleComp.replicate_succ, ProbComp.eval_bind, hprog]
    simp_rw [ProbComp.eval_map, ih]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    have hsplit : PMF.pi (fun _ : Fin (k + 1) => law) =
        law.bind (fun a => (PMF.pi (fun _ : Fin k => law)).map (fun g => Fin.cons a g)) := by
      ext v
      rw [PMF.pi_apply, Fin.prod_univ_succ, PMF.bind_apply, tsum_eq_single (v 0)]
      · congr 1
        rw [PMF.map_apply, tsum_eq_single (fun i : Fin k => v i.succ)]
        · have hv : v = Fin.cons (v 0) (fun i : Fin k => v i.succ) := (Fin.cons_self_tail v).symm
          simp [← hv, PMF.pi_apply]
        · intro g hg
          have hne : v ≠ Fin.cons (v 0) g := fun heq =>
            hg (funext fun i => by simpa using congrFun heq i.succ).symm
          simp [hne]
      · intro a ha
        have hzero : ((PMF.pi (fun _ : Fin k => law)).map (fun g => Fin.cons a g)) v = 0 := by
          rw [PMF.map_apply]
          have hne : ∀ g, v ≠ Fin.cons a g := fun g heq => by
            have h0 : v 0 = a := by simpa using congrFun heq 0
            exact ha h0.symm
          simp [hne]
        simp [hzero]
    rw [hsplit, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [PMF.map_comp, Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

end WordReductions

/-! ### Asymptotic Theorem 4.1 (, `main.tex:451-453`) -/

/-- **Theorem 4.1 — Asymptotic Uniform Strict-PPT Computational Indistinguishability
(, `main.tex:451-453`)**:
For any polynomial-time parameter family `(N, n, q)` with `N(κ) ≥ 1`, any polynomial-time
coalition family `C(κ) ⊆ Fin (N κ)` of at most `N(κ) - 1` colluding clients, any PPT-samplable
key/encryption secret and error distributions, and any two polynomial-time plaintext families
`m₁, m₂`, if Decision Ring-LWE (`DecisionModuleLWEWith` at rank `d = 1`) holds for both the
`1 × 1` key-generation law and the `2 × 1` encryption law, then the encoded passive
`(N - 1)`-collusion views for `MPHE.Enc(cpk, m₁)` and `MPHE.Enc(cpk, m₂)` are computationally
indistinguishable (`ComputationallyIndistinguishable`) against all uniform strict-PPT
adversaries. -/
theorem mphe_collusion_indistinguishable_of_decisionRingLWE
    (N n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (hNpos : ∀ κ, 0 < N κ)
    (C : (κ : ℕ) → Finset (Fin (N κ))) (hC : ∀ κ, (C κ).card ≤ N κ - 1)
    (inC : ℕ → ℕ → Bool) (hinC : ∀ κ (i : Fin (N κ)), i ∈ C κ ↔ inC κ i.val = true)
    (secretLaw keyNoise ephemeralLaw encNoise : (κ : ℕ) → PMF (CiphertextRing (n κ) (q κ)))
    (sampleSecret sampleKeyNoise sampleEphemeral sampleEncNoise : ℕ → ProbComp (List ℕ))
    (hLawSk : ∀ κ, ProbComp.eval (sampleSecret κ) =
      (secretLaw κ).map fun x => polyResidues x.coeffs)
    (hLawKey : ∀ κ, ProbComp.eval (sampleKeyNoise κ) =
      (keyNoise κ).map fun x => polyResidues x.coeffs)
    (hLawEph : ∀ κ, ProbComp.eval (sampleEphemeral κ) =
      (ephemeralLaw κ).map fun x => polyResidues x.coeffs)
    (hLawEnc : ∀ κ, ProbComp.eval (sampleEncNoise κ) =
      (encNoise κ).map fun x => polyResidues x.coeffs)
    (m1 m2 : (κ : ℕ) → CiphertextRing (n κ) (q κ))
    (hNpoly : ComputableInPolyTime N encUnary encUnary)
    (hnpoly : ComputableInPolyTime n encUnary encUnary)
    (hqpoly : ComputableInPolyTime q encUnary encNat)
    (hinCpoly : ComputableInPolyTime (fun p : ℕ × ℕ => inC p.1 p.2)
      (encPair encUnary encUnary) encBool)
    (hm1poly : ComputableInPolyTime (fun κ => polyResidues (m1 κ).coeffs) encUnary (encList encNat))
    (hm2poly : ComputableInPolyTime (fun κ => polyResidues (m2 κ).coeffs) encUnary (encList encNat))
    (hsSk : IsPPTOn encUnary (encList encNat) sampleSecret)
    (hsKey : IsPPTOn encUnary (encList encNat) sampleKeyNoise)
    (hsEph : IsPPTOn encUnary (encList encNat) sampleEphemeral)
    (hsEnc : IsPPTOn encUnary (encList encNat) sampleEncNoise)
    (hRLWEKey : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) n q
      (fun κ => ringLWESecretLaw (secretLaw κ)) (fun κ => ringLWEErrorLaw1 (keyNoise κ)))
    (hRLWECt : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) n q
      (fun κ => ringLWESecretLaw (ephemeralLaw κ)) (fun κ => ringLWEErrorLaw2 (encNoise κ))) :
    ComputationallyIndistinguishable
      (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m1)
      (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m2) := by
  have hHon : ∀ κ, ∃ hlt : firstHonestIdx (N κ) (inC κ) < N κ,
      (⟨firstHonestIdx (N κ) (inC κ), hlt⟩ : Fin (N κ)) ∉ C κ :=
    fun κ => firstHonestIdx_spec (hNpos κ) (C κ) (hC κ) (inC κ) (hinC κ)
  let hon (κ : ℕ) : Fin (N κ) := ⟨firstHonestIdx (N κ) (inC κ), (hHon κ).1⟩
  have hhonNotMem : ∀ κ, hon κ ∉ C κ := fun κ => (hHon κ).2
  let idealEnsemble : ℕ → PMF (List Bool) := fun κ =>
    (idealUniformView (C κ) (hon κ) (secretLaw κ) (keyNoise κ)).map (encodeCollusionView (inC κ))
  -- Prove each message's real ensemble is computationally indistinguishable from `idealEnsemble`.
  have hToIdeal : ∀ (m : (κ : ℕ) → CiphertextRing (n κ) (q κ)),
      ComputableInPolyTime (fun κ => polyResidues (m κ).coeffs) encUnary (encList encNat) →
      ComputationallyIndistinguishable
        (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m)
        idealEnsemble := by
    intro m hmpoly
    let mRes : ℕ → List ℕ := fun κ => polyResidues (m κ).coeffs
    let hybrid1Ensemble : ℕ → PMF (List Bool) := fun κ =>
      (hybrid1View (C κ) (hon κ) (secretLaw κ) (keyNoise κ) (ephemeralLaw κ) (encNoise κ)
        (m κ)).map (encodeCollusionView (inC κ))
    have hKeyProgEval (κ : ℕ)
        (p : Matrix (Fin 1) (Fin 1) (Fin (n κ) → ZMod (q κ)) × (Fin 1 → Fin (n κ) → ZMod (q κ))) :
        ProbComp.eval (keyHopWordProg N n q inC mRes sampleSecret sampleKeyNoise
          sampleEphemeral sampleEncNoise κ (ModuleLWE.encodeSample p)) =
          (keyHopKernel (C κ) (hon κ) (secretLaw κ) (keyNoise κ) (ephemeralLaw κ) (encNoise κ)
            (m κ) p).map (encodeCollusionView (inC κ)) := by
      rcases p with ⟨A, bVec⟩
      unfold keyHopWordProg
      rw [map_keyHopKernel]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      rw [eval_replicate_eq_pi_map (N κ) (secretLaw κ) (fun x => polyResidues x.coeffs)
        (sampleSecret κ) (hLawSk κ),
        eval_replicate_eq_pi_map (N κ) (keyNoise κ) (fun x => polyResidues x.coeffs)
        (sampleKeyNoise κ) (hLawKey κ),
        hLawEph κ, hLawEnc κ]
      simp only [PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun sks => ?_)
      refine congrArg _ (funext fun errs => ?_)
      refine congrArg _ (funext fun r => ?_)
      refine congrArg _ (funext fun e1 => ?_)
      refine congrArg _ (funext fun e2 => ?_)
      exact congrArg PMF.pure (keyHopAssemble_encodeSample (C κ) (inC κ) (hinC κ) (hon κ)
        (m κ) A bVec sks errs r e1 e2)
    have hCtProgEval (κ : ℕ)
        (p : Matrix (Fin 2) (Fin 1) (Fin (n κ) → ZMod (q κ)) × (Fin 2 → Fin (n κ) → ZMod (q κ))) :
        ProbComp.eval (ctHopWordProg N n q inC mRes sampleSecret sampleKeyNoise κ
          (ModuleLWE.encodeSample p)) =
          (ctHopKernel (C κ) (hon κ) (secretLaw κ) (keyNoise κ) (m κ) p).map
            (encodeCollusionView (inC κ)) := by
      rcases p with ⟨M, w⟩
      unfold ctHopWordProg
      rw [map_ctHopKernel]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      rw [eval_replicate_eq_pi_map (N κ) (secretLaw κ) (fun x => polyResidues x.coeffs)
        (sampleSecret κ) (hLawSk κ),
        eval_replicate_eq_pi_map (N κ) (keyNoise κ) (fun x => polyResidues x.coeffs)
        (sampleKeyNoise κ) (hLawKey κ)]
      simp only [PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun sks => ?_)
      refine congrArg _ (funext fun errs => ?_)
      exact congrArg PMF.pure (ctHopAssemble_encodeSample (C κ) (inC κ) (hinC κ) (hon κ)
        (m κ) M w sks errs)
    -- Hop 1: `collusionEncEnsemble m ≈ hybrid1Ensemble` via `DecisionModuleLWEWith` (1 × 1).
    have hHop1 : ComputationallyIndistinguishable
        (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m)
        hybrid1Ensemble := by
      have hInd := (hRLWEKey.encoded).bind
        (isPPT_keyHopWordProg hNpoly hnpoly hqpoly hinCpoly hmpoly hsSk hsKey hsEph hsEnc)
      have hEqReal :
          (fun κ => (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) n q
            (fun κ => ringLWESecretLaw (secretLaw κ)) (fun κ => ringLWEErrorLaw1 (keyNoise κ))
            κ).bind fun word => ProbComp.eval (keyHopWordProg N n q inC mRes sampleSecret
              sampleKeyNoise sampleEphemeral sampleEncNoise κ word)) =
          collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m := by
        funext κ
        rw [ModuleLWE.realEnsemble, PMF.bind_map]
        simp only [Function.comp_def, hKeyProgEval κ, ← PMF.map_bind,
          ← collusionEncView_eq_keyHop (C κ) (hhonNotMem κ)]
        rfl
      have hEqHyb :
          (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) n q κ).bind fun word =>
            ProbComp.eval (keyHopWordProg N n q inC mRes sampleSecret sampleKeyNoise
              sampleEphemeral sampleEncNoise κ word)) =
          hybrid1Ensemble := by
        funext κ
        rw [ModuleLWE.uniformEnsemble, PMF.bind_map]
        simp only [Function.comp_def, hKeyProgEval κ, ← PMF.map_bind,
          ← hybrid1View_eq_uniform_bind]
        rfl
      rwa [hEqReal, hEqHyb] at hInd
    -- Hop 2: `hybrid1Ensemble ≈ idealEnsemble` via `DecisionModuleLWEWith` (2 × 1).
    have hHop2 : ComputationallyIndistinguishable hybrid1Ensemble idealEnsemble := by
      have hInd := (hRLWECt.encoded).bind
        (isPPT_ctHopWordProg hNpoly hnpoly hqpoly hinCpoly hmpoly hsSk hsKey)
      have hEqHyb :
          (fun κ => (ModuleLWE.realEnsemble (fun _ => 2) (fun _ => 1) n q
            (fun κ => ringLWESecretLaw (ephemeralLaw κ)) (fun κ => ringLWEErrorLaw2 (encNoise κ))
            κ).bind fun word => ProbComp.eval (ctHopWordProg N n q inC mRes sampleSecret
              sampleKeyNoise κ word)) =
          hybrid1Ensemble := by
        funext κ
        rw [ModuleLWE.realEnsemble, PMF.bind_map]
        simp only [Function.comp_def, hCtProgEval κ, ← PMF.map_bind, ← hybrid1View_eq_ctHop]
        rfl
      have hEqIdeal :
          (fun κ => (ModuleLWE.uniformEnsemble (fun _ => 2) (fun _ => 1) n q κ).bind fun word =>
            ProbComp.eval (ctHopWordProg N n q inC mRes sampleSecret sampleKeyNoise κ word)) =
          idealEnsemble := by
        funext κ
        rw [ModuleLWE.uniformEnsemble, PMF.bind_map]
        simp only [Function.comp_def, hCtProgEval κ, ← PMF.map_bind,
          idealUniformView_eq_ctHop_uniform]
        rfl
      rwa [hEqHyb, hEqIdeal] at hInd
    exact hHop1.trans hHop2
  exact (hToIdeal m1 hm1poly).trans (hToIdeal m2 hm2poly).symm

/-- **Theorem 4.1 — Negligible Guessing Advantage over `1/2` Chance (,
`main.tex:451-453`)**: under the same hypotheses as
`mphe_collusion_indistinguishable_of_decisionRingLWE`, every uniform strict-PPT adversary `A`
corrupting up to `N - 1` clients has negligible guessing advantage `|Pr[win] - 1/2|` in
distinguishing `MPHE.Enc(cpk, m₁)` and `MPHE.Enc(cpk, m₂)`. -/
theorem mphe_collusion_guessingAdvantage_negligible
    (N n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (hNpos : ∀ κ, 0 < N κ)
    (C : (κ : ℕ) → Finset (Fin (N κ))) (hC : ∀ κ, (C κ).card ≤ N κ - 1)
    (inC : ℕ → ℕ → Bool) (hinC : ∀ κ (i : Fin (N κ)), i ∈ C κ ↔ inC κ i.val = true)
    (secretLaw keyNoise ephemeralLaw encNoise : (κ : ℕ) → PMF (CiphertextRing (n κ) (q κ)))
    (sampleSecret sampleKeyNoise sampleEphemeral sampleEncNoise : ℕ → ProbComp (List ℕ))
    (hLawSk : ∀ κ, ProbComp.eval (sampleSecret κ) =
      (secretLaw κ).map fun x => polyResidues x.coeffs)
    (hLawKey : ∀ κ, ProbComp.eval (sampleKeyNoise κ) =
      (keyNoise κ).map fun x => polyResidues x.coeffs)
    (hLawEph : ∀ κ, ProbComp.eval (sampleEphemeral κ) =
      (ephemeralLaw κ).map fun x => polyResidues x.coeffs)
    (hLawEnc : ∀ κ, ProbComp.eval (sampleEncNoise κ) =
      (encNoise κ).map fun x => polyResidues x.coeffs)
    (m1 m2 : (κ : ℕ) → CiphertextRing (n κ) (q κ))
    (hNpoly : ComputableInPolyTime N encUnary encUnary)
    (hnpoly : ComputableInPolyTime n encUnary encUnary)
    (hqpoly : ComputableInPolyTime q encUnary encNat)
    (hinCpoly : ComputableInPolyTime (fun p : ℕ × ℕ => inC p.1 p.2)
      (encPair encUnary encUnary) encBool)
    (hm1poly : ComputableInPolyTime (fun κ => polyResidues (m1 κ).coeffs) encUnary (encList encNat))
    (hm2poly : ComputableInPolyTime (fun κ => polyResidues (m2 κ).coeffs) encUnary (encList encNat))
    (hsSk : IsPPTOn encUnary (encList encNat) sampleSecret)
    (hsKey : IsPPTOn encUnary (encList encNat) sampleKeyNoise)
    (hsEph : IsPPTOn encUnary (encList encNat) sampleEphemeral)
    (hsEnc : IsPPTOn encUnary (encList encNat) sampleEncNoise)
    (hRLWEKey : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) n q
      (fun κ => ringLWESecretLaw (secretLaw κ)) (fun κ => ringLWEErrorLaw1 (keyNoise κ)))
    (hRLWECt : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) n q
      (fun κ => ringLWESecretLaw (ephemeralLaw κ)) (fun κ => ringLWEErrorLaw2 (encNoise κ)))
    (A : Cslib.Crypto.Distinguisher) (hA : IsPPT encBool A) :
    Negligible (fun κ => Game.guessingAdvantage
      (collusionEnsembleHiddenBitGame
        (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m1)
        (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m2) A κ)) := by
  have hInd := mphe_collusion_indistinguishable_of_decisionRingLWE N n q hNpos C hC inC hinC
    secretLaw keyNoise ephemeralLaw encNoise sampleSecret sampleKeyNoise sampleEphemeral
    sampleEncNoise hLawSk hLawKey hLawEph hLawEnc m1 m2 hNpoly hnpoly hqpoly hinCpoly
    hm1poly hm2poly hsSk hsKey hsEph hsEnc hRLWEKey hRLWECt A hA
  refine negligible_of_le hInd fun κ => ?_
  have hEq : Game.advantage
        (distinguishingGame
          (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m1 κ) (A κ))
        (distinguishingGame
          (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m2 κ) (A κ)) =
      2 * Game.guessingAdvantage
        (collusionEnsembleHiddenBitGame
          (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m1)
          (collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m2) A κ) := by
    simpa only [collusionEnsembleHiddenBitGame, Bool.false_eq_true, ↓reduceIte] using
      Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
        (fun b => distinguishingGame
          (if b then
            collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m2 κ
           else
            collusionEncEnsemble N n q C inC secretLaw keyNoise ephemeralLaw encNoise m1 κ)
          (A κ))
  rw [hEq]
  exact le_mul_of_one_le_left zero_le (by norm_num)

end Papers.arxiv_2405_03775
