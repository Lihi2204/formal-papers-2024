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

public import Papers.arxiv_2401_14076.NativeWordBridge
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.Negligible

/-!
# Ciphertext-Hop Bridge and Asymptotic Theorem 5

Bridges `nativeCtHopReduction` (from `Papers.arxiv_2401_14076.NativeReductions`) to the idealized
Ring-LWE reduction `unscaledCtHopReduction` (from `Papers.arxiv_2401_14076.Security`), and combines
it with `Papers.arxiv_2401_14076.NativeWordBridge` to prove asymptotic Theorem 5 directly from
`WordCPABEAdversary.IsPPT` without taking reduction `IsPPT` as a hypothesis.

## Main results

* `Papers.arxiv_2401_14076.theorem_5_adaptive_semantic_security`: asymptotic Theorem 5 under
  `DecisionRLWE` and `WordCPABEAdversary.IsPPT` (no `IsPPT` hypothesis on the reductions).
* `Papers.arxiv_2401_14076.theorem_5_hypotheses_nonvacuous`: unconditional joint non-vacuity
  witness for every hypothesis of `theorem_5_adaptive_semantic_security`.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal Cslib.Probability.PMF

local instance instNeZeroParamsQ''' (P : ℕ → CPABEParams) (κ : ℕ) : NeZero (P κ).q :=
  (P κ).neZero_q

/-! ### Ideal Ciphertext-Hop Word Game and Bridge to `unscaledCtHopReduction` -/

private noncomputable def idealCtHopWordGame
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (κ : ℕ)
    (C : Matrix (Fin (2 + (P κ).numAttrs)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q))
    (D : Fin (2 + (P κ).numAttrs) → Fin (P κ).n → ZMod (P κ).q) : Game := do
  let n := (P κ).n
  let q := (P κ).q
  let p := (P κ).p
  let U := (P κ).numAttrs
  let qCnt := Q κ
  let pair := ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))
  let cUnpack := decodeMatrixCol (2 + U) n pair.1
  let dRaw := decodeVecChunk (2 + U) n pair.2
  let dScaled := dRaw.map (smulResidues n q p)
  let a' := cUnpack.getD 0 (zerosList n)
  let pk0 := cUnpack.getD 1 (zerosList n)
  let pkAttr := cUnpack.drop 2
  let dPrime := dScaled.getD 0 (zerosList n)
  let dMain := dScaled.getD 1 (zerosList n)
  let dLeaf := dScaled.drop 2
  let aAttr ← (PMF.uniformOfFintype (Fin U → Rq n q)).map
    (fun v => List.ofFn fun i => polyResidues (v i).coeffs)
  let uVec ← (PMF.uniformOfFintype (Fin qCnt → Rq n q)).map
    (fun v => List.ofFn fun i => polyResidues (v i).coeffs)
  let skUVec ← (PMF.uniformOfFintype (Fin qCnt → Rq n q)).map
    (fun v => List.ofFn fun i => polyResidues (v i).coeffs)
  let invAttrVec := computeInvAttrVec p n U aAttr
  let pkWords := encWordPublicKey (a', pk0, pkAttr)
  let p1Out ← ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
    (adv.phase1 κ pkWords)).run [])
  let chWord := p1Out.1.1
  let st := p1Out.1.2
  let log₁ := p1Out.2
  if isWellFormedPreOrder q U chWord.1 && hasDistinctLeavesPreOrder chWord.1 &&
      isLogAdmissibleWords qCnt chWord.1 log₁ then
    let bit ← ProbComp.eval (ProbComp.uniform Bool)
    let tailTape ← (PMF.uniformOfFintype (Fin (tailCountPreOrder chWord.1) → Rq n q)).map
      (fun v => List.ofFn fun i => polyResidues (v i).coeffs)
    let msg := if bit then chWord.2.2 else chWord.2.1
    let cLeaf := computeLeafCiphertexts n q U pkAttr chWord.1 (zerosList n) tailTape dLeaf
    let cPrime := dPrime
    let cMain := addResiduesPad n q dMain msg
    let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
    let p2Out ← ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
      (adv.phase2 κ st ctWords)).run log₁)
    if isLogAdmissibleWords qCnt chWord.1 p2Out.2 then
      PMF.pure (p2Out.1 == bit)
    else
      PMF.pure false
  else
    PMF.pure false

private theorem closeTo_nativeCtHopReduction
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    {tailBound : ℕ → ℕ}
    (htail : ∀ (κ : ℕ) (oracle : Unit × List Bool → StateT (List (ℕ × ℕ)) ProbComp (List Bool))
      (a' pk0 : List ℕ) (pkAttr : List (List ℕ)) (chWord : WordChallenge) (st : List Bool)
      (log₁ : List (ℕ × ℕ)),
      (a'.length = (P κ).n ∧ ∀ z ∈ a', z < (P κ).q) →
      (pk0.length = (P κ).n ∧ ∀ z ∈ pk0, z < (P κ).q) →
      (pkAttr.length = (P κ).numAttrs ∧
        ∀ l ∈ pkAttr, l.length = (P κ).n ∧ ∀ z ∈ l, z < (P κ).q) →
      ((chWord, st), log₁) ∈
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle)
          (adv.phase1 κ (encWordPublicKey (a', pk0, pkAttr)))).run [])).support →
      tailCountPreOrder chWord.1 ≤ tailBound κ)
    (κ : ℕ)
    (C : Matrix (Fin (2 + (P κ).numAttrs)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q))
    (D : Fin (2 + (P κ).numAttrs) → Fin (P κ).n → ZMod (P κ).q) :
    CloseTo
      (idealCtHopWordGame P noiseWordSampler Q adv κ C D)
      (ProbComp.eval (nativeCtHopReduction P noiseWordSampler Q adv κ C D))
      (((((P κ).numAttrs + Q κ + Q κ + tailBound κ) * (P κ).n : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
  rw [nativeCtHopReduction_eq, nativeCtHopWordReduction_eq]
  simp only [ProbComp.eval_bind]
  unfold idealCtHopWordGame
  dsimp only
  let n := (P κ).n
  let q := (P κ).q
  let p := (P κ).p
  let U := (P κ).numAttrs
  let qCnt := Q κ
  let pair := ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))
  let cUnpack := decodeMatrixCol (2 + U) n pair.1
  let a' := cUnpack.getD 0 (zerosList n)
  let pk0 := cUnpack.getD 1 (zerosList n)
  let pkAttr := cUnpack.drop 2
  have hcDec : cUnpack = List.ofFn fun j : Fin (2 + U) => polyResidues (C j 0) := by
    simp only [cUnpack, pair, decode_encodeSample]
    exact decodeMatrixCol_encodeMatrix C
  have ha'_lt : a'.length = n ∧ ∀ z ∈ a', z < q := by
    change (cUnpack.getD 0 (zerosList n)).length = n ∧ ∀ z ∈ cUnpack.getD 0 (zerosList n), z < q
    rw [hcDec]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show 0 < 2 + U by omega,
      ↓reduceDIte, Option.getD_some]
    exact mem_polyResidues_lt (P κ).hq.pos _
  have hpk0_lt : pk0.length = n ∧ ∀ z ∈ pk0, z < q := by
    change (cUnpack.getD 1 (zerosList n)).length = n ∧ ∀ z ∈ cUnpack.getD 1 (zerosList n), z < q
    rw [hcDec]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show 1 < 2 + U by omega,
      ↓reduceDIte, Option.getD_some]
    exact mem_polyResidues_lt (P κ).hq.pos _
  have hpkAttr_lt : pkAttr.length = U ∧ ∀ l ∈ pkAttr, l.length = n ∧ ∀ z ∈ l, z < q := by
    change (cUnpack.drop 2).length = U ∧ ∀ l ∈ cUnpack.drop 2, l.length = n ∧ ∀ z ∈ l, z < q
    rw [hcDec, list_drop_ofFn_add]
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    exact mem_polyResidues_lt (P κ).hq.pos _
  refine CloseTo.mono
    (ε := (((U * n : ℕ) : ℝ≥0∞) / 2 ^ κ +
      (((qCnt * n : ℕ) : ℝ≥0∞) / 2 ^ κ +
        (((qCnt * n : ℕ) : ℝ≥0∞) / 2 ^ κ +
          (((tailBound κ * n : ℕ) : ℝ≥0∞) / 2 ^ κ + 0))))) ?_ ?_
  · refine CloseTo.bind (closeTo_samplePolyListMod n q κ U) fun aAttr _ => ?_
    refine CloseTo.bind (closeTo_samplePolyListMod n q κ qCnt) fun uVec _ => ?_
    refine CloseTo.bind (closeTo_samplePolyListMod n q κ qCnt) fun skUVec _ => ?_
    refine CloseTo.bind_right _ fun ⟨⟨chWord, st⟩, log₁⟩ hp1supp => ?_
    split_ifs with hadm
    · simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
      refine CloseTo.bind_right _ fun bit _ => ?_
      change ((chWord, st), log₁) ∈
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (keyGenWordOracle n q p U qCnt κ noiseWordSampler
              (computeInvAttrVec p n U aAttr) uVec skUVec))
          (adv.phase1 κ (encWordPublicKey (a', pk0, pkAttr)))).run [])).support at hp1supp
      have htb := htail κ _ a' pk0 pkAttr chWord st log₁ ha'_lt hpk0_lt hpkAttr_lt hp1supp
      have hlistStep : CloseTo
          ((PMF.uniformOfFintype (Fin (tailCountPreOrder chWord.1) → Rq n q)).map
            (fun v => List.ofFn fun i => polyResidues (v i).coeffs))
          (ProbComp.eval (samplePolyListMod (sampleBitWidth q κ) n q
            (tailCountPreOrder chWord.1)))
          (((tailBound κ * n : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
        refine (closeTo_samplePolyListMod n q κ (tailCountPreOrder chWord.1)).mono ?_
        gcongr
      refine CloseTo.bind hlistStep fun tailTape _ => ?_
      refine CloseTo.bind_right _ fun p2Out _ => ?_
      split_ifs
      · simp only [ProbComp.eval_pure]; exact CloseTo.refl _
      · simp only [ProbComp.eval_pure]; exact CloseTo.refl _
    · simp only [ProbComp.eval_pure]
      exact (CloseTo.refl _).mono zero_le
  · simp only [add_zero, ← ENNReal.add_div, ← Nat.cast_add]
    gcongr
    dsimp only [U, qCnt, n]
    ring_nf
    rfl

private theorem idealCtHopWordGame_eq_unscaled
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (κ : ℕ)
    (C : Matrix (Fin (2 + (P κ).numAttrs)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q))
    (D : Fin (2 + (P κ).numAttrs) → Fin (P κ).n → ZMod (P κ).q) :
    idealCtHopWordGame P noiseWordSampler Q adv κ C D =
      ProbComp.eval (unscaledCtHopReduction (P κ)
        ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) (Q κ)
        (isLogAdmissible (P κ)) (adv.toAdaptiveAdversary (P κ) (Q κ) κ) C D) := by
  unfold idealCtHopWordGame
  rw [unscaledCtHopReduction_eq, ctHopReduction_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_map,
    PMF.monad_bind_eq_bind]
  let cUnpack := unpackCtVec (fun j => Negacyclic.ofCoeffs (C j 0))
  let dUnpack := unpackCtVec
    (fun j => Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • D j))
  have hcDec : decodeMatrixCol (2 + (P κ).numAttrs) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))).1 =
      List.ofFn fun j : Fin (2 + (P κ).numAttrs) => polyResidues (C j 0) := by
    rw [decode_encodeSample]
    exact decodeMatrixCol_encodeMatrix C
  have hdDec : (decodeVecChunk (2 + (P κ).numAttrs) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))).2).map
        (smulResidues (P κ).n (P κ).q (P κ).p) =
      List.ofFn fun j : Fin (2 + (P κ).numAttrs) =>
        polyResidues (Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • D j)).coeffs := by
    rw [decode_encodeSample]
    exact smul_decodeVecChunk_encodeSample D
  have ha'Eq : (decodeMatrixCol (2 + (P κ).numAttrs) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))).1).getD 0
        (zerosList (P κ).n) =
      polyResidues cUnpack.1.coeffs := by
    rw [hcDec]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show 0 < 2 + (P κ).numAttrs by omega, ↓reduceDIte, Option.getD_some]
    change _ = polyResidues ((unpackCtVec fun j => Negacyclic.ofCoeffs (C j 0)).1).coeffs
    rw [unpackCtVec_eq]
    dsimp only
    have hidx : ctSlotEquiv (P κ).numAttrs (Sum.inl (Sum.inl ())) = ⟨0, by omega⟩ :=
      Fin.ext (ctSlotEquiv_inl_inl_val (P κ).numAttrs)
    rw [hidx]
  have hpk0Eq : (decodeMatrixCol (2 + (P κ).numAttrs) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))).1).getD 1
        (zerosList (P κ).n) =
      polyResidues cUnpack.2.1.coeffs := by
    rw [hcDec]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show 1 < 2 + (P κ).numAttrs by omega, ↓reduceDIte, Option.getD_some]
    change _ = polyResidues ((unpackCtVec fun j => Negacyclic.ofCoeffs (C j 0)).2.1).coeffs
    rw [unpackCtVec_eq]
    dsimp only
    have hidx : ctSlotEquiv (P κ).numAttrs (Sum.inl (Sum.inr ())) = ⟨1, by omega⟩ :=
      Fin.ext (ctSlotEquiv_inl_inr_val (P κ).numAttrs)
    rw [hidx]
  have hpkAttrEq : (decodeMatrixCol (2 + (P κ).numAttrs) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))).1).drop 2 =
      List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (cUnpack.2.2 i).coeffs := by
    rw [hcDec, list_drop_ofFn_add]
    congr 1; funext i
    change _ = polyResidues ((unpackCtVec fun j => Negacyclic.ofCoeffs (C j 0)).2.2 i).coeffs
    rw [unpackCtVec_eq]
    dsimp only
    have hidx : ctSlotEquiv (P κ).numAttrs (Sum.inr i) = ⟨2 + i.val, by omega⟩ :=
      Fin.ext (ctSlotEquiv_inr_val (P κ).numAttrs i)
    rw [hidx]
  have hdPrimeEq : ((decodeVecChunk (2 + (P κ).numAttrs) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))).2).map
        (smulResidues (P κ).n (P κ).q (P κ).p)).getD 0 (zerosList (P κ).n) =
      polyResidues dUnpack.1.coeffs := by
    rw [hdDec]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show 0 < 2 + (P κ).numAttrs by omega, ↓reduceDIte, Option.getD_some]
    change _ = polyResidues ((unpackCtVec fun j =>
      Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • D j)).1).coeffs
    rw [unpackCtVec_eq]
    dsimp only
    have hidx : ctSlotEquiv (P κ).numAttrs (Sum.inl (Sum.inl ())) = ⟨0, by omega⟩ :=
      Fin.ext (ctSlotEquiv_inl_inl_val (P κ).numAttrs)
    rw [hidx]
  have hdMainEq : ((decodeVecChunk (2 + (P κ).numAttrs) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))).2).map
        (smulResidues (P κ).n (P κ).q (P κ).p)).getD 1 (zerosList (P κ).n) =
      polyResidues dUnpack.2.1.coeffs := by
    rw [hdDec]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show 1 < 2 + (P κ).numAttrs by omega, ↓reduceDIte, Option.getD_some]
    change _ = polyResidues ((unpackCtVec fun j =>
      Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • D j)).2.1).coeffs
    rw [unpackCtVec_eq]
    dsimp only
    have hidx : ctSlotEquiv (P κ).numAttrs (Sum.inl (Sum.inr ())) = ⟨1, by omega⟩ :=
      Fin.ext (ctSlotEquiv_inl_inr_val (P κ).numAttrs)
    rw [hidx]
  have hdLeafEq : ((decodeVecChunk (2 + (P κ).numAttrs) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (C, D))).2).map
        (smulResidues (P κ).n (P κ).q (P κ).p)).drop 2 =
      List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (dUnpack.2.2 i).coeffs := by
    rw [hdDec, list_drop_ofFn_add]
    congr 1; funext i
    change _ = polyResidues ((unpackCtVec fun j =>
      Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • D j)).2.2 i).coeffs
    rw [unpackCtVec_eq]
    dsimp only
    have hidx : ctSlotEquiv (P κ).numAttrs (Sum.inr i) = ⟨2 + i.val, by omega⟩ :=
      Fin.ext (ctSlotEquiv_inr_val (P κ).numAttrs i)
    rw [hidx]
  rw [ha'Eq, hpk0Eq, hpkAttrEq, hdPrimeEq, hdMainEq, hdLeafEq]
  refine congrArg _ (funext fun aAttr => ?_)
  dsimp only [Function.comp_apply]
  refine congrArg _ (funext fun uVec => ?_)
  dsimp only [Function.comp_apply]
  refine congrArg _ (funext fun skUVec => ?_)
  dsimp only [Function.comp_apply]
  let pk : PublicKey (P κ).n (P κ).q (P κ).numAttrs :=
    { a' := cUnpack.1, pk0 := cUnpack.2.1, pkAttr := cUnpack.2.2 }
  have hpkWord : encWordPublicKey (polyResidues cUnpack.1.coeffs, polyResidues cUnpack.2.1.coeffs,
      List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (cUnpack.2.2 i).coeffs) =
      encodePublicKey pk := by
    rw [encodePublicKey_eq]
  rw [hpkWord]
  have hp1 := run_keyGenWordOracle_eq (P κ) (Q κ) κ noiseWordSampler aAttr uVec skUVec
    (adv.phase1 κ (encodePublicKey pk)) []
  have hp1_rhs : ProbComp.eval (runWithKeyGen (P κ)
      ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) aAttr uVec skUVec
      (fun _ => ∅) ((adv.toAdaptiveAdversary (P κ) (Q κ) κ).phase1 pk)) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (keyGenWordOracle (P κ).n (P κ).q (P κ).p (P κ).numAttrs (Q κ) κ noiseWordSampler
            (computeInvAttrVec (P κ).p (P κ).n (P κ).numAttrs
              (List.ofFn fun i => polyResidues (aAttr i).coeffs))
            (List.ofFn fun u => polyResidues (uVec u).coeffs)
            (List.ofFn fun u => polyResidues (skUVec u).coeffs)))
        (adv.phase1 κ (encodePublicKey pk))).run [])).map
        (fun p1 => (({
          tree := decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU p1.1.1.1
          msg₀ := coeffsOfResidues (P κ).n (P κ).q p1.1.1.2.1
          msg₁ := coeffsOfResidues (P κ).n (P κ).q p1.1.1.2.2 }, p1.1.2),
          wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) p1.2)) := by
    rw [toAdaptiveAdversary_phase1, runWithKeyGen_eq]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [← wordLogToOracleLog_nil (Q := Q κ) (U := (P κ).numAttrs)]
    exact (congrArg (PMF.map (fun p1 => ((({
      tree := decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU p1.1.1.1
      msg₀ := coeffsOfResidues (P κ).n (P κ).q p1.1.1.2.1
      msg₁ := coeffsOfResidues (P κ).n (P κ).q p1.1.1.2.2 } :
        Challenge (P κ).n (P κ).q (P κ).numAttrs), p1.1.2), p1.2)))
      hp1.symm).trans (PMF.map_comp _ _ _)
  change _ = (ProbComp.eval (runWithKeyGen (P κ)
      ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) aAttr uVec skUVec
      (fun _ => ∅) ((adv.toAdaptiveAdversary (P κ) (Q κ) κ).phase1 pk))).bind
    fun a => ProbComp.eval (if isTreeValid (P κ) a.1.1.tree &&
      isLogAdmissible (P κ) a.1.1.tree a.2 then do
        let bit ← ProbComp.uniform Bool
        let rand ← sampleTreeRandomness a.1.1.tree
        let delta := shareMap a.1.1.tree 0 rand
        let ct : Ciphertext (P κ).n (P κ).q (P κ).numAttrs :=
          { tree := a.1.1.tree
            cLeaf := fun i =>
              if i ∈ a.1.1.tree.leafAttrs then dUnpack.2.2 i + pk.pkAttr i * delta i else 0
            cPrime := dUnpack.1
            cMain := dUnpack.2.1 + (if bit then a.1.1.msg₁ else a.1.1.msg₀) }
        let (guess, log₂) ← runWithKeyGen (P κ)
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) aAttr uVec skUVec a.2
          ((adv.toAdaptiveAdversary (P κ) (Q κ) κ).phase2 a.1.2 ct)
        if isLogAdmissible (P κ) a.1.1.tree log₂ then return guess == bit else return false
      else return false)
  rw [hp1_rhs, PMF.bind_map]
  refine congrArg _ (funext fun ⟨⟨chWord, st⟩, log₁⟩ => ?_)
  dsimp only [Function.comp_apply]
  rw [isTreeValid_decodeTree_eq chWord.1]
  by_cases htree : isWellFormedPreOrder (P κ).q (P κ).numAttrs chWord.1 = true ∧
      hasDistinctLeavesPreOrder chWord.1 = true
  · let T := Classical.choose ((isValidPreOrder_eq_true_iff chWord.1).mp
      (isValidPreOrder_of_isWellFormedPreOrder htree.1))
    have hT : chWord.1 = preOrderOfTree T := Classical.choose_spec
      ((isValidPreOrder_eq_true_iff chWord.1).mp
        (isValidPreOrder_of_isWellFormedPreOrder htree.1))
    have hwT := (isWellFormedPreOrder_iff (P κ).q (P κ).numAttrs (P κ).hU T).mp
      (hT ▸ htree.1)
    have hltT := hwT.2
    have hdT : T.HasDistinctLeaves := (hasDistinctLeavesPreOrder_iff T).mp (hT ▸ htree.2)
    have htreeEq : decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1 =
        toFinTree (P κ).numAttrs (P κ).hU T := by
      simp [decodeTreeFromPreOrder_eq, htree, T]
    have hadm₁ : isLogAdmissibleWords (Q κ) chWord.1 log₁ =
        isLogAdmissible (P κ)
          (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1)
          (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) log₁) := by
      rw [htreeEq, hT]
      exact isLogAdmissibleWords_preOrderOfTree_eq T hltT log₁
    have htf : (isWellFormedPreOrder (P κ).q (P κ).numAttrs chWord.1 &&
        hasDistinctLeavesPreOrder chWord.1) = true := by simp [htree]
    rw [htf, Bool.true_and, hadm₁]
    by_cases hadm1 : isLogAdmissible (P κ)
        (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1)
        (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) log₁) = true
    · simp only [hadm1, Bool.and_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine congrArg _ (funext fun bit => ?_)
      dsimp only [Function.comp_def]
      have hrand_lhs :
          (PMF.uniformOfFintype (Fin (tailCountPreOrder chWord.1) → Rq (P κ).n (P κ).q)).bind
            (fun v =>
              let tailTape := List.ofFn fun i => polyResidues (v i).coeffs
              let msg := if bit then chWord.2.2 else chWord.2.1
              let cLeaf := computeLeafCiphertexts (P κ).n (P κ).q (P κ).numAttrs
                (List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (cUnpack.2.2 i).coeffs)
                chWord.1 (zerosList (P κ).n) tailTape
                (List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (dUnpack.2.2 i).coeffs)
              let cPrime := polyResidues dUnpack.1.coeffs
              let cMain := addResiduesPad (P κ).n (P κ).q
                (polyResidues dUnpack.2.1.coeffs) msg
              let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (keyGenWordOracle (P κ).n (P κ).q (P κ).p (P κ).numAttrs (Q κ) κ
                    noiseWordSampler
                    (computeInvAttrVec (P κ).p (P κ).n (P κ).numAttrs
                      (List.ofFn fun i => polyResidues (aAttr i).coeffs))
                    (List.ofFn fun u => polyResidues (uVec u).coeffs)
                    (List.ofFn fun u => polyResidues (skUVec u).coeffs)))
                (adv.phase2 κ st ctWords)).run log₁)).bind fun p2Out =>
                if isLogAdmissibleWords (Q κ) chWord.1 p2Out.2 then PMF.pure (p2Out.1 == bit)
                else PMF.pure false) =
          ((ProbComp.eval (sampleTreeRandomness (n := (P κ).n) (q := (P κ).q) T)).map
              (fun rand (i : Fin (P κ).numAttrs) => shareMap T 0 rand i.val)).bind
            (fun sharesFin =>
              let msg := if bit then chWord.2.2 else chWord.2.1
              let cLeaf := List.ofFn fun i : Fin (P κ).numAttrs => polyResidues
                (if i ∈ (toFinTree (P κ).numAttrs (P κ).hU T).leafAttrs then
                  dUnpack.2.2 i + cUnpack.2.2 i * sharesFin i
                else 0).coeffs
              let cPrime := polyResidues dUnpack.1.coeffs
              let cMain := polyResidues
                (dUnpack.2.1 + coeffsOfResidues (P κ).n (P κ).q msg).coeffs
              let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (keyGenWordOracle (P κ).n (P κ).q (P κ).p (P κ).numAttrs (Q κ) κ
                    noiseWordSampler
                    (computeInvAttrVec (P κ).p (P κ).n (P κ).numAttrs
                      (List.ofFn fun i => polyResidues (aAttr i).coeffs))
                    (List.ofFn fun u => polyResidues (uVec u).coeffs)
                    (List.ofFn fun u => polyResidues (skUVec u).coeffs)))
                (adv.phase2 κ st ctWords)).run log₁)).bind fun p2Out =>
                if isLogAdmissibleWords (Q κ) chWord.1 p2Out.2 then PMF.pure (p2Out.1 == bit)
                else PMF.pure false) := by
        have hlenEq : ∀ v : Fin (tailCountPreOrder chWord.1) → Rq (P κ).n (P κ).q,
            tailCountPreOrder (preOrderOfTree T) ≤
              (List.ofFn fun i => polyResidues (v i).coeffs).length := by
          intro v; rw [List.length_ofFn, ← hT]
        have htapeEq : ∀ v : Fin (tailCountPreOrder chWord.1) → Rq (P κ).n (P κ).q,
            ∀ l ∈ (List.ofFn fun i => polyResidues (v i).coeffs),
              l.length = (P κ).n ∧ ∀ x ∈ l, x < (P κ).q := by
          intro v l hl
          simp only [List.mem_ofFn] at hl
          obtain ⟨i, rfl⟩ := hl
          exact mem_polyResidues_lt (P κ).hq.pos _
        have hzero : zerosList (P κ).n = polyResidues (0 : Rq (P κ).n (P κ).q).coeffs := by
          apply List.ext_getElem
          · rw [zerosList_eq]; simp [polyResidues]
          · intro j hj _
            simp only [zerosList_eq, polyResidues, List.getElem_replicate, List.getElem_ofFn,
              Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero]
        rw [← sampleTreeRandomness_eq_buildTreeRand T, PMF.map_comp, PMF.bind_map]
        generalize chWord.1 = w at hT hlenEq htapeEq ⊢
        subst hT
        refine congrArg _ (funext fun v => ?_)
        dsimp only [Function.comp_apply]
        have hcLeaf : computeLeafCiphertexts (P κ).n (P κ).q (P κ).numAttrs
            (List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (cUnpack.2.2 i).coeffs)
            (preOrderOfTree T) (zerosList (P κ).n) (List.ofFn fun i => polyResidues (v i).coeffs)
            (List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (dUnpack.2.2 i).coeffs) =
            List.ofFn fun i : Fin (P κ).numAttrs => polyResidues
              (if i ∈ (toFinTree (P κ).numAttrs (P κ).hU T).leafAttrs then
                dUnpack.2.2 i + cUnpack.2.2 i * shareMap T 0 (buildTreeRand T
                  (List.ofFn fun i => polyResidues (v i).coeffs)) i.val
              else 0).coeffs := by
          rw [hzero]
          have heq := computeLeafCiphertexts_eq_polyResidues (P κ).hU cUnpack.2.2 T hltT hdT 0
            (List.ofFn fun i => polyResidues (v i).coeffs) (hlenEq v) (htapeEq v) dUnpack.2.2
          refine heq.trans ?_
          congr 1; funext i
          congr 1; congr 1
          split_ifs
          · rw [add_comm]
          · rfl
        have hcMain : addResiduesPad (P κ).n (P κ).q (polyResidues dUnpack.2.1.coeffs)
            (if bit then chWord.2.2 else chWord.2.1) =
            polyResidues (dUnpack.2.1 +
              coeffsOfResidues (P κ).n (P κ).q (if bit then chWord.2.2 else chWord.2.1)).coeffs :=
          addResiduesPad_coeffs_of_arbitrary_rhs _ _
        rw [hcLeaf, hcMain]
      rw [hrand_lhs, eval_shareMap_toFinTree (P κ).hU T hltT 0, ← htreeEq, PMF.bind_map]
      refine congrArg _ (funext fun rand => ?_)
      dsimp only [Function.comp_apply]
      set ct : Ciphertext (P κ).n (P κ).q (P κ).numAttrs :=
        { tree := decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1
          cLeaf := fun i =>
            if i ∈ (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1).leafAttrs then
              dUnpack.2.2 i + pk.pkAttr i *
                shareMap (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1) 0 rand i
            else 0
          cPrime := dUnpack.1
          cMain := dUnpack.2.1 +
            (if bit then coeffsOfResidues (P κ).n (P κ).q chWord.2.2
              else coeffsOfResidues (P κ).n (P κ).q chWord.2.1) }
      have hctWord : encWordCiphertext (chWord.1,
          List.ofFn fun i : Fin (P κ).numAttrs => polyResidues
            (if i ∈ (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1).leafAttrs then
              dUnpack.2.2 i + cUnpack.2.2 i *
                shareMap (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1) 0 rand i
            else 0).coeffs,
          polyResidues dUnpack.1.coeffs,
          polyResidues (dUnpack.2.1 +
            coeffsOfResidues (P κ).n (P κ).q
              (if bit then chWord.2.2 else chWord.2.1)).coeffs) =
          encodeCiphertext ct := by
        rw [encodeCiphertext_eq]
        congr 1
        simp only [Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [ct]
          rw [htreeEq, preOrderOfFinTree_toFinTree (P κ).hU T hltT, ← hT]
        · rfl
        · rfl
        · cases bit <;> rfl
      rw [hctWord]
      have hp2 := run_keyGenWordOracle_eq (P κ) (Q κ) κ noiseWordSampler aAttr uVec skUVec
        (adv.phase2 κ st (encodeCiphertext ct)) log₁
      have hp2_rhs : ProbComp.eval (runWithKeyGen (P κ)
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) aAttr uVec skUVec
          (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) log₁)
          ((adv.toAdaptiveAdversary (P κ) (Q κ) κ).phase2 st ct)) =
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (keyGenWordOracle (P κ).n (P κ).q (P κ).p (P κ).numAttrs (Q κ) κ noiseWordSampler
                (computeInvAttrVec (P κ).p (P κ).n (P κ).numAttrs
                  (List.ofFn fun i => polyResidues (aAttr i).coeffs))
                (List.ofFn fun u => polyResidues (uVec u).coeffs)
                (List.ofFn fun u => polyResidues (skUVec u).coeffs)))
            (adv.phase2 κ st (encodeCiphertext ct))).run log₁)).map
            (Prod.map id (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs))) := by
        rw [toAdaptiveAdversary_phase2, runWithKeyGen_eq]
        exact hp2.symm
      rw [hp2_rhs, PMF.bind_map]
      refine congrArg _ (funext fun p2Out => ?_)
      dsimp only [Function.comp_apply]
      have hadm₂ : isLogAdmissibleWords (Q κ) chWord.1 p2Out.2 =
          isLogAdmissible (P κ)
            (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1)
            (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) p2Out.2) := by
        rw [htreeEq, hT]
        exact isLogAdmissibleWords_preOrderOfTree_eq T hltT p2Out.2
      rw [hadm₂]
      simp only [Prod.map, id_eq]
      split_ifs <;> simp only [ProbComp.eval_pure]
    · have hf := Bool.eq_false_iff.mpr hadm1
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  · have htf : (isWellFormedPreOrder (P κ).q (P κ).numAttrs chWord.1 &&
        hasDistinctLeavesPreOrder chWord.1) = false := by
      rw [Bool.and_eq_false_iff]
      simpa only [Bool.not_eq_true] using not_and_or.mp htree
    simp only [htf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

private theorem game_advantage_real_random_le_of_closeTo
    {m n q : ℕ} [NeZero q]
    (secretLaw : PMF (Fin 1 → Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (D_ideal :
      Matrix (Fin m) (Fin 1) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → Game)
    (D_nat :
      Matrix (Fin m) (Fin 1) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool)
    {ε : ℝ≥0}
    (hclose : ∀ A b, CloseTo (D_ideal A b) (ProbComp.eval (D_nat A b)) ε) :
    Game.advantage
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin 1) (Fin n → ZMod q))).bind fun A =>
        secretLaw.bind fun s => errorLaw.bind fun e => D_ideal A (ModuleLWE.sample A s e))
      ((PMF.uniformOfFintype
        (Matrix (Fin m) (Fin 1) (Fin n → ZMod q) × (Fin m → Fin n → ZMod q))).bind fun p =>
          D_ideal p.1 p.2) ≤
      ModuleLWE.advantage secretLaw errorLaw D_nat + 2 * ε := by
  let idealReal :=
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin 1) (Fin n → ZMod q))).bind fun A =>
      secretLaw.bind fun s => errorLaw.bind fun e => D_ideal A (ModuleLWE.sample A s e)
  let idealRand :=
    (PMF.uniformOfFintype
      (Matrix (Fin m) (Fin 1) (Fin n → ZMod q) × (Fin m → Fin n → ZMod q))).bind fun p =>
        D_ideal p.1 p.2
  have hrealClose : CloseTo idealReal (ModuleLWE.realGame secretLaw errorLaw D_nat) (ε : ℝ≥0∞) := by
    rw [ModuleLWE.realGame_eq_uniform_bind]
    exact CloseTo.bind_right _ fun A _ => CloseTo.bind_right _ fun s _ =>
      CloseTo.bind_right _ fun e _ => hclose A (ModuleLWE.sample A s e)
  have hrandClose : CloseTo idealRand (ModuleLWE.randomGame D_nat) (ε : ℝ≥0∞) := by
    rw [ModuleLWE.randomGame_eq]
    exact CloseTo.bind_right _ fun p _ => hclose p.1 p.2
  have hreal : Game.advantage idealReal (ModuleLWE.realGame secretLaw errorLaw D_nat) ≤ ε :=
    Game.closeTo_iff_advantage_le.mp hrealClose
  have hrand : Game.advantage (ModuleLWE.randomGame D_nat) idealRand ≤ ε :=
    (Game.advantage_comm _ _).trans_le (Game.closeTo_iff_advantage_le.mp hrandClose)
  calc
    Game.advantage idealReal idealRand
        ≤ Game.advantage idealReal (ModuleLWE.realGame secretLaw errorLaw D_nat) +
          Game.advantage (ModuleLWE.realGame secretLaw errorLaw D_nat) idealRand :=
            Game.advantage_triangle _ _ _
    _ ≤ Game.advantage idealReal (ModuleLWE.realGame secretLaw errorLaw D_nat) +
          (ModuleLWE.advantage secretLaw errorLaw D_nat +
            Game.advantage (ModuleLWE.randomGame D_nat) idealRand) :=
          add_le_add le_rfl (Game.advantage_triangle _ _ _)
    _ ≤ ε + (ModuleLWE.advantage secretLaw errorLaw D_nat + ε) :=
          add_le_add hreal (add_le_add le_rfl hrand)
    _ = ModuleLWE.advantage secretLaw errorLaw D_nat + 2 * ε := by ring

/-! ### Main Asymptotic Security Theorem and Joint Non-Vacuity Witness -/

/-- **Theorem 5 — Asymptotic Adaptive Semantic Security (`paper.md:245-303`, Eq. (17) & (24))**:
for a polynomial-time computable family of CP-ABE parameters `P κ`, a polynomial-time user-ID
budget `Q κ`, a polynomial-time word noise sampler `noiseWordSampler κ`, and **any** uniform
strict oracle PPT word-level adversary `adv` (`WordCPABEAdversary.IsPPT`), under `DecisionRLWE` for
the two sample dimensions `1 + U + Q` and `2 + U`, `ModuleLWE.Distinguisher.IsPPT` for both
explicit Ring-LWE reductions (`nativeKeyHopReduction`, `nativeCtHopReduction`) is **derived**
from `adv.IsPPT`, and there exists a `Negligible` function `negl` such that
`Pr(Succeed(adv)) ≤ 1 / 2 + negl κ` for every security parameter `κ`. -/
theorem theorem_5_adaptive_semantic_security
    (P : ℕ → CPABEParams) (Q : ℕ → ℕ)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hp : ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (hnoise : IsPPTOn encUnary (encList encNat) noiseWordSampler)
    (hRLWE_key :
      DecisionRLWE (fun κ => 1 + (P κ).numAttrs + Q κ) (fun κ => (P κ).n) (fun κ => (P κ).q)
        (fun κ => (ProbComp.eval (noiseWordSampler κ)).map
          (coeffsVecOfList (P κ).n (P κ).q)))
    (hRLWE_ct :
      DecisionRLWE (fun κ => 2 + (P κ).numAttrs) (fun κ => (P κ).n) (fun κ => (P κ).q)
        (fun κ => (ProbComp.eval (noiseWordSampler κ)).map
          (coeffsVecOfList (P κ).n (P κ).q)))
    (adv : WordCPABEAdversary) (hAdv : adv.IsPPT) :
    ∃ negl : ℕ → ℝ≥0, Negligible negl ∧ ∀ κ,
      (Game.succProbability
        (cpabeGame (P κ) ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q))
          (Q κ) (adv.toAdaptiveAdversary (P κ) (Q κ) κ)) : ℝ) ≤
        1 / 2 + negl κ := by
  obtain ⟨tailBound, htail_pb, htail⟩ :=
    tailCountPreOrder_phase1_bound P hn hU hq adv hAdv
  have hn_pb := polynomiallyBounded_of_computableUnary hn
  have hU_pb := polynomiallyBounded_of_computableUnary hU
  have hQ_pb := polynomiallyBounded_of_computableUnary hQ
  have hPPT_key :
      (nativeKeyHopReduction P noiseWordSampler Q adv).IsPPT :=
    isPPT_nativeKeyHopReduction P noiseWordSampler Q adv hn hU hQ hp hq hnoise hAdv
  have hPPT_ct :
      (nativeCtHopReduction P noiseWordSampler Q adv).IsPPT :=
    isPPT_nativeCtHopReduction P noiseWordSampler Q adv hn hU hQ hp hq hnoise hAdv
  let errKeyNum : ℕ → ℕ := fun κ => (2 + tailBound κ) * (P κ).n
  let errCtNum : ℕ → ℕ := fun κ => ((P κ).numAttrs + Q κ + Q κ + tailBound κ) * (P κ).n
  have herrKey_pb : PolynomiallyBounded errKeyNum := by
    have : errKeyNum = fun κ => (2 + tailBound κ) * (P κ).n := rfl
    rw [this]; fun_prop
  have herrCt_pb : PolynomiallyBounded errCtNum := by
    have : errCtNum = fun κ => ((P κ).numAttrs + Q κ + Q κ + tailBound κ) * (P κ).n := rfl
    rw [this]; fun_prop
  let δKey : ℕ → ℝ≥0 := fun κ => (errKeyNum κ : ℝ≥0) / 2 ^ κ
  let δCt : ℕ → ℝ≥0 := fun κ => (errCtNum κ : ℝ≥0) / 2 ^ κ
  have hδKey_neg : Negligible δKey := herrKey_pb.negligible_div_two_pow
  have hδCt_neg : Negligible δCt := herrCt_pb.negligible_div_two_pow
  let εNativeKey : ℕ → ℝ≥0 := fun κ =>
    ModuleLWE.advantage
      (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
      (PMF.pi fun _ : Fin (1 + (P κ).numAttrs + Q κ) =>
        (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
      (nativeKeyHopReduction P noiseWordSampler Q adv κ)
  let εNativeCt : ℕ → ℝ≥0 := fun κ =>
    ModuleLWE.advantage
      (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
      (PMF.pi fun _ : Fin (2 + (P κ).numAttrs) =>
        (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
      (nativeCtHopReduction P noiseWordSampler Q adv κ)
  have hnegKey : Negligible εNativeKey := hRLWE_key _ hPPT_key
  have hnegCt : Negligible εNativeCt := hRLWE_ct _ hPPT_ct
  let negl : ℕ → ℝ≥0 := fun κ => (εNativeKey κ + 2 * δKey κ) + (εNativeCt κ + 2 * δCt κ)
  have hnegl : Negligible negl :=
    (hnegKey.add (hδKey_neg.const_mul 2)).add (hnegCt.add (hδCt_neg.const_mul 2))
  refine ⟨negl, hnegl, fun κ => ?_⟩
  have hconcrete := theorem_5_concrete_bound (P κ)
    ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) (Q κ)
    (adv.toAdaptiveAdversary (P κ) (Q κ) κ)
  have hkeyLe :
      ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
        (PMF.pi fun _ : Fin (1 + (P κ).numAttrs + Q κ) =>
          (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
        (unscaledKeyHopReduction (P κ)
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) (Q κ)
          (isLogAdmissible (P κ)) (adv.toAdaptiveAdversary (P κ) (Q κ) κ)) ≤
        εNativeKey κ + 2 * δKey κ := by
    have hclose : ∀ A b, CloseTo (idealKeyHopWordGame P noiseWordSampler Q adv κ A b)
        (ProbComp.eval (nativeKeyHopReduction P noiseWordSampler Q adv κ A b)) (δKey κ : ℝ≥0∞) := by
      intro A b
      simpa only [δKey, errKeyNum, ENNReal.coe_div (pow_ne_zero κ two_ne_zero),
        ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat] using
        closeTo_nativeKeyHopReduction P noiseWordSampler Q adv htail κ A b
    have hbridge := game_advantage_real_random_le_of_closeTo
      (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
      (PMF.pi fun _ : Fin (1 + (P κ).numAttrs + Q κ) =>
        (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
      (idealKeyHopWordGame P noiseWordSampler Q adv κ)
      (nativeKeyHopReduction P noiseWordSampler Q adv κ) hclose
    have hideal :
        Game.advantage
          ((PMF.uniformOfFintype _).bind fun A =>
            (PMF.uniformOfFintype _).bind fun s =>
              (PMF.pi fun _ : Fin (1 + (P κ).numAttrs + Q κ) =>
                (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q)).bind
                fun e => idealKeyHopWordGame P noiseWordSampler Q adv κ A (ModuleLWE.sample A s e))
          ((PMF.uniformOfFintype
              (Matrix (Fin (1 + (P κ).numAttrs + Q κ)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q) ×
                (Fin (1 + (P κ).numAttrs + Q κ) → Fin (P κ).n → ZMod (P κ).q))).bind fun p =>
            idealKeyHopWordGame P noiseWordSampler Q adv κ p.1 p.2) =
          ModuleLWE.advantage
            (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
            (PMF.pi fun _ : Fin (1 + (P κ).numAttrs + Q κ) =>
              (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
            (unscaledKeyHopReduction (P κ)
              ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) (Q κ)
              (isLogAdmissible (P κ)) (adv.toAdaptiveAdversary (P κ) (Q κ) κ)) := by
      simp only [idealKeyHopWordGame_eq_unscaled, ModuleLWE.advantage]
      rw [← ModuleLWE.realGame_eq_uniform_bind, ← ModuleLWE.randomGame_eq]
    simpa only [← hideal] using hbridge
  have hctLe :
      ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
        (PMF.pi fun _ : Fin (2 + (P κ).numAttrs) =>
          (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
        (unscaledCtHopReduction (P κ)
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) (Q κ)
          (isLogAdmissible (P κ)) (adv.toAdaptiveAdversary (P κ) (Q κ) κ)) ≤
        εNativeCt κ + 2 * δCt κ := by
    have hclose : ∀ C D, CloseTo (idealCtHopWordGame P noiseWordSampler Q adv κ C D)
        (ProbComp.eval (nativeCtHopReduction P noiseWordSampler Q adv κ C D)) (δCt κ : ℝ≥0∞) := by
      intro C D
      simpa only [δCt, errCtNum, ENNReal.coe_div (pow_ne_zero κ two_ne_zero),
        ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat] using
        closeTo_nativeCtHopReduction P noiseWordSampler Q adv htail κ C D
    have hbridge := game_advantage_real_random_le_of_closeTo
      (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
      (PMF.pi fun _ : Fin (2 + (P κ).numAttrs) =>
        (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
      (idealCtHopWordGame P noiseWordSampler Q adv κ)
      (nativeCtHopReduction P noiseWordSampler Q adv κ) hclose
    have hideal :
        Game.advantage
          ((PMF.uniformOfFintype _).bind fun C =>
            (PMF.uniformOfFintype _).bind fun s =>
              (PMF.pi fun _ : Fin (2 + (P κ).numAttrs) =>
                (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q)).bind
                fun e => idealCtHopWordGame P noiseWordSampler Q adv κ C (ModuleLWE.sample C s e))
          ((PMF.uniformOfFintype
              (Matrix (Fin (2 + (P κ).numAttrs)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q) ×
                (Fin (2 + (P κ).numAttrs) → Fin (P κ).n → ZMod (P κ).q))).bind fun p =>
            idealCtHopWordGame P noiseWordSampler Q adv κ p.1 p.2) =
          ModuleLWE.advantage
            (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
            (PMF.pi fun _ : Fin (2 + (P κ).numAttrs) =>
              (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
            (unscaledCtHopReduction (P κ)
              ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) (Q κ)
              (isLogAdmissible (P κ)) (adv.toAdaptiveAdversary (P κ) (Q κ) κ)) := by
      simp only [idealCtHopWordGame_eq_unscaled, ModuleLWE.advantage]
      rw [← ModuleLWE.realGame_eq_uniform_bind, ← ModuleLWE.randomGame_eq]
    simpa only [← hideal] using hbridge
  have h1 : (Game.succProbability (cpabeGame (P κ)
      ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q))
      (Q κ) (adv.toAdaptiveAdversary (P κ) (Q κ) κ)) : ℝ) ≤
      1 / 2 + ((εNativeKey κ + 2 * δKey κ : ℝ≥0) : ℝ) + ((εNativeCt κ + 2 * δCt κ : ℝ≥0) : ℝ) := by
    simp only [ProbComp.eval_freeMMap] at hconcrete
    have hk' : ((ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
        (PMF.pi fun _ : Fin (1 + (P κ).numAttrs + Q κ) =>
          (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
        (unscaledKeyHopReduction (P κ)
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) (Q κ)
          (isLogAdmissible (P κ)) (adv.toAdaptiveAdversary (P κ) (Q κ) κ)) : ℝ≥0) : ℝ) ≤
        (εNativeKey κ + 2 * δKey κ : ℝ≥0) := by exact_mod_cast hkeyLe
    have hc' : ((ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
        (PMF.pi fun _ : Fin (2 + (P κ).numAttrs) =>
          (ProbComp.eval (noiseWordSampler κ)).map (coeffsVecOfList (P κ).n (P κ).q))
        (unscaledCtHopReduction (P κ)
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) (Q κ)
          (isLogAdmissible (P κ)) (adv.toAdaptiveAdversary (P κ) (Q κ) κ)) : ℝ≥0) : ℝ) ≤
        (εNativeCt κ + 2 * δCt κ : ℝ≥0) := by exact_mod_cast hctLe
    linarith
  simpa only [negl, NNReal.coe_add, add_assoc] using h1

private theorem pi_uniformOfFintype_eq' {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] :
    (PMF.pi fun _ : ι => PMF.uniformOfFintype α) = PMF.uniformOfFintype (ι → α) := by
  ext v
  rw [PMF.pi_apply, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]

private theorem decisionRLWE_of_samplePolyMod (m : ℕ → ℕ) (n q : ℕ) [NeZero q]
    (hm : PolynomiallyBounded m) :
    DecisionRLWE m (fun _ => n) (fun _ => q)
      (fun κ => (ProbComp.eval (samplePolyMod (sampleBitWidth q κ) n q)).map
        (coeffsVecOfList n q)) := by
  intro D _
  have hsingle : ∀ κ, CloseTo (PMF.uniformOfFintype (Fin n → ZMod q))
      ((ProbComp.eval (samplePolyMod (sampleBitWidth q κ) n q)).map (coeffsVecOfList n q))
      ((n : ℝ≥0∞) / 2 ^ κ) := by
    intro κ
    have hmap := (closeTo_samplePolyMod n q κ).map (coeffsVecOfList n q)
    have hlhs :
        ((PMF.uniformOfFintype (Rq n q)).map (fun p => polyResidues p.coeffs)).map
            (coeffsVecOfList n q) =
          PMF.uniformOfFintype (Fin n → ZMod q) := by
      rw [PMF.map_comp]
      have hfn : (coeffsVecOfList n q ∘ fun p : Rq n q => polyResidues p.coeffs) =
          Negacyclic.coeffs := funext fun p => coeffsVecOfList_polyResidues p.coeffs
      rw [hfn]
      exact PMF.uniformOfFintype_map_equiv Negacyclic.coeffsEquiv
    rwa [hlhs] at hmap
  have hbound : ∀ κ,
      ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin n → ZMod q))
        (PMF.pi fun _ : Fin (m κ) =>
          (ProbComp.eval (samplePolyMod (sampleBitWidth q κ) n q)).map (coeffsVecOfList n q))
        (D κ) ≤
        ((m κ * n : ℕ) : ℝ≥0) / 2 ^ κ := by
    intro κ
    have hpi :
        CloseTo
          (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (Fin n → ZMod q))
          (PMF.pi fun _ : Fin (m κ) =>
            (ProbComp.eval (samplePolyMod (sampleBitWidth q κ) n q)).map (coeffsVecOfList n q))
          (((m κ * n : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
      rw [← PMF.iid_eq_pi, ← PMF.piFin_const, ← PMF.iid_eq_pi, ← PMF.piFin_const]
      refine (CloseTo.piFin (k := m κ) (fun _ => hsingle κ)).mono ?_
      rw [Nat.cast_mul, mul_div_assoc']
    have hrealClose :
        CloseTo
          (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin n → ZMod q))
            (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (Fin n → ZMod q)) (D κ))
          (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin n → ZMod q))
            (PMF.pi fun _ : Fin (m κ) =>
              (ProbComp.eval (samplePolyMod (sampleBitWidth q κ) n q)).map
                (coeffsVecOfList n q)) (D κ))
          (((m κ * n : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
      rw [ModuleLWE.realGame, ModuleLWE.realGame]
      refine CloseTo.bind_right _ fun s _ => ?_
      exact hpi.bind_left fun e => ProbComp.eval (ModuleLWE.realExperiment s e (D κ))
    have hrealEq :
        ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin n → ZMod q))
          (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (Fin n → ZMod q)) (D κ) =
          ModuleLWE.randomGame (D κ) := by
      rw [ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
      refine congrArg _ (funext fun A => ?_)
      rw [pi_uniformOfFintype_eq']
      have hshift : ∀ s : Fin 1 → Fin n → ZMod q,
          (PMF.uniformOfFintype (Fin (m κ) → Fin n → ZMod q)).bind
            (fun e => ProbComp.eval (D κ A (ModuleLWE.sample A s e))) =
            (PMF.uniformOfFintype (Fin (m κ) → Fin n → ZMod q)).bind
              (fun b => ProbComp.eval (D κ A b)) := by
        intro s
        have hbij := PMF.uniformOfFintype_map_equiv (Equiv.addLeft (moduleSISMap A s))
        conv_rhs => rw [← hbij, PMF.bind_map]
        rfl
      simp_rw [hshift]
      exact PMF.bind_const _ _
    rw [hrealEq] at hrealClose
    have hε : (((m κ * n : ℕ) : ℝ≥0∞) / 2 ^ κ) =
        (((((m κ * n : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0)) : ℝ≥0∞) := by
      simp only [ENNReal.coe_div (pow_ne_zero κ two_ne_zero), ENNReal.coe_natCast,
        ENNReal.coe_pow, ENNReal.coe_ofNat]
    rw [hε] at hrealClose
    exact (Game.advantage_comm _ _).trans_le (Game.closeTo_iff_advantage_le.mp hrealClose)
  have hnum_pb : PolynomiallyBounded (fun κ => m κ * n) := by fun_prop
  negligible using hbound

/-- Joint non-vacuity witness for `theorem_5_adaptive_semantic_security`: for constant valid
parameters `n = 2`, `U = 1`, `p = 3`, `q = 7`, `Q = 1`, the approximate uniform sampler
`samplePolyMod (sampleBitWidth 7 κ) 2 7`, and a constant word adversary `adv`, every hypothesis of
`theorem_5_adaptive_semantic_security` holds unconditionally under standard Lean axioms. -/
theorem theorem_5_hypotheses_nonvacuous :
    let P : ℕ → CPABEParams := fun _ =>
      { n := 2, numAttrs := 1, p := 3, q := 7
        hn := by omega, hp := by decide, hq := by decide
        hp_gt_two := by omega, hp_lt_q := by omega, hU := by omega }
    let Q : ℕ → ℕ := fun _ => 1
    let noiseWordSampler : ℕ → ProbComp (List ℕ) :=
      fun κ => samplePolyMod (sampleBitWidth 7 κ) 2 7
    ∃ adv : WordCPABEAdversary,
      ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary ∧
      ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary ∧
      ComputableInPolyTime Q encUnary encUnary ∧
      ComputableInPolyTime (fun κ => (P κ).p) encUnary encNat ∧
      ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat ∧
      IsPPTOn encUnary (encList encNat) noiseWordSampler ∧
      DecisionRLWE (fun κ => 1 + (P κ).numAttrs + Q κ) (fun κ => (P κ).n) (fun κ => (P κ).q)
        (fun κ => (ProbComp.eval (noiseWordSampler κ)).map
          (coeffsVecOfList (P κ).n (P κ).q)) ∧
      DecisionRLWE (fun κ => 2 + (P κ).numAttrs) (fun κ => (P κ).n) (fun κ => (P κ).q)
        (fun κ => (ProbComp.eval (noiseWordSampler κ)).map
          (coeffsVecOfList (P κ).n (P κ).q)) ∧
      adv.IsPPT := by
  let P : ℕ → CPABEParams := fun _ =>
    { n := 2, numAttrs := 1, p := 3, q := 7
      hn := by omega, hp := by decide, hq := by decide
      hp_gt_two := by omega, hp_lt_q := by omega, hU := by omega }
  let Q : ℕ → ℕ := fun _ => 1
  let noiseWordSampler : ℕ → ProbComp (List ℕ) :=
    fun κ => samplePolyMod (sampleBitWidth 7 κ) 2 7
  let adv : WordCPABEAdversary :=
    { phase1 := fun _ _ => pure (([(false, 0, 0)], [0], [1]), [])
      phase2 := fun _ _ _ => pure false }
  refine ⟨adv, ComputableInPolyTime.const 2, ComputableInPolyTime.const 1,
    ComputableInPolyTime.const 1, ComputableInPolyTime.const 3, ComputableInPolyTime.const 7,
    ?_, ?_, ?_, ?_⟩
  · exact isPPTOn_samplePolyMod
      (computableInPolyTime_sampleBitWidth (ComputableInPolyTime.const 7)
        ComputableInPolyTime.id')
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 7)
  · have hne7 : NeZero (7 : ℕ) := ⟨by decide⟩
    exact @decisionRLWE_of_samplePolyMod (fun _ => 1 + 1 + 1) 2 7 hne7
      (PolynomiallyBounded.const 3)
  · have hne7 : NeZero (7 : ℕ) := ⟨by decide⟩
    exact @decisionRLWE_of_samplePolyMod (fun _ => 2 + 1) 2 7 hne7
      (PolynomiallyBounded.const 3)
  · refine ⟨?_, ?_⟩
    · have hconst : ComputableInPolyTime
          (fun (_ : ℕ × List Bool) => (([(false, 0, 0)], [0], [1]), ([] : List Bool)))
          (encPair encUnary encBits) (encPair encWordChallenge encBits) :=
        ComputableInPolyTime.const _
      exact hconst.isOraclePPTOn
    · exact (ComputableInPolyTime.const false).isOraclePPTOn

end Papers.arxiv_2401_14076
