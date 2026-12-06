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

public import Papers.arxiv_2405_03775.AsymptoticPrivacy
public import Papers.arxiv_2405_03775.VPack
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Non-Degenerate Joint-Hypothesis Witnesses (`arXiv:2405.03775`)

This module provides unconditional, non-degenerate joint-hypothesis witnesses confirming that the
main definitions and theorems of `Papers.arxiv_2405_03775` are satisfied simultaneously on
intended-domain objects (strictly avoiding trivial/degenerate carriers such as `0`, `∅`, `Fin 0`,
`Fin 1`, or `Subsingleton`):

1. `witness_figure3_vertical_protocol`: instantiates the exact Figure 3 vertical partition of
   `arXiv:2405.03775` (`main.tex:410`) with `N = 3` clients, `F_H = 2`, `F_W = 5`, column
   boundaries `c = ![0, 2, 4]`, power-of-two ring degree `n = 4 = 2^2`, leveled prime-product
   modulus `Q = 97 * 101 = 9797`, nonzero feature matrix `X`, distinct nonzero bounded client
   secret shares, and nontrivial plaintext bits — simultaneously witnessing `ciphertextModulus_pos`,
   `ofBoundaries_owner_eq_iff`, `sum_zeroPadSlice`, `sum_fcPack`, `sum_convPack`,
   `prop1_dKeyGen_eq_rlwePublicKey`, `decryptBits_encrypt_dKeyGen_of_bounds`, and
   `aggDecBits_pubKeySwitch_of_bounds`.
2. `witness_concrete_privacy_theorem` and `witness_pubKeySwitch_eavesdropper`: instantiate the
   concrete Theorem 4.1 collusion bounds (`mphe_collusion_advantage_le`,
   `mphe_collusion_guessingAdvantage_le`) and the `N = 3` multi-client `MPHE.PubKeySwitch`
   wire-transcript confidentiality bound (`pubKeySwitch_eavesdropper_advantage_le`) on `N = 3`,
   `n = 4`, `q = 9797`, `C = {0, 1}`, genuine centered-binomial RLWE distributions
   (`samplePolyCBD`), and distinct plaintexts/ciphertexts.
3. `witness_asymptotic_theorem_4_1`: constructs a complete, non-degenerate asymptotic parameter
   family (`N κ = 3`, `n κ = κ + 2`, `q κ = 3329`, `C κ = {0, 1}`, centered-binomial PPT samplers
   via `MLKEM.cbdResidues`, and distinct polynomial-time messages `m₁ κ ≠ m₂ κ`) proving all
   non-RLWE hypotheses of `mphe_collusion_indistinguishable_of_decisionRingLWE` and
   `mphe_collusion_guessingAdvantage_negligible` jointly.
-/

public section

namespace Papers.arxiv_2405_03775

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Helper Bounds for Small Centered Coefficients -/

private theorem abs_valMinAbs_zero_le {q B : ℕ} :
    |(0 : ZMod q).valMinAbs| ≤ (B : ℤ) := by
  simp

private theorem abs_valMinAbs_one_le_one {q : ℕ} (hq : 2 < q) :
    |(1 : ZMod q).valMinAbs| ≤ (1 : ℤ) := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  rw [ZMod.valMinAbs_def_pos, ZMod.val_one]
  have hle : 1 ≤ q / 2 := by omega
  simp [hle]

private theorem inInfNormBound_one_of_zero_one {n q : ℕ} (hq : 2 < q)
    {f : Fin n → ZMod q} (hf : ∀ i, f i = 0 ∨ f i = 1) :
    SIS.inInfNormBound 1 f := by
  intro i
  simp only [Nat.cast_one]
  rcases hf i with h0 | h1
  · change |(f i).valMinAbs| ≤ 1; rw [h0]; exact abs_valMinAbs_zero_le
  · change |(f i).valMinAbs| ≤ 1; rw [h1]; exact abs_valMinAbs_one_le_one hq

/-! ### 1. Concrete Figure 3 Vertical Partition & Protocol Correctness Witness -/

private theorem abs_valMinAbs_three_le {q : ℕ} (hq : 6 < q) :
    |((3 : ℕ) : ZMod q).valMinAbs| ≤ (25 : ℤ) := by
  have : NeZero q := ⟨by omega⟩
  have hval3 : ((3 : ℕ) : ZMod q).val = 3 := ZMod.val_natCast_of_lt (by omega)
  have h3le : ((3 : ℕ) : ZMod q).val ≤ q / 2 := by omega
  rw [ZMod.valMinAbs_def_pos, ite_eq_left h3le, hval3]
  norm_num

private theorem abs_valMinAbs_neg_one_le {q : ℕ} (hq : 2 < q) :
    |(-1 : ZMod q).valMinAbs| ≤ (25 : ℤ) := by
  cases q with
  | zero => omega
  | succ q' =>
    have hvalm1 : (-1 : ZMod (q' + 1)).val = q' := ZMod.val_neg_one q'
    have hm1gt : ¬ (-1 : ZMod (q' + 1)).val ≤ (q' + 1) / 2 := by omega
    rw [ZMod.valMinAbs_def_pos, ite_eq_right hm1gt, hvalm1]
    have hq1 : (q' : ℤ) - ((q' + 1 : ℕ) : ℤ) = -1 := by omega
    rw [hq1]
    norm_num

/-- Generic core of `witness_figure3_vertical_protocol` parameterized by an opaque modulus
`Q > 210` so Lean never reduces `ZMod Q` modulo a large numeral. -/
private theorem witness_figure3_core (Q : ℕ) (hQ : 210 < Q) :
    ∃ (P : VerticalPartition 5 3)
      (X : Matrix (Fin 2) (Fin 5) (ZMod Q))
      (a aT tsk eT r e1 e2 : CiphertextRing 4 Q)
      (sks errs r' e1' e2' : Fin 3 → CiphertextRing 4 Q)
      (m : Fin 4 → Bool),
      P.owner 0 = 0 ∧ P.owner 1 = 0 ∧ P.owner 2 = 1 ∧ P.owner 3 = 1 ∧ P.owner 4 = 2 ∧
      X ≠ 0 ∧
      m ≠ (fun _ => false) ∧
      (∀ i, sks i ≠ 0) ∧
      (∀ i, errs i ≠ 0) ∧
      ∑ i : Fin 3, zeroPadSlice P X i = X ∧
      ∑ i : Fin 3, fcPackHom 2 5 2 1 24 (ZMod Q) (zeroPadSlice P X i) =
        fcPackHom 2 5 2 1 24 (ZMod Q) X ∧
      ∑ i : Fin 3, convPackHom 2 5 1 2 1 0 64 (ZMod Q) (zeroPadSlice P X i) =
        convPackHom 2 5 1 2 1 0 64 (ZMod Q) X ∧
      dKeyGen a (fun i => keyGenShare a (sks i) (errs i)) =
        rlwePublicKey a (collectiveSecretKey sks) (∑ i : Fin 3, errs i) ∧
      decryptBits (collectiveSecretKey sks)
        (encrypt (dKeyGen a (fun i => keyGenShare a (sks i) (errs i))) r e1 e2 (encodeBits m)) =
        m ∧
      aggDecBits tsk
        (fun i => pubKeySwitchShare
          (encrypt (dKeyGen a (fun i => keyGenShare a (sks i) (errs i))) r e1 e2 (encodeBits m))
          (sks i) (rlwePublicKey aT tsk eT) (r' i) (e1' i) (e2' i) i) = m := by
  let c : Fin 3 → ℕ := ![0, 2, 4]
  have hc0 : c ⟨0, by omega⟩ = 0 := rfl
  have hcMono : Monotone c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [c]
  let P : VerticalPartition 5 3 := VerticalPartition.ofBoundaries (by omega) c hc0
  have hown0 : P.owner 0 = 0 :=
    (VerticalPartition.ofBoundaries_owner_eq_iff (by omega) c hc0 hcMono 0 0).mpr
      ⟨by simp [c], fun _ => by simp [c]⟩
  have hown1 : P.owner 1 = 0 :=
    (VerticalPartition.ofBoundaries_owner_eq_iff (by omega) c hc0 hcMono 0 1).mpr
      ⟨by simp [c], fun _ => by simp [c]⟩
  have hown2 : P.owner 2 = 1 :=
    (VerticalPartition.ofBoundaries_owner_eq_iff (by omega) c hc0 hcMono 1 2).mpr
      ⟨by simp [c], fun _ => by simp [c]⟩
  have hown3 : P.owner 3 = 1 :=
    (VerticalPartition.ofBoundaries_owner_eq_iff (by omega) c hc0 hcMono 1 3).mpr
      ⟨by simp [c], fun _ => by simp [c]⟩
  have hown4 : P.owner 4 = 2 :=
    (VerticalPartition.ofBoundaries_owner_eq_iff (by omega) c hc0 hcMono 2 4).mpr
      ⟨by simp [c], fun h => by omega⟩
  have hQgt : 2 < Q := by omega
  have : NeZero Q := ⟨by omega⟩
  have : Fact (1 < Q) := ⟨by omega⟩
  let X : Matrix (Fin 2) (Fin 5) (ZMod Q) := Matrix.of fun _ _ => 1
  have hXne : X ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [X, Matrix.of_apply, Matrix.zero_apply] at h00
    have h10 : (1 : ZMod Q).val = (0 : ZMod Q).val := congrArg ZMod.val h00
    rw [ZMod.val_one, ZMod.val_zero] at h10
    omega
  let a : CiphertextRing 4 Q := Negacyclic.ofCoeffs fun k => ((k.val + 3 : ℕ) : ZMod Q)
  let aT : CiphertextRing 4 Q := Negacyclic.ofCoeffs fun k => ((2 * k.val + 5 : ℕ) : ZMod Q)
  let onePoly : CiphertextRing 4 Q :=
    Negacyclic.ofCoeffs fun k => if k.val = 0 then (1 : ZMod Q) else 0
  let sks : Fin 3 → CiphertextRing 4 Q := fun i =>
    Negacyclic.ofCoeffs fun k => if k.val = i.val then (1 : ZMod Q) else 0
  let errs : Fin 3 → CiphertextRing 4 Q := fun _ => onePoly
  let m : Fin 4 → Bool := ![true, false, true, false]
  have hmne : m ≠ (fun _ => false) := by
    intro h0
    have := congrFun h0 0
    simp [m] at this
  have hskNe : ∀ i : Fin 3, sks i ≠ 0 := by
    intro i h0
    have hc := congrFun (congrArg Negacyclic.coeffs h0) ⟨i.val, by omega⟩
    simp [sks] at hc
  have herrNe : ∀ i : Fin 3, errs i ≠ 0 := by
    intro i h0
    have hc := congrFun (congrArg Negacyclic.coeffs h0) 0
    simp [errs, onePoly] at hc
  have honeB : SIS.inInfNormBound 1 onePoly.coeffs :=
    inInfNormBound_one_of_zero_one hQgt fun k => by
      simp only [onePoly]
      split_ifs <;> simp
  have hskB : ∀ i : Fin 3, SIS.inInfNormBound 1 (sks i).coeffs := fun i =>
    inInfNormBound_one_of_zero_one hQgt fun k => by
      simp only [sks]
      split_ifs <;> simp
  have hdec : decryptBits (collectiveSecretKey sks)
      (encrypt (dKeyGen a (fun i => keyGenShare a (sks i) (errs i)))
        onePoly onePoly onePoly (encodeBits m)) = m :=
    decryptBits_encrypt_dKeyGen_of_bounds (B_s := 1) (B_r := 1) (B_e := 1) (by omega) a
      hskB (fun _ => honeB) honeB honeB honeB m
  let cpk := dKeyGen a (fun i => keyGenShare a (sks i) (errs i))
  let ct := encrypt cpk onePoly onePoly onePoly (encodeBits m)
  let origErr : CiphertextRing 4 Q :=
    (∑ i : Fin 3, errs i) * onePoly - onePoly * collectiveSecretKey sks + onePoly
  have hctPhase : decPhase (collectiveSecretKey sks) ct = encodeBits m + origErr :=
    decPhase_encrypt_dKeyGen a sks errs onePoly onePoly onePoly (encodeBits m)
  have horigB : SIS.inInfNormBound 25 origErr.coeffs := by
    have h1val : onePoly = (1 : CiphertextRing 4 Q) := by
      apply Negacyclic.ext
      funext k
      simp [onePoly, Negacyclic.coeffs_one]
    have horigSimp : origErr = 4 - collectiveSecretKey sks := by
      simp only [origErr, errs, h1val, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, one_mul]
      ring
    have h4eq : (4 : CiphertextRing 4 Q) = 1 + 1 + 1 + 1 := by norm_num
    have hcoeff : ∀ k : Fin 4,
        origErr.coeffs k =
          if k.val = 0 then ((3 : ℕ) : ZMod Q)
          else if k.val = 1 ∨ k.val = 2 then (-1 : ZMod Q)
          else 0 := by
      intro k
      rw [horigSimp]
      simp only [Negacyclic.coeffs_sub, Pi.sub_apply, coeffs_collectiveSecretKey,
        Fin.sum_univ_three, sks]
      have h4c : (4 : CiphertextRing 4 Q).coeffs k = if k.val = 0 then (4 : ZMod Q) else 0 := by
        rw [h4eq, Negacyclic.coeffs_add, Negacyclic.coeffs_add, Negacyclic.coeffs_add]
        simp only [Pi.add_apply, Negacyclic.coeffs_one]
        split_ifs <;> norm_num
      rw [h4c]
      fin_cases k <;> norm_num
    intro k
    change |(origErr.coeffs k).valMinAbs| ≤ (25 : ℤ)
    rw [hcoeff k]
    split_ifs
    · exact abs_valMinAbs_three_le (by omega)
    · exact abs_valMinAbs_neg_one_le (by omega)
    · exact abs_valMinAbs_zero_le
  have hagg : aggDecBits onePoly
      (fun i => pubKeySwitchShare ct (sks i) (rlwePublicKey aT onePoly onePoly)
        onePoly onePoly onePoly i) = m :=
    aggDecBits_pubKeySwitch_of_bounds (B_orig := 25) (B_t := 1) (B_r' := 1) (B_e' := 1)
      (by omega) (by omega) ct sks hctPhase horigB honeB honeB
      (fun _ => honeB) (fun _ => honeB) (fun _ => honeB)
  exact ⟨P, X, a, aT, onePoly, onePoly, onePoly, onePoly, onePoly, sks, errs,
    fun _ => onePoly, fun _ => onePoly, fun _ => onePoly, m,
    hown0, hown1, hown2, hown3, hown4, hXne, hmne, hskNe, herrNe,
    sum_zeroPadSlice P X, sum_fcPack 2 1 24 P X, sum_convPack 1 2 1 0 64 P X,
    prop1_dKeyGen_eq_rlwePublicKey a sks errs, hdec, hagg⟩

/-- **Figure 3 non-degenerate protocol witness (`main.tex:410`)**:
simultaneously witnesses leveled prime-product modulus construction (`Q = 97 * 101 = 9797`,
`n = 4 = 2^2`), Figure 3 vertical boundaries `c = ![0, 2, 4]` for `N = 3` clients and `2 × 5`
nonzero feature matrix `X`, additive `V-Pack` concatenation (`zeroPadSlice`, `fcPackHom`,
`convPackHom`), Proposition 4.1 (`prop1`), exact collective decryption
(`decryptBits_encrypt_dKeyGen_of_bounds`), and exact coordinator decryption after `PubKeySwitch` +
`Agg-Dec` (`aggDecBits_pubKeySwitch_of_bounds`). -/
theorem witness_figure3_vertical_protocol :
    ∃ (qVec : Fin 2 → ℕ) (P : VerticalPartition 5 3)
      (X : Matrix (Fin 2) (Fin 5) (ZMod (ciphertextModulus qVec)))
      (a aT tsk eT r e1 e2 : CiphertextRing 4 (ciphertextModulus qVec))
      (sks errs r' e1' e2' : Fin 3 → CiphertextRing 4 (ciphertextModulus qVec))
      (m : Fin 4 → Bool),
      ciphertextModulus qVec = 9797 ∧
      (∀ i, Nat.Prime (qVec i)) ∧
      qVec 0 ≠ qVec 1 ∧
      P.owner 0 = 0 ∧ P.owner 1 = 0 ∧ P.owner 2 = 1 ∧ P.owner 3 = 1 ∧ P.owner 4 = 2 ∧
      X ≠ 0 ∧
      m ≠ (fun _ => false) ∧
      (∀ i, sks i ≠ 0) ∧
      (∀ i, errs i ≠ 0) ∧
      ∑ i : Fin 3, zeroPadSlice P X i = X ∧
      ∑ i : Fin 3, fcPackHom 2 5 2 1 24 (ZMod (ciphertextModulus qVec)) (zeroPadSlice P X i) =
        fcPackHom 2 5 2 1 24 (ZMod (ciphertextModulus qVec)) X ∧
      ∑ i : Fin 3, convPackHom 2 5 1 2 1 0 64 (ZMod (ciphertextModulus qVec)) (zeroPadSlice P X i) =
        convPackHom 2 5 1 2 1 0 64 (ZMod (ciphertextModulus qVec)) X ∧
      dKeyGen a (fun i => keyGenShare a (sks i) (errs i)) =
        rlwePublicKey a (collectiveSecretKey sks) (∑ i : Fin 3, errs i) ∧
      decryptBits (collectiveSecretKey sks)
        (encrypt (dKeyGen a (fun i => keyGenShare a (sks i) (errs i))) r e1 e2 (encodeBits m)) =
        m ∧
      aggDecBits tsk
        (fun i => pubKeySwitchShare
          (encrypt (dKeyGen a (fun i => keyGenShare a (sks i) (errs i))) r e1 e2 (encodeBits m))
          (sks i) (rlwePublicKey aT tsk eT) (r' i) (e1' i) (e2' i) i) = m := by
  let qVec : Fin 2 → ℕ := ![97, 101]
  have hQ : ciphertextModulus qVec = 9797 := by
    rw [show qVec = ![97, 101] from rfl, ciphertextModulus_fin_two]
  have hPrime : ∀ i : Fin 2, Nat.Prime (qVec i) := by
    intro i; fin_cases i <;> norm_num [qVec]
  obtain ⟨P, X, a, aT, tsk, eT, r, e1, e2, sks, errs, r', e1', e2', m,
    h0, h1, h2, h3, h4, hX, hm, hsk, herr, hz, hfc, hcv, hp1, hdec, hagg⟩ :=
    witness_figure3_core (ciphertextModulus qVec) (by omega)
  exact ⟨qVec, P, X, a, aT, tsk, eT, r, e1, e2, sks, errs, r', e1', e2', m,
    hQ, hPrime, by decide, h0, h1, h2, h3, h4, hX, hm, hsk, herr, hz, hfc, hcv, hp1, hdec, hagg⟩

/-! ### 2. Concrete Theorem 4.1 Privacy Witness -/

/-- **Concrete Theorem 4.1 non-degenerate witness (`main.tex:451-453`)**:
instantiates `mphe_collusion_advantage_le` and `mphe_collusion_guessingAdvantage_le` on `N = 3`
clients, coalition `C = {0, 1}` of size `2 = N - 1`, `n = 4`, `q = 9797`, genuine
centered-binomial RLWE noise laws (`samplePolyCBD`), and distinct plaintexts `m₁ ≠ m₂`. -/
theorem witness_concrete_privacy_theorem :
    ∃ (C : Finset (Fin 3)) (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing 4 9797))
      (m1 m2 : CiphertextRing 4 9797),
      C.card = 2 ∧
      C.card ≤ 3 - 1 ∧
      m1 ≠ m2 ∧
      (∀ D : CollusionView 3 4 9797 C → Game,
        ∃ h : Fin 3, h ∉ C ∧
          2 * Game.guessingAdvantage
                (collusionHiddenBitGame C secretLaw keyNoise ephemeralLaw encNoise m1 m2 D) ≤
            Game.advantage
              ((ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
                fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m1 p).bind D)
              ((PMF.uniformOfFintype _).bind
                fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m1 p).bind D) +
            Game.advantage
              ((ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw)
                (ringLWEErrorLaw2 encNoise)).bind
                fun p => (ctHopKernel C h secretLaw keyNoise m1 p).bind D)
              ((PMF.uniformOfFintype _).bind
                fun p => (ctHopKernel C h secretLaw keyNoise m1 p).bind D) +
            Game.advantage
              ((ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw)
                (ringLWEErrorLaw2 encNoise)).bind
                fun p => (ctHopKernel C h secretLaw keyNoise m2 p).bind D)
              ((PMF.uniformOfFintype _).bind
                fun p => (ctHopKernel C h secretLaw keyNoise m2 p).bind D) +
            Game.advantage
              ((ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
                fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m2 p).bind D)
              ((PMF.uniformOfFintype _).bind
                fun p =>
                  (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m2 p).bind D)) := by
  let C : Finset (Fin 3) := {0, 1}
  let cbd : PMF (CiphertextRing 4 9797) :=
    (ProbComp.eval (MLKEM.samplePolyCBD 4 9797 2)).map Negacyclic.ofCoeffs
  let m1 : CiphertextRing 4 9797 := encodeBits (fun _ : Fin 4 => false)
  let m2 : CiphertextRing 4 9797 := encodeBits ![true, false, true, false]
  have hmne : m1 ≠ m2 := by
    intro h
    have hc := congrFun (congrArg Negacyclic.coeffs h) 0
    simp only [m1, m2, coeffs_encodeBits, encodePolyMsg_apply,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] at hc
    have hval := congrArg ZMod.val hc
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  refine ⟨C, cbd, cbd, cbd, cbd, m1, m2, by decide, by decide, hmne, fun D =>
    mphe_collusion_guessingAdvantage_le (by omega) C (by decide) cbd cbd cbd cbd m1 m2 D⟩

/-- **Multi-client `MPHE.PubKeySwitch` wire-transcript non-degenerate witness (`main.tex:418,
458-465`)**: instantiates `pubKeySwitch_eavesdropper_advantage_le` on `N = 3` clients, `n = 4`,
`q = 9797`, genuine centered-binomial RLWE laws (`samplePolyCBD`), distinct ciphertexts
`ct₁ ≠ ct₂`, and distinct client key profiles `sks₁ ≠ sks₂` with distinct decryption phases. -/
theorem witness_pubKeySwitch_eavesdropper :
    ∃ (tskLaw tKeyNoise rShareLaw eShareLaw : PMF (CiphertextRing 4 9797))
      (ct1 ct2 : Ciphertext 4 9797) (sks1 sks2 : Fin 3 → CiphertextRing 4 9797),
      ct1 ≠ ct2 ∧
      sks1 ≠ sks2 ∧
      decPhase (collectiveSecretKey sks1) ct1 ≠ decPhase (collectiveSecretKey sks2) ct2 ∧
      ∀ D : PubKeySwitchWireView 3 4 9797 → Game,
        Game.advantage
            ((pubKeySwitchWireView tskLaw tKeyNoise rShareLaw eShareLaw ct1 sks1).bind D)
            ((pubKeySwitchWireView tskLaw tKeyNoise rShareLaw eShareLaw ct2 sks2).bind D) ≤
          Game.advantage
            ((ModuleLWE.sampleLaw (ringLWESecretLaw tskLaw) (ringLWEErrorLaw1 tKeyNoise)).bind
              fun p => (wireKeyHopKernel rShareLaw eShareLaw ct1 sks1 p).bind D)
            ((PMF.uniformOfFintype _).bind
              fun p => (wireKeyHopKernel rShareLaw eShareLaw ct1 sks1 p).bind D) +
          (∑ k : Fin 3,
            Game.advantage
              ((ModuleLWE.sampleLaw (ringLWESecretLaw rShareLaw)
                  (ringLWEErrorLaw2 eShareLaw)).bind
                fun p => (wireCtHopKernel rShareLaw eShareLaw ct1 sks1 k p).bind D)
              ((PMF.uniformOfFintype _).bind
                fun p => (wireCtHopKernel rShareLaw eShareLaw ct1 sks1 k p).bind D)) +
          (∑ k : Fin 3,
            Game.advantage
              ((ModuleLWE.sampleLaw (ringLWESecretLaw rShareLaw)
                  (ringLWEErrorLaw2 eShareLaw)).bind
                fun p => (wireCtHopKernel rShareLaw eShareLaw ct2 sks2 k p).bind D)
              ((PMF.uniformOfFintype _).bind
                fun p => (wireCtHopKernel rShareLaw eShareLaw ct2 sks2 k p).bind D)) +
          Game.advantage
            ((ModuleLWE.sampleLaw (ringLWESecretLaw tskLaw) (ringLWEErrorLaw1 tKeyNoise)).bind
              fun p => (wireKeyHopKernel rShareLaw eShareLaw ct2 sks2 p).bind D)
            ((PMF.uniformOfFintype _).bind
              fun p => (wireKeyHopKernel rShareLaw eShareLaw ct2 sks2 p).bind D) := by
  let cbd : PMF (CiphertextRing 4 9797) :=
    (ProbComp.eval (MLKEM.samplePolyCBD 4 9797 2)).map Negacyclic.ofCoeffs
  let ct1 : Ciphertext 4 9797 := ⟨1, encodeBits (fun _ : Fin 4 => false)⟩
  let ct2 : Ciphertext 4 9797 := ⟨1, encodeBits ![true, false, true, false]⟩
  let sks1 : Fin 3 → CiphertextRing 4 9797 := fun _ => 0
  let sks2 : Fin 3 → CiphertextRing 4 9797 := ![1, 0, 1]
  have hct : ct1 ≠ ct2 := by
    intro h
    have hc := congrFun (congrArg Negacyclic.coeffs (congrArg Ciphertext.c0 h)) 0
    simp only [ct1, ct2, coeffs_encodeBits, encodePolyMsg_apply,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] at hc
    have hval := congrArg ZMod.val hc
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  have hsk : sks1 ≠ sks2 := by
    intro h
    have h0 := congrFun (congrArg Negacyclic.coeffs (congrFun h 0)) 0
    simp only [sks1, sks2, Matrix.cons_val_zero, Negacyclic.coeffs_zero,
      Negacyclic.coeffs_one, Fin.val_zero, ↓reduceIte, Pi.zero_apply] at h0
    have : Fact (1 < 9797) := ⟨by decide⟩
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_zero, ZMod.val_one] at hval
    omega
  have hdec : decPhase (collectiveSecretKey sks1) ct1 ≠
      decPhase (collectiveSecretKey sks2) ct2 := by
    intro h
    have hc := congrFun (congrArg Negacyclic.coeffs h) 0
    dsimp only [ct1, ct2] at hc
    rw [decPhase_mk, decPhase_mk] at hc
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Pi.add_apply, one_mul,
      coeffs_collectiveSecretKey, Fin.sum_univ_three, sks1, sks2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Negacyclic.coeffs_zero, Negacyclic.coeffs_one,
      Fin.val_zero, ↓reduceIte, Pi.zero_apply, add_zero, sub_zero, coeffs_encodeBits,
      encodePolyMsg_apply, Bool.false_eq_true] at hc
    have hc2 : ((9797 / 2 : ℕ) : ZMod 9797) = ((2 : ℕ) : ZMod 9797) := by
      rw [sub_eq_zero.mp hc.symm]
      norm_num
    have hval := congrArg ZMod.val hc2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  refine ⟨cbd, cbd, cbd, cbd, ct1, ct2, sks1, sks2, hct, hsk, hdec, fun D =>
    pubKeySwitch_eavesdropper_advantage_le cbd cbd cbd cbd ct1 ct2 sks1 sks2 D⟩

/-! ### 3. Asymptotic Theorem 4.1 Uniform Strict-PPT Family Witness -/

/-- Centered-binomial polynomial law in `CiphertextRing (κ + 2) 3329` with `η = 2`. -/
private noncomputable def witnessCBDLaw (κ : ℕ) : PMF (CiphertextRing (κ + 2) 3329) :=
  (ProbComp.eval (MLKEM.samplePolyCBD (κ + 2) 3329 2)).map Negacyclic.ofCoeffs

/-- Fair-coin PPT sampler realizing `witnessCBDLaw κ` on residue lists. -/
private noncomputable def witnessCBDSampler (κ : ℕ) : ProbComp (List ℕ) :=
  (fun w => MLKEM.cbdResidues (κ + 2) 3329 2 w) <$> BitString.sampleList ((κ + 2) * 4)

/-- `witnessCBDSampler` is a uniform strict-PPT sampler on unary security parameters. -/
private theorem isPPTOn_witnessCBDSampler :
    IsPPTOn encUnary (encList encNat) witnessCBDSampler := by
  unfold witnessCBDSampler
  have hcount : ComputableInPolyTime (fun κ : ℕ => (κ + 2) * 4) encUnary encUnary := by fun_prop
  have hn1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 2)
      (encPair encUnary encBits) encUnary := by fun_prop
  have hf : ComputableInPolyTime
      (fun p : ℕ × List Bool => MLKEM.cbdResidues (p.1 + 2) 3329 2 p.2)
      (encPair encUnary encBits) (encList encNat) :=
    ComputableInPolyTime.cbdResidues hn1
      (ComputableInPolyTime.const 3329)
      (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.snd encUnary encBits)
  exact IsPPTOn.of_seeded
    (f := fun p : ℕ × List Bool => MLKEM.cbdResidues (p.1 + 2) 3329 2 p.2)
    hcount hf

/-- First plaintext family `m₁(κ) = encodeBits (0, ..., 0)`. -/
private def witnessMsg1 (κ : ℕ) : CiphertextRing (κ + 2) 3329 :=
  encodeBits (fun _ : Fin (κ + 2) => false)

/-- Second plaintext family `m₂(κ) = encodeBits (1, 0, ..., 0)`. -/
private def witnessMsg2 (κ : ℕ) : CiphertextRing (κ + 2) 3329 :=
  encodeBits (fun i : Fin (κ + 2) => decide (i.val = 0))

/-- Coalition indicator for `C = {0, 1} ⊆ Fin 3`. -/
private def witnessInC (_ : ℕ) (i : ℕ) : Bool :=
  if i == 0 then true else i == 1

/-- **Asymptotic Theorem 4.1 non-degenerate joint-hypothesis witness (`main.tex:451-453`)**:
exhibits a concrete growing-dimension parameter family (`N κ = 3`, `n κ = κ + 2`, `q κ = 3329`,
coalition `C κ = {0, 1}` of size `2 = N - 1`, centered-binomial PPT samplers via
`MLKEM.cbdResidues`, and distinct polynomial-time plaintexts `m₁ κ ≠ m₂ κ`) satisfying **every**
parameter, coalition, law-alignment, and uniform strict-PPT hypothesis of
`mphe_collusion_indistinguishable_of_decisionRingLWE` and
`mphe_collusion_guessingAdvantage_negligible` jointly. -/
theorem witness_asymptotic_theorem_4_1 :
    ∃ (C : (κ : ℕ) → Finset (Fin 3))
      (inC : ℕ → ℕ → Bool)
      (cbdLaw : (κ : ℕ) → PMF (CiphertextRing (κ + 2) 3329))
      (cbdSampler : ℕ → ProbComp (List ℕ))
      (m1 m2 : (κ : ℕ) → CiphertextRing (κ + 2) 3329),
      (∀ κ, (C κ).card = 2 ∧ (C κ).card ≤ 3 - 1) ∧
      (∀ κ (i : Fin 3), i ∈ C κ ↔ inC κ i.val = true) ∧
      (∀ κ, m1 κ ≠ m2 κ) ∧
      (∀ κ, ProbComp.eval (cbdSampler κ) =
        (cbdLaw κ).map fun x => polyResidues x.coeffs) ∧
      ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary ∧
      ComputableInPolyTime (fun κ : ℕ => κ + 2) encUnary encUnary ∧
      ComputableInPolyTime (fun _ : ℕ => 3329) encUnary encNat ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => inC p.1 p.2)
        (encPair encUnary encUnary) encBool ∧
      ComputableInPolyTime (fun κ => polyResidues (m1 κ).coeffs)
        encUnary (encList encNat) ∧
      ComputableInPolyTime (fun κ => polyResidues (m2 κ).coeffs)
        encUnary (encList encNat) ∧
      IsPPTOn encUnary (encList encNat) cbdSampler ∧
      (DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun κ => κ + 2) (fun _ => 3329)
          (fun κ => ringLWESecretLaw (cbdLaw κ))
          (fun κ => ringLWEErrorLaw1 (cbdLaw κ)) →
        DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) (fun κ => κ + 2) (fun _ => 3329)
          (fun κ => ringLWESecretLaw (cbdLaw κ))
          (fun κ => ringLWEErrorLaw2 (cbdLaw κ)) →
        ComputationallyIndistinguishable
          (collusionEncEnsemble (fun _ => 3) (fun κ => κ + 2) (fun _ => 3329) C inC
            cbdLaw cbdLaw cbdLaw cbdLaw m1)
          (collusionEncEnsemble (fun _ => 3) (fun κ => κ + 2) (fun _ => 3329) C inC
            cbdLaw cbdLaw cbdLaw cbdLaw m2) ∧
        ∀ (A : Cslib.Crypto.Distinguisher), IsPPT encBool A →
          Negligible (fun κ => Game.guessingAdvantage
            (collusionEnsembleHiddenBitGame
              (collusionEncEnsemble (fun _ => 3) (fun κ => κ + 2) (fun _ => 3329) C inC
                cbdLaw cbdLaw cbdLaw cbdLaw m1)
              (collusionEncEnsemble (fun _ => 3) (fun κ => κ + 2) (fun _ => 3329) C inC
                cbdLaw cbdLaw cbdLaw cbdLaw m2) A κ))) := by
  let C : (κ : ℕ) → Finset (Fin 3) := fun _ => {0, 1}
  have hNpos : ∀ _ : ℕ, 0 < (3 : ℕ) := fun _ => by decide
  have hCcard : ∀ κ, (C κ).card = 2 ∧ (C κ).card ≤ 3 - 1 := fun _ => by
    dsimp only [C]
    exact ⟨by decide, by decide⟩
  have hinC : ∀ κ (i : Fin 3), i ∈ C κ ↔ witnessInC κ i.val = true := by
    intro _ i
    dsimp only [C, witnessInC]
    fin_cases i <;> decide
  have hmne : ∀ κ, witnessMsg1 κ ≠ witnessMsg2 κ := by
    intro κ h
    have hc := congrFun (congrArg Negacyclic.coeffs h) ⟨0, by omega⟩
    simp only [witnessMsg1, witnessMsg2, coeffs_encodeBits,
      encodePolyMsg_apply, Bool.false_eq_true, ↓reduceIte, decide_true] at hc
    have hval := congrArg ZMod.val hc
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  have hLaw : ∀ κ, ProbComp.eval (witnessCBDSampler κ) =
      (witnessCBDLaw κ).map fun x => polyResidues x.coeffs := by
    intro κ
    rw [witnessCBDSampler, witnessCBDLaw, ProbComp.eval_map, BitString.eval_sampleList,
      PMF.map_comp]
    have hcbd := MLKEM.uniformList_map_cbdResidues (κ + 2) 3329 2
    simpa only [Function.comp_def, Negacyclic.coeffs_ofCoeffs] using hcbd
  have hNpoly : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary :=
    ComputableInPolyTime.const 3
  have hnpoly : ComputableInPolyTime (fun κ : ℕ => κ + 2) encUnary encUnary := by
    fun_prop
  have hqpoly : ComputableInPolyTime (fun _ : ℕ => 3329) encUnary encNat :=
    ComputableInPolyTime.const 3329
  have hinCpoly : ComputableInPolyTime (fun p : ℕ × ℕ => witnessInC p.1 p.2)
      (encPair encUnary encUnary) encBool := by
    unfold witnessInC
    have hSnd := ComputableInPolyTime.snd encUnary encUnary
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq hSnd (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.unary_beq hSnd (ComputableInPolyTime.const 1))
  have hm1poly : ComputableInPolyTime (fun κ => polyResidues (witnessMsg1 κ).coeffs)
      encUnary (encList encNat) := by
    have heq : (fun κ => polyResidues (witnessMsg1 κ).coeffs) =
        fun κ => (List.range (κ + 2)).map fun _ => 0 := by
      funext κ
      apply List.ext_getElem (by simp [polyResidues]) fun i h1 _ => ?_
      simp only [polyResidues, witnessMsg1, coeffs_encodeBits,
        encodePolyMsg_apply, Bool.false_eq_true, ↓reduceIte, ZMod.val_zero,
        List.getElem_ofFn, List.getElem_map]
    rw [heq]
    have hrange : ComputableInPolyTime (fun κ => List.range (κ + 2)) encUnary
        (encList encUnary) := by
      simpa only [Function.comp_def] using ComputableInPolyTime.range.comp hnpoly
    exact ComputableInPolyTime.mapWithInput (f := fun _ _ => 0) hrange
      (ComputableInPolyTime.const 0)
  have hm2poly : ComputableInPolyTime (fun κ => polyResidues (witnessMsg2 κ).coeffs)
      encUnary (encList encNat) := by
    have heq : (fun κ => polyResidues (witnessMsg2 κ).coeffs) =
        fun κ => (List.range (κ + 2)).map fun i => if i == 0 then 1664 else 0 := by
      funext κ
      apply List.ext_getElem (by simp [polyResidues]) fun i h1 _ => ?_
      simp only [polyResidues, witnessMsg2, coeffs_encodeBits,
        encodePolyMsg_apply, List.getElem_ofFn, List.getElem_map, List.getElem_range]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [decide_true, ↓reduceIte, beq_self_eq_true]
        rw [ZMod.val_natCast_of_lt (by omega)]
      · simp [hi0, beq_false_of_ne hi0]
    rw [heq]
    have hrange : ComputableInPolyTime (fun κ => List.range (κ + 2)) encUnary
        (encList encUnary) := by
      simpa only [Function.comp_def] using ComputableInPolyTime.range.comp hnpoly
    have hSnd := ComputableInPolyTime.snd encUnary encUnary
    have hterm : ComputableInPolyTime (fun p : ℕ × ℕ => if p.2 == 0 then 1664 else 0)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq hSnd (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const 1664)
        (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.mapWithInput (f := fun _ i => if i == 0 then 1664 else 0)
      hrange hterm
  have hsCBD : IsPPTOn encUnary (encList encNat) witnessCBDSampler :=
    isPPTOn_witnessCBDSampler
  refine ⟨C, witnessInC, witnessCBDLaw, witnessCBDSampler, witnessMsg1, witnessMsg2,
    hCcard, hinC, hmne, hLaw, hNpoly, hnpoly, hqpoly, hinCpoly, hm1poly, hm2poly, hsCBD,
    fun hRLWEKey hRLWECt => ?_⟩
  exact ⟨mphe_collusion_indistinguishable_of_decisionRingLWE
      (fun _ => 3) (fun κ => κ + 2) (fun _ => 3329) hNpos C (fun κ => (hCcard κ).2)
      witnessInC hinC witnessCBDLaw witnessCBDLaw witnessCBDLaw witnessCBDLaw
      witnessCBDSampler witnessCBDSampler witnessCBDSampler witnessCBDSampler
      hLaw hLaw hLaw hLaw witnessMsg1 witnessMsg2 hNpoly hnpoly hqpoly hinCpoly hm1poly hm2poly
      hsCBD hsCBD hsCBD hsCBD hRLWEKey hRLWECt,
    fun A hA => mphe_collusion_guessingAdvantage_negligible
      (fun _ => 3) (fun κ => κ + 2) (fun _ => 3329) hNpos C (fun κ => (hCcard κ).2)
      witnessInC hinC witnessCBDLaw witnessCBDLaw witnessCBDLaw witnessCBDLaw
      witnessCBDSampler witnessCBDSampler witnessCBDSampler witnessCBDSampler
      hLaw hLaw hLaw hLaw witnessMsg1 witnessMsg2 hNpoly hnpoly hqpoly hinCpoly hm1poly hm2poly
      hsCBD hsCBD hsCBD hsCBD hRLWEKey hRLWECt A hA⟩

end Papers.arxiv_2405_03775
