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

public import Papers.arxiv_2403_02543.DQMALowerState

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.AffineCubeInterpPoly
import Papers.arxiv_2403_02543.AffineCubeLDT
import Papers.arxiv_2403_02543.AffineCubeRREF
import Papers.arxiv_2403_02543.FiniteFieldInterp
import Papers.arxiv_2403_02543.PCPAlgebra
import Papers.arxiv_2403_02543.PCPNEXP
import Papers.arxiv_2403_02543.PCPOuterCodec
import Papers.arxiv_2403_02543.PDQMAFiber
import Papers.arxiv_2403_02543.ReversibleClean

/-!
# Completeness of `dqmaLowerVerifier` (`≥ 2 / 3`)

Proves that whenever the underlying constant-alphabet 2-query PCP has an accepting proof, the
honest multilinear-extension witness state causes `dqmaLowerVerifier` to accept with probability
at least `2 / 3` under every valid hidden-variable theory `T`.

## Main results

* `Papers.arxiv_2403_02543.dqmaLower_complete`: completeness (`≥ 2 / 3`) of `dqmaLowerVerifier`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode
open Turing.MultiTapeTM ComputableInPolyTime Matrix Finset Real
open scoped BigOperators

/-! ### Part 2: Completeness of `dqmaLowerVerifier` (`≥ 2 / 3`) -/

private theorem dqmaPostState_eq_of_eq_comp {K : ℕ} (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    {w₁ w₂ : Fin (fiberWitLen K N x.length) → Bool}
    {r₁ r₂ : Fin (fiberCoinsLen K C N x.length) → Bool}
    (h : dqmaPostState K V_pcp C N outStart x m w₁ r₁ =
      dqmaPostState K V_pcp C N outStart x m w₂ r₂) :
    w₁ = w₂ ∧ r₁ = r₂ := by
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have := congrFun h ⟨i.val, by omega⟩; simpa [dqmaPostState_apply, i.isLt] using this
  · have := congrFun h ⟨fiberWitLen K N x.length + j.val, by omega⟩
    have h1 : ¬ fiberWitLen K N x.length + j.val < fiberWitLen K N x.length := by omega
    have h2 : fiberWitLen K N x.length + j.val <
        fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by omega
    simp only [dqmaPostState_apply, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left] at this
    exact this

private theorem dqma_honest_accept_of_visit_all {K : ℕ} (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode) (x : List Bool)
    {p m : ℕ} (hp_eq : p = fiberPrime K N x.length) (hp_prime : p.Prime) [Fact p.Prime]
    (hKp : K ≤ p) (hNNp : N x.length + 1 < p) (hC_ge : V_pcp.coins x ≤ C x.length)
    (hWR_OS : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ outStart x.length)
    (hWR_le : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    (hOS_le : outStart x.length + fiberOutLen K N x.length ≤ m)
    (hb_lt : p < 2 ^ fiberElemBits K N x.length)
    (hqs_len : ∀ ρ, ρ.length = V_pcp.coins x → (V_pcp.queries (x, ρ)).length ≤ 2)
    (hqs_lt : ∀ ρ, ρ.length = V_pcp.coins x → ∀ q' ∈ V_pcp.queries (x, ρ), q' < 2 ^ N x.length)
    (pf : ℕ → Fin K) (r_c : Fin (fiberCoinsLen K C N x.length) → Bool)
    (hacc_ρ : V_pcp.accepts x pf ((List.ofFn r_c).take (V_pcp.coins x)) = true)
    (yOut : Fin (fiberOutLen K N x.length) → Bool)
    (hy0 : yOut ⟨0, by rw [fiberOutLen_eq]; omega⟩ = true)
    (e : Fin (N x.length) → ZMod p)
    (hU_wf : ∀ row ∈ buildFiberBasisNat K V_pcp p (fiberRandBits K N x.length) (N x.length) x
        ((List.ofFn r_c).take (V_pcp.coins x)) ((List.ofFn r_c).drop (C x.length)),
      row.1 < N x.length ∧ row.2.length = N x.length)
    (hU_eq : basisToZMod (N := N x.length) p
        (buildFiberBasisNat K V_pcp p (fiberRandBits K N x.length) (N x.length) x
          ((List.ofFn r_c).take (V_pcp.coins x)) ((List.ofFn r_c).drop (C x.length))) =
      rrefBasis [bitPoint (bitVecOfNat (N x.length)
          ((V_pcp.queries (x, (List.ofFn r_c).take (V_pcp.coins x))).getD 1 0)) -
        bitPoint (bitVecOfNat (N x.length)
          ((V_pcp.queries (x, (List.ofFn r_c).take (V_pcp.coins x))).getD 0 0)),
        listToVec p (extractDirsNat p (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r_c).drop (C x.length))).1,
        listToVec p (extractDirsNat p (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r_c).drop (C x.length))).2.1,
        listToVec p (extractDirsNat p (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r_c).drop (C x.length))).2.2.1,
        listToVec p (extractDirsNat p (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r_c).drop (C x.length))).2.2.2])
    (hU_le5 : (buildFiberBasisNat K V_pcp p (fiberRandBits K N x.length) (N x.length) x
      ((List.ofFn r_c).take (V_pcp.coins x)) ((List.ofFn r_c).drop (C x.length))).length ≤ 5)
    (z₀ : Fin (N x.length) → ZMod p)
    (hz₀_rep : canonRep (basisToZMod (N := N x.length) p
        (buildFiberBasisNat K V_pcp p (fiberRandBits K N x.length) (N x.length) x
          ((List.ofFn r_c).take (V_pcp.coins x)) ((List.ofFn r_c).drop (C x.length))))
      (bitPoint (bitVecOfNat (N x.length)
        ((V_pcp.queries (x, (List.ofFn r_c).take (V_pcp.coins x))).getD 0 0))) z₀ = (true, e))
    (hist : List (List Bool))
    (hyConst : dqmaYConstOk K C N outStart gen hashGen x hist = true) :
    let n := x.length
    let t0 := fiberCoinsLen K C N n + (gen x).length
    let L_sr := (dqmaLowerSuperRound K N outStart hashGen n).length
    let R_jug := dqmaJuggleRounds K N n
    let fHonest (z : Fin (N n) → ZMod p) : ZMod p :=
      MvPolynomial.eval z (multilinearExtension fun u : Fin (N n) → Bool =>
        ((pf (natOfBitVec u)).val : ZMod p))
    let toState (z : Fin (N n) → ZMod p) : Fin m → Bool :=
      dqmaPostState K V_pcp C N outStart x m (encZY hb_lt z (fHonest z)) r_c
    (∀ r : Fin (R_jug + 1), ∃ z : Fin (N n) → ZMod p,
      pdqmaOutVec K V_pcp C N x (encZY hb_lt z (fHonest z)) r_c = yOut ∧
      canonRep (basisToZMod (N := N n) p
        (buildFiberBasisNat K V_pcp p (fiberRandBits K N n) (N n) x
          ((List.ofFn r_c).take (V_pcp.coins x)) ((List.ofFn r_c).drop (C n))))
        (bitPoint (bitVecOfNat (N n)
          ((V_pcp.queries (x, (List.ofFn r_c).take (V_pcp.coins x))).getD 0 0))) z = (true, e) ∧
      hist.getD (t0 + r.val * L_sr) [] = List.ofFn (toState z)) →
    (∀ z : Fin (N n) → ZMod p,
      canonRep (basisToZMod (N := N n) p
        (buildFiberBasisNat K V_pcp p (fiberRandBits K N n) (N n) x
          ((List.ofFn r_c).take (V_pcp.coins x)) ((List.ofFn r_c).drop (C n))))
        (bitPoint (bitVecOfNat (N n)
          ((V_pcp.queries (x, (List.ofFn r_c).take (V_pcp.coins x))).getD 0 0))) z = (true, e) →
      ∃ r : Fin (R_jug + 1), hist.getD (t0 + r.val * L_sr) [] = List.ofFn (toState z)) →
    dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen (x, hist) = true := by
  intro n t0 L_sr R_jug fHonest toState hall hvis
  let b := fiberElemBits K N n
  let B := fiberRandBits K N n
  let NN := N n
  let W := fiberWitLen K N n
  let OS := outStart n
  let outL := fiberOutLen K N n
  have hp_pos : 0 < p := hp_prime.pos
  let ρ := (List.ofFn r_c).take (V_pcp.coins x)
  let dirs := extractDirsNat p B NN ((List.ofFn r_c).drop (C n))
  let v0 := listToVec (N := NN) p dirs.1
  let v1 := listToVec (N := NN) p dirs.2.1
  let v2 := listToVec (N := NN) p dirs.2.2.1
  let v3 := listToVec (N := NN) p dirs.2.2.2
  let qs := V_pcp.queries (x, ρ)
  let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
  let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
  let U_nat := buildFiberBasisNat K V_pcp p B NN x ρ ((List.ofFn r_c).drop (C n))
  let U := rrefBasis [w' - w, v0, v1, v2, v3]
  have hρ_len : ρ.length = V_pcp.coins x := by
    simp only [ρ, List.length_take, List.length_ofFn]
    exact Nat.min_eq_left (hC_ge.trans (by rw [fiberCoinsLen_eq]; omega))
  have hU_rref : IsRREF U := isRREF_rrefBasis _
  let S := (List.range (R_jug + 1)).map fun r => hist.getD (t0 + r * L_sr) []
  rw [dqmaLowerAcceptFn_eq]; dsimp only
  rw [← hp_eq]
  obtain ⟨zFirst, hzFirst_out, hzFirst_rep, hzFirst_eq⟩ := hall ⟨0, Nat.succ_pos _⟩
  have hs0_eq : S.getD 0 [] = List.ofFn (toState zFirst) := by
    dsimp only [S]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    simpa using hzFirst_eq
  have ⟨hρ0, hv0, _⟩ := dqmaPostState_drop_eq K V_pcp C N outStart x hC_ge hWR_le
    (encZY hb_lt zFirst (fHonest zFirst)) r_c
  have htake_z (z : Fin NN → ZMod p) :
      unpackRawUnaryList p b NN ((List.ofFn (encZY hb_lt z (fHonest z))).take (NN * b)) =
        List.ofFn fun i => (z i).val := by
    have hdec := decodeSampleZY_encZY_append hb_lt z (fHonest z) []
    rw [List.append_nil] at hdec; exact congrArg Prod.fst hdec
  have hvec_z (z : Fin NN → ZMod p) :
      listToVec (N := NN) p (unpackRawUnaryList p b NN
        ((List.ofFn (encZY hb_lt z (fHonest z))).take (NN * b))) = z := by
    rw [htake_z z]; funext i; simp only [listToVec_apply]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, ZMod.natCast_zmod_val]
  have hok0 : (S.getD 0 []).getD OS false = true := by
    have hOS_lt_m : OS < m := by
      have : 1 ≤ outL := by dsimp only [outL]; rw [fiberOutLen_eq]; omega
      dsimp only [OS, outL, n] at *; omega
    rw [hs0_eq, List.getD_eq_getElem _ _ (by simp [hOS_lt_m]), List.getElem_ofFn]
    have h0 := dqmaPostState_out_eq K V_pcp C N outStart x hWR_OS hOS_le
      (encZY hb_lt zFirst (fHonest zFirst)) r_c 0 (by rw [fiberOutLen_eq]; omega)
    simpa only [toState, Nat.add_zero] using h0.trans ((congrFun hzFirst_out ⟨0, by
      rw [fiberOutLen_eq]; omega⟩).trans hy0)
  have he_drop : (((S.getD 0 []).drop (OS + 1)).take (NN * b)) =
      ((pdqmaOutBits K V_pcp C N x (encZY hb_lt zFirst (fHonest zFirst)) r_c).drop 1).take
        (NN * b) := by
    have hlen_o : (pdqmaOutBits K V_pcp C N x (encZY hb_lt zFirst (fHonest zFirst)) r_c).length =
        outL := (pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge _ r_c).2.2.2.2.2
    have houtL_eq : 1 + NN * b = outL := rfl
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hs0_eq, List.length_ofFn, hlen_o]
      dsimp only [OS, outL, n] at *; omega
    · intro i hi _
      simp only [List.length_take, List.length_drop, hs0_eq, List.length_ofFn] at hi
      have hilt : i < NN * b := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hi_m : OS + 1 + i < m := by omega
      have hi_m' : OS + (1 + i) < m := by omega
      simp only [List.getElem_take, List.getElem_drop, hs0_eq, List.getElem_ofFn]
      have hk := dqmaPostState_out_eq K V_pcp C N outStart x hWR_OS hOS_le
        (encZY hb_lt zFirst (fHonest zFirst)) r_c (1 + i) (by change 1 + i < outL; omega)
      have hidx : (⟨OS + 1 + i, hi_m⟩ : Fin m) = ⟨OS + (1 + i), hi_m'⟩ :=
        Fin.ext (Nat.add_assoc OS 1 i)
      dsimp only [toState]; rw [hidx, hk, List.getD_eq_getElem _ _ (by rw [hlen_o]; omega)]
  have he_eq_nat : unpackRawUnaryList p b NN (((S.getD 0 []).drop (OS + 1)).take (NN * b)) =
      (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
        (unpackRawUnaryList p b NN
          ((List.ofFn (encZY hb_lt zFirst (fHonest zFirst))).take (NN * b)))).2 := by
    rw [he_drop]
    exact (pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge _ r_c).2.2.2.2.1
  have he_ok : (unpackRawUnaryList p b NN (((S.getD 0 []).drop (OS + 1)).take (NN * b))).all
      (fun a => decide (a < p)) = true := by
    rw [he_eq_nat, List.all_eq_true]; intro a ha; simp [canonRepNat_mem_lt hp_pos _ _ _ a ha]
  have he_vec : listToVec (N := NN) p
      (unpackRawUnaryList p b NN (((S.getD 0 []).drop (OS + 1)).take (NN * b))) = e := by
    rw [he_eq_nat]
    have hcr := canonRepNat_eq_canonRep (N := NN) (p := p) U_nat hU_wf
      (length_queryToFieldVec NN (qs.getD 0 0))
      (length_unpackRawUnaryList p b NN
        ((List.ofFn (encZY hb_lt zFirst (fHonest zFirst))).take (NN * b)))
    rw [listToVec_queryToFieldVec, hvec_z zFirst] at hcr
    rw [hcr.2]; exact congrArg Prod.snd hzFirst_rep
  have hdec_toState (z : Fin NN → ZMod p) :
      decodeSampleZY p b NN (List.ofFn (toState z)) =
        (List.ofFn fun i => (z i).val, (fHonest z).val) := by
    have hsplit : List.ofFn (toState z) =
        List.ofFn (encZY hb_lt z (fHonest z)) ++ (List.ofFn (toState z)).drop W := by
      have htk := (dqmaPostState_drop_eq K V_pcp C N outStart x hC_ge hWR_le
        (encZY hb_lt z (fHonest z)) r_c).2.2
      exact (List.take_append_drop W _).symm.trans (congrArg (· ++ _) htk)
    rw [hsplit]; exact decodeSampleZY_encZY_append hb_lt z (fHonest z) _
  let zyList := S.map (decodeSampleZY p b NN)
  have hzy_ok : ∀ zy ∈ zyList, zy.1.length = NN ∧ (∀ a ∈ zy.1, a < p) ∧ zy.2 < p := by
    intro zy hzy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hzy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨z, _, _, hseq⟩ := hall ⟨r, List.mem_range.mp hr⟩
    rw [hseq, hdec_toState z]
    refine ⟨by simp, fun a ha => ?_, ZMod.val_lt _⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact ZMod.val_lt _
  have hsamples_ok : allSamplesInRange p zyList = true := by
    rw [allSamplesInRange_eq]; rw [List.all_eq_true]; intro zy hzy
    have ⟨_, hza, hzy2⟩ := hzy_ok zy hzy
    rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun a ha => decide_eq_true (hza a ha), hzy2⟩
  have ⟨hbuilt_iff, hbuilt_val⟩ := pdqmaBuildTable_spec (c0 := 1) U_nat hU_le5 hU_wf
    (queryToFieldVec NN (qs.getD 0 0))
    (unpackRawUnaryList p b NN (((S.getD 0 []).drop (OS + 1)).take (NN * b)))
    (length_queryToFieldVec _ _) (length_unpackRawUnaryList _ _ _ _) zyList hzy_ok
  rw [listToVec_queryToFieldVec, he_vec] at hbuilt_iff hbuilt_val
  have hfilt_info (t : Fin (U_nat.length + 1) → ZMod p) (htne : t (Fin.last U_nat.length) ≠ 0) :
      let zPt := pointOfCoords (basisToZMod (N := NN) p U_nat) w e
        (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
          (congrArg (· + 1) (basisToZMod_length U_nat hU_wf))⟩)
      let hits := zyList.filter fun zy => decide (listToVec (N := NN) p zy.1 = zPt)
      1 ≤ hits.length ∧ ∀ zy ∈ hits, zy.2 = (fHonest zPt).val := by
    intro zPt hits
    have hzPt_rep : canonRep (basisToZMod (N := NN) p U_nat) w zPt = (true, e) := by
      have hU_eq' : basisToZMod (N := NN) p U_nat = U := hU_eq
      have hlenU : U.length = U_nat.length := by
        rw [← hU_eq', basisToZMod_length U_nat hU_wf]
      have hgen : ∀ (U₁ U₂ : List (Fin NN × (Fin NN → ZMod p))) (h : U₁ = U₂)
          (g : Fin (U₁.length + 1) → ZMod p),
          pointOfCoords U₁ w e g =
            pointOfCoords U₂ w e (fun i =>
              g ⟨i.val, lt_of_lt_of_eq i.isLt
                (congrArg (· + 1) (congrArg List.length h.symm))⟩) := by rintro _ _ rfl _; rfl
      have hz₀_U : canonRep U w z₀ = (true, e) := by rw [← hU_eq']; exact hz₀_rep
      rw [hU_eq']
      have hpt : zPt = pointOfCoords U w e
          (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) hlenU)⟩) :=
        hgen _ _ hU_eq' _
      rw [hpt]
      exact canonRep_pointOfCoords hU_rref w z₀ hz₀_U _
        (by simpa [Fin.last, hlenU] using htne)
    obtain ⟨rHit, hrHit⟩ := hvis zPt hzPt_rep
    have hmem_hit : (List.ofFn fun i => (zPt i).val, (fHonest zPt).val) ∈ hits := by
      refine List.mem_filter.mpr ⟨?_, decide_eq_true ?_⟩
      · rw [← hdec_toState zPt]
        exact List.mem_map.mpr ⟨List.ofFn (toState zPt),
          hrHit ▸ List.mem_map.mpr ⟨rHit.val, List.mem_range.mpr rHit.isLt, rfl⟩, rfl⟩
      · funext i; simp only [listToVec_apply]
        rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, ZMod.natCast_zmod_val]
    refine ⟨List.length_pos_of_mem hmem_hit, fun zy hzy => ?_⟩
    obtain ⟨hmem, hdec⟩ := List.mem_filter.mp hzy
    rw [decide_eq_true_eq] at hdec
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨z, _, _, hseq⟩ := hall ⟨r, List.mem_range.mp hr⟩
    rw [hseq, hdec_toState z] at hdec ⊢
    have hzv : listToVec (N := NN) p (List.ofFn fun i => (z i).val) = z := by
      funext i; simp only [listToVec_apply]
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact i.isLt),
        List.getElem_ofFn, ZMod.natCast_zmod_val]
    rw [hzv] at hdec; dsimp only; rw [hdec]
  have hbuilt1 : (pdqmaBuildTable p 1 U_nat (queryToFieldVec NN (qs.getD 0 0))
      (unpackRawUnaryList p b NN (((S.getD 0 []).drop (OS + 1)).take (NN * b))) zyList).1 =
        true := by
    rw [hbuilt_iff]; intro t htne
    have ⟨hc, hsame⟩ := hfilt_info t htne
    exact ⟨hc, fun zy₁ h1 zy₂ h2 => (hsame zy₁ h1).trans (hsame zy₂ h2).symm⟩
  have htab_eq : ∀ (t : Fin (U_nat.length + 1) → ZMod p), t (Fin.last U_nat.length) ≠ 0 →
      (((pdqmaBuildTable p 1 U_nat (queryToFieldVec NN (qs.getD 0 0))
          (unpackRawUnaryList p b NN (((S.getD 0 []).drop (OS + 1)).take (NN * b))) zyList).2.getD
        (gridIdx p fun i => ⟨(t i).val, ZMod.val_lt _⟩) 0 : ℕ) : ZMod p) =
      fHonest (pointOfCoords (basisToZMod (N := NN) p U_nat) w e
        (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
          (congrArg (· + 1) (basisToZMod_length U_nat hU_wf))⟩)) := by
    intro t htne
    have ⟨hc, hsame⟩ := hfilt_info t htne
    dsimp only [w, NN, n] at hc hsame
    rw [hbuilt_val t htne, List.getD_eq_getElem _ _ (by omega),
      hsame _ (List.getElem_mem (by omega)), ZMod.natCast_zmod_val]
  have hcons := fiber_honest_completeness hK hKp hNNp V_pcp x ρ
    (hqs_len ρ hρ_len) (hqs_lt ρ hρ_len) pf hacc_ρ v0 v1 v2 v3 e
  have hiff := (table_agree_fiberConsGood_iff hK V_pcp x ρ v0 v1 v2 v3 e fHonest
    U_nat hU_le5 hU_wf hU_eq _ htab_eq).mpr hcons
  have hρ0' : ((S.getD 0 []).drop W).take (min (C x.length) (V_pcp.coins x)) = ρ := by
    rw [hs0_eq]; exact hρ0
  have hU_simp : buildFiberBasisNat K V_pcp p B NN x ρ ((S.getD 0 []).drop (W + C n)) = U_nat := by
    rw [hs0_eq]; dsimp only [U_nat, B, NN, n]
    rw [buildFiberBasisNat_eq, buildFiberBasisNat_eq, hp_eq, hv0]
  have hrew : ∀ (ρ' : List Bool), ρ' = ρ → ∀ (U' : List (ℕ × List ℕ)), U' = U_nat →
      let eRaw := unpackRawUnaryList p b NN (((S.getD 0 []).drop (OS + 1)).take (NN * b))
      let qs' := V_pcp.queries (x, ρ')
      let w' := queryToFieldVec NN (qs'.getD 0 0)
      let w2' := queryToFieldVec NN (qs'.getD 1 0)
      let tab := pdqmaBuildTable p 1 U' w' eRaw zyList
      let extTab := extFromUnitsNat p U'.length tab.2
      let valW := extTab.getD 0 0
      let idxW' := idxOfWPrimeNat p U' w' w2'
      let valW' := extTab.getD idxW' 0
      let ans := evalTwoFin K hK qs' valW valW'
      (dqmaYConstOk K C N outStart gen hashGen x hist && (S.getD 0 []).getD OS false &&
        eRaw.all (fun a => decide (a < p)) && allSamplesInRange p zyList && tab.1 &&
        checkLowDegOnPuncturedNat p U'.length NN tab.2 &&
        decide (valW < K) && decide (valW' < K) && V_pcp.verdict ((x, ρ'), ans)) = true := by
    intro ρ' hρ' U' hU'; dsimp only
    rw [hρ', hU', show V_pcp.queries (x, ρ) = qs from rfl, hyConst, hok0, he_ok, hsamples_ok,
      hbuilt1, hiff.1, decide_eq_true hiff.2.1, decide_eq_true hiff.2.2.1, hiff.2.2.2]
    rfl
  exact hrew (((S.getD 0 []).drop W).take (min (C x.length) (V_pcp.coins x))) hρ0'
    (buildFiberBasisNat K V_pcp p B NN x
      (((S.getD 0 []).drop W).take (min (C x.length) (V_pcp.coins x)))
      ((S.getD 0 []).drop (W + C n))) (by rw [hρ0', hU_simp])

private theorem norm_castQubits_comp {m₁ m₂ : ℕ} (h : m₁ = m₂) (ψ : Qubits m₁) :
    ‖(h ▸ ψ : Qubits m₂)‖ = ‖ψ‖ := by
  subst h; rfl

private theorem acceptProb_eq_of_fields_comp (V : DQPVerifier) (T : HiddenVariableTheory)
    (x : List Bool) {W anc m : ℕ}
    (hW : V.witnessLength x.length = W)
    (hAnc : V.ancillaLength x.length = anc)
    (hm : W + anc = m)
    {gs : List DQPGate} (hgs : V.gates x = gs)
    {acc : List Bool × List (List Bool) → Bool} (hacc : V.accept = acc)
    (φ : Qubits W) :
    V.acceptProb T x (hW.symm ▸ φ) =
      ∑ h : Fin (gs.length + 1) → Fin (2 ^ m),
        if acc (x, DQPVerifier.decodeHistory m (gs.length + 1) h) then
          hiddenVariableHistoryProb T m gs (hm ▸ witnessInitState (anc := anc) φ) h
        else 0 := by
  subst hW; subst hAnc; subst hm; subst hgs; subst hacc; rfl

private theorem stateAt_cast_dqmaInit {K : ℕ} (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) (gs : List DQPGate) (t : ℕ)
    (φ : Qubits (fiberWitLen K N x.length)) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (ψ : Qubits m₁) (h : stateAt m₁ gs ψ t = dqmaInitState K V_pcp C N outStart x m₁ φ) :
    stateAt m₂ gs (hm ▸ ψ) t = dqmaInitState K V_pcp C N outStart x m₂ φ := by
  subst hm; exact h

theorem dqmaLower_complete {K : ℕ} (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (hV_pt : V_pcp.PolyTime encBits (encFin K))
    (C N outStart hashOutStart : ℕ → ℕ) (gen hashGen : List Bool → List GateCode)
    (hC_pt : ComputableInPolyTime C encUnary encUnary)
    (hN_pt : ComputableInPolyTime N encUnary encUnary)
    (hOS_pt : ComputableInPolyTime outStart encUnary encUnary)
    (hHOS_pt : ComputableInPolyTime hashOutStart encUnary encUnary)
    (hgen_pt : ComputableInPolyTime gen encBits (encList encGateCode))
    (hHgen_pt : ComputableInPolyTime hashGen encBits (encList encGateCode))
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + fiberOutLen K N x.length ≤ W → IsClassical W (gen x))
    (hgen_sem : ∀ (x : List Bool) (W : ℕ), outStart x.length + fiberOutLen K N x.length ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, fiberInLen K C N x.length ≤ p → p < outStart x.length → readBit X p = false) →
      let inp := (List.range (fiberInLen K C N x.length)).map (readBit X)
      ∀ p, readBit (classicalRun (gen x) X) p =
        if outStart x.length ≤ p ∧ p < outStart x.length + fiberOutLen K N x.length then
          readBit X p ^^ (fiberMapBits K V_pcp C N (x.length, inp ++ x)).getD
            (p - outStart x.length) false
        else readBit X p)
    (hHOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hHcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (hHtgt : ∀ x c, c ∈ hashGen x → hashInLen x.length ≤ target c)
    (hHsem : ∀ (xLen k W : ℕ),
      let n := xLen + k
      hashOutStart n + n ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, hashInLen n ≤ p → p < hashOutStart n → readBit X p = false) →
      (∀ p, xLen ≤ p → p < n → readBit X p = false) →
      let xBits := (List.range xLen).map (readBit X)
      let seedBits := (List.range (6 * gfHalfDeg n)).map fun j => readBit X (n + j)
      ∀ p, readBit (classicalRun (hashGen (hashParamBits xLen k)) X) p =
        if hashOutStart n ≤ p ∧ p < hashOutStart n + k then
          readBit X p ^^
            (gfHash3Bits (gfHalfDeg n) k seedBits xBits).getD (p - hashOutStart n) false
        else readBit X p)
    (T : HiddenVariableTheory) (hT : IsValidHiddenVariableTheory T)
    (x : List Bool) (hC_ge : V_pcp.coins x ≤ C x.length) (hN6 : 6 ≤ N x.length)
    (hqs_len : ∀ ρ, ρ.length = V_pcp.coins x → (V_pcp.queries (x, ρ)).length ≤ 2)
    (hqs_lt : ∀ ρ, ρ.length = V_pcp.coins x → ∀ q ∈ V_pcp.queries (x, ρ), q < 2 ^ N x.length)
    (pf : ℕ → Fin K) (hpf : 1 ≤ V_pcp.acceptProb x pf) :
    let V := dqmaLowerVerifier K hK V_pcp hV_pt C N outStart hashOutStart gen hashGen
      hC_pt hN_pt hOS_pt hHOS_pt hgen_pt hHgen_pt hOS_ge hgen_cls hHOS_ge hHcls
    ∃ φ : Qubits (V.witnessLength x.length), ‖φ‖ = 1 ∧ (2 / 3 : ℝ) ≤ V.acceptProb T x φ := by
  intro V
  classical
  rcases hT with ⟨hM, hI, _⟩
  obtain ⟨p, hp_eq⟩ : ∃ p, p = fiberPrime K N x.length := ⟨_, rfl⟩
  let b := fiberElemBits K N x.length
  let B := fiberRandBits K N x.length
  let NN := N x.length
  let W := fiberWitLen K N x.length
  let R := fiberCoinsLen K C N x.length
  let OS := outStart x.length
  let outL := fiberOutLen K N x.length
  let ancStart := OS + outL
  let idx0 : Fin outL := ⟨0, by dsimp only [outL]; rw [fiberOutLen_eq]; omega⟩
  let m := dqmaTotalWidth K N outStart hashOutStart x.length
  let gs := dqmaLowerGates K C N outStart gen hashGen x
  let t0 := R + (gen x).length
  let L_conf := (dqmaLowerConfBlock K N outStart hashGen x.length).length
  let L_jug := (dqmaLowerJuggleStep K N outStart hashGen x.length).length
  let L_sr := (dqmaLowerSuperRound K N outStart hashGen x.length).length
  let R_jug := dqmaJuggleRounds K N x.length
  have ⟨hp_prime, hKp, hp_large, hp_deg_ge⟩ := hp_eq ▸ fiberPrime_spec K N x.length
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hb_lt : p < 2 ^ b := hp_eq ▸ fiberPrime_lt_two_pow_elemBits K N x.length
  have hNNp : NN + 1 < p := by omega
  have hOS_in : W + R + x.length + 1 ≤ OS := hOS_ge x.length
  have hm_def : m = ancStart +
      (hashOutStart (W + dqmaHashK K N x.length) + (W + dqmaHashK K N x.length)) +
      (hashOutStart (b + (b + 1)) + (b + (b + 1))) :=
    dqmaTotalWidth_eq K N outStart hashOutStart x.length
  have hW_le : W ≤ m := by dsimp only [ancStart] at hm_def; omega
  have hWR_le : W + R ≤ m := by dsimp only [ancStart] at hm_def; omega
  have hOS_le : OS + outL ≤ m := by dsimp only [ancStart] at hm_def; omega
  have hNb_W : NN * b + b = W := by
    have : W = (NN + 1) * b := rfl
    rw [Nat.succ_mul] at this; exact this.symm
  have hacc_all : ∀ ρ : List Bool, ρ.length = V_pcp.coins x → V_pcp.accepts x pf ρ = true :=
    (V_pcp.one_le_acceptProb_iff x pf).mp hpf
  let P_mle : MvPolynomial (Fin NN) (ZMod p) :=
    multilinearExtension fun u : Fin NN → Bool => ((pf (natOfBitVec u)).val : ZMod p)
  let fHonest (z : Fin NN → ZMod p) : ZMod p := MvPolynomial.eval z P_mle
  let encHonest (z : Fin NN → ZMod p) : Fin W → Bool := encZY hb_lt z (fHonest z)
  have hencH_inj : Function.Injective encHonest := fun z₁ z₂ h =>
    (Prod.mk.inj (encZY_injective hb_lt h)).1
  let invNorm : ℂ := ((Real.sqrt ((p : ℝ) ^ NN))⁻¹ : ℝ)
  have hinv_prod_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R * invNorm ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero
      (Real.sqrt_ne_zero'.mpr (by norm_num)))))
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))))
  let φ : Qubits W := invNorm • ∑ z : Fin NN → ZMod p, ket (encHonest z)
  have hφ_on (z : Fin NN → ZMod p) : φ.ofLp (encHonest z) = invNorm := by
    dsimp only [φ]
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, ket_apply]
    rw [Finset.sum_eq_single z (fun z₁ _ hne => ite_eq_right_of_eq_false _ _ (eq_false fun h =>
      hne (hencH_inj h.symm))) (fun h => absurd (Finset.mem_univ _) h),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  have hφ_on_sq (z : Fin NN → ZMod p) : ‖φ.ofLp (encHonest z)‖ ^ 2 = 1 / (p : ℝ) ^ NN := by
    rw [hφ_on z]; dsimp only [invNorm]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by positivity), one_div]
  have hφ_off (wBits : Fin W → Bool) (hnot : ¬ ∃ z, encHonest z = wBits) : φ.ofLp wBits = 0 := by
    dsimp only [φ]
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, ket_apply]
    rw [Finset.sum_eq_zero fun z _ => ite_eq_right_of_eq_false _ _ (eq_false fun h =>
      hnot ⟨z, h.symm⟩), mul_zero]
  have hφ_unit : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : (∑ wBits : Fin W → Bool, ‖φ.ofLp wBits‖ ^ 2) =
          ∑ wBits ∈ Finset.univ.image encHonest, ‖φ.ofLp wBits‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun wBits _ hnot => ?_
        have hnex : ¬ ∃ z, encHonest z = wBits := fun ⟨z, hz⟩ =>
          hnot (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩)
        rw [hφ_off wBits hnex, norm_zero, zero_pow two_ne_zero]
      rw [hsub, Finset.sum_image (fun a _ b _ h => hencH_inj h)]
      simp_rw [hφ_on_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, nsmul_eq_mul, Nat.cast_pow, mul_one_div]
      exact div_self (pow_ne_zero NN (Nat.cast_ne_zero.mpr hp_pos.ne'))
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg φ])
  refine ⟨φ, hφ_unit, ?_⟩
  have hex_ψ₀ : ∃ ψ₀ : Qubits m,
      ‖ψ₀‖ = 1 ∧
      V.acceptProb T x φ =
        (∑ h : Fin (gs.length + 1) → Fin (2 ^ m),
          if dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
              (x, DQPVerifier.decodeHistory m (gs.length + 1) h) then
            hiddenVariableHistoryProb T m gs ψ₀ h
          else 0) ∧
      stateAt m gs ψ₀ t0 = dqmaInitState K V_pcp C N outStart x m φ := by
    have hm_eq : W + (m - W) = m := Nat.add_sub_of_le hW_le
    refine ⟨hm_eq ▸ witnessInitState (anc := m - W) φ, ?_, ?_, ?_⟩
    · exact (norm_castQubits_comp hm_eq _).trans (by rw [norm_witnessInitState, hφ_unit])
    · have hW_eq : V.witnessLength x.length = W := rfl
      have hAnc_eq : V.ancillaLength x.length = m - W := rfl
      have hgs_eq : V.gates x = gs := rfl
      have hacc_fn : V.accept = dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen := rfl
      exact acceptProb_eq_of_fields_comp V T x hW_eq hAnc_eq hm_eq hgs_eq hacc_fn φ
    · have h1 := stateAt_dqmaLowerGates_init (hashOutStart := hashOutStart) (hashGen := hashGen)
        V_pcp hOS_ge hgen_cls hgen_sem x φ
      dsimp only at h1
      have h1' : stateAt (W + (m - W)) gs (witnessInitState (anc := m - W) φ) t0 =
          dqmaInitState K V_pcp C N outStart x (W + (m - W)) φ := by
        dsimp only [W, m, gs, t0, R]; exact h1
      exact stateAt_cast_dqmaInit V_pcp C N outStart x gs t0 φ hm_eq _ h1'
  obtain ⟨ψ₀, hψ₀_unit, hacc_eq, hst_init⟩ := hex_ψ₀
  rw [hacc_eq]
  have hst_sample (r : ℕ) (hr : r ≤ R_jug) : stateAt m gs ψ₀ (t0 + r * L_sr) =
      dqmaInitState K V_pcp C N outStart x m φ := by
    rw [stateAt_dqmaLowerGates_sample (gen := gen) (hashOutStart := hashOutStart)
      hOS_ge hHOS_ge hHcls x ψ₀ hr, hst_init]
  have hst_afterConf (r : ℕ) (hr : r ≤ R_jug) : stateAt m gs ψ₀ (t0 + r * L_sr + L_conf) =
      dqmaInitState K V_pcp C N outStart x m φ := by
    rw [stateAt_dqmaLowerGates_afterConf (gen := gen) (hashOutStart := hashOutStart)
      hOS_ge hHOS_ge hHcls x ψ₀ hr, hst_init]
  have hsupp_honest (s : Fin m → Bool)
      (hne : (dqmaInitState K V_pcp C N outStart x m φ).ofLp s ≠ 0) :
      ∃ (z : Fin NN → ZMod p) (r_c : Fin R → Bool),
        s = dqmaPostState K V_pcp C N outStart x m (encHonest z) r_c := by
    rw [dqmaInitState_apply K V_pcp C N outStart x hWR_le] at hne
    split_ifs at hne with hex
    · set w₀ := hex.choose.1
      set r_c := hex.choose.2
      have hspec : dqmaPostState K V_pcp C N outStart x m w₀ r_c = s := hex.choose_spec
      have hφ_ne : φ.ofLp w₀ ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have hexz : ∃ z, encHonest z = w₀ := by
        by_contra hno; exact hφ_ne (hφ_off w₀ hno)
      obtain ⟨z, hz⟩ := hexz
      exact ⟨z, r_c, by rw [hz]; exact hspec.symm⟩
    · exact absurd rfl hne
  -- Step A: every positive-probability history passes `dqmaYConstOk`!
  have hyConst_of_pos (h : Fin (gs.length + 1) → Fin (2 ^ m))
      (hpos : 0 < hiddenVariableHistoryProb T m gs ψ₀ h) :
      dqmaYConstOk K C N outStart gen hashGen x (DQPVerifier.decodeHistory m (gs.length + 1) h) =
        true := by
    rw [dqmaYConstOk_eq]; dsimp only
    rw [List.all_eq_true]; intro r hr_mem
    have hr : r ≤ R_jug := Nat.lt_succ_iff.mp (List.mem_range.mp hr_mem)
    rw [List.all_eq_true]; intro j hj_mem
    have hj : j < dqmaConfSweeps K N x.length := List.mem_range.mp hj_mem
    rw [List.all_eq_true]; intro off hoff_mem
    obtain ⟨idx, rfl⟩ := (mem_dqmaSweepOffsets_iff K N outStart hashGen x.length off).mp hoff_mem
    rw [decide_eq_true_eq]
    set swLen := (escapeSweep hashGen (NN * b) b ancStart).length
    set t1 := t0 + r * L_sr
    set t2 := t1 + j * swLen + escapeSweepOffset hashGen (NN * b) b ancStart idx.val
    have hidx_le : idx.val ≤ 8 * b := Nat.lt_succ_iff.mp idx.isLt
    have hoff_le : escapeSweepOffset hashGen (NN * b) b ancStart idx.val ≤ swLen :=
      escapeSweepOffset_le_length _ _ _ _ hidx_le
    have hrel_le : j * swLen + escapeSweepOffset hashGen (NN * b) b ancStart idx.val ≤ L_conf := by
      dsimp only [L_conf, swLen, NN, b, ancStart, OS, outL]
      rw [dqmaLowerConfBlock_eq, length_repeatCircuit]
      have : (j + 1) * (escapeSweep hashGen (N x.length * fiberElemBits K N x.length)
            (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length)).length ≤
          dqmaConfSweeps K N x.length *
            (escapeSweep hashGen (N x.length * fiberElemBits K N x.length)
              (fiberElemBits K N x.length) (outStart x.length + fiberOutLen K N x.length)).length :=
        Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at this
      dsimp only [swLen, NN, b, ancStart, OS, outL] at hoff_le
      omega
    have ht2_le : t2 ≤ gs.length := by
      have h1 : t0 + r * L_sr + L_conf ≤ gs.length := by
        dsimp only [gs, L_sr, L_conf, t0, R, R_jug]
        rw [dqmaLowerGates_eq]
        simp only [List.length_append, length_hadamardSeq, codesToDQPGates_eq, List.length_map,
          length_repeatCircuit]
        have : r * (dqmaLowerSuperRound K N outStart hashGen x.length).length ≤
            dqmaJuggleRounds K N x.length *
              (dqmaLowerSuperRound K N outStart hashGen x.length).length :=
          Nat.mul_le_mul_right _ hr
        omega
      omega
    have ht1_le : t1 ≤ t2 := by omega
    have hs1 := hvHistoryProb_pos_mem_supp hM m gs hψ₀_unit h hpos ⟨t1, by omega⟩
    have hs2 := hvHistoryProb_pos_mem_supp hM m gs hψ₀_unit h hpos ⟨t2, by omega⟩
    rw [hst_sample r hr] at hs1
    rw [stateAt_dqmaLowerGates_confSubround (hashOutStart := hashOutStart) hOS_ge hHOS_ge hHcls x
      ψ₀ hr hj hidx_le, hst_init] at hs2
    obtain ⟨z1, r1, hz1⟩ := hsupp_honest _ fun h0 => by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hs1; exact lt_irrefl 0 hs1
    obtain ⟨z2, r2, hz2⟩ := hsupp_honest _ fun h0 => by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hs2; exact lt_irrefl 0 hs2
    let Bz : Set (Fin (2 ^ m)) :=
      {i | ∀ w : Fin m, (w.val < NN * b ∨ (W ≤ w.val ∧ w.val < ancStart)) →
        (BitString.equivFin m).symm i w = (BitString.equivFin m).symm (h ⟨t1, by omega⟩) w}
    have hBz_iff := hvHistoryProb_pos_block_preserve hI m gs hψ₀_unit h hpos ht1_le ht2_le Bz
      fun s hs1' hs2' => by
        have hrel : s - t1 < L_conf := by omega
        have hBz_inv : ∀ (t : Fin (dqmaTotalWidth K N outStart hashOutStart x.length)),
            ((N x.length * fiberElemBits K N x.length ≤ t.val ∧
              t.val < N x.length * fiberElemBits K N x.length + fiberElemBits K N x.length) ∨
              outStart x.length + fiberOutLen K N x.length ≤ t.val) →
            ∀ z : Fin (dqmaTotalWidth K N outStart hashOutStart x.length) → Bool,
              BitString.equivFin _ z ∈ Bz ↔
                BitString.equivFin _ (Function.update z t (!z t)) ∈ Bz := by
          intro t ht z
          change (∀ w : Fin m, (w.val < NN * b ∨ (W ≤ w.val ∧ w.val < ancStart)) →
              (BitString.equivFin m).symm (BitString.equivFin m z) w =
                (BitString.equivFin m).symm (h ⟨t1, by omega⟩) w) ↔
            (∀ w : Fin m, (w.val < NN * b ∨ (W ≤ w.val ∧ w.val < ancStart)) →
              (BitString.equivFin m).symm (BitString.equivFin m (Function.update z t (!z t))) w =
                (BitString.equivFin m).symm (h ⟨t1, by omega⟩) w)
          simp only [Equiv.symm_apply_apply]
          refine forall_congr' fun w => imp_congr_right fun hw => ?_
          have hne : w ≠ t := Fin.ne_of_val_ne (by
            dsimp only [NN, b, W, ancStart, OS, outL] at hNb_W hw ⊢
            omega)
          rw [Function.update_of_ne hne]
        obtain ⟨hlt, hblk⟩ := isMatrixBlock_dqmaLowerGates_confBlock (hashOutStart := hashOutStart)
          hOS_ge hHOS_ge hHcls x (B := Bz) hBz_inv hr hrel
        have hidx_s : t0 + r * L_sr + (s - t1) = s := by omega
        have hgs_eq_s : gs[s]'(by omega) =
            (dqmaLowerGates K C N outStart gen hashGen x)[fiberCoinsLen K C N x.length +
              (gen x).length + r * (dqmaLowerSuperRound K N outStart hashGen x.length).length +
              (s - t1)]'hlt := by
          congr 1; dsimp only [t0, R, L_sr] at hidx_s; exact hidx_s.symm
        simpa only [hgs_eq_s] using hblk
    have h2_in : h ⟨t2, by omega⟩ ∈ Bz := hBz_iff.mp (fun _ _ => rfl)
    have hz_eq : z2 = z1 := by
      have htake12 : (List.ofFn (encHonest z2)).take (NN * b) =
          (List.ofFn (encHonest z1)).take (NN * b) := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.length_take, List.length_ofFn] at hi
        have hiNb : i < NN * b := lt_of_lt_of_le hi (Nat.min_le_left _ _)
        have hiW : i < fiberWitLen K N x.length := by dsimp only [W] at hNb_W; omega
        have hi_m : i < m := by omega
        have hbit := h2_in ⟨i, hi_m⟩ (Or.inl hiNb)
        rw [hz1, hz2] at hbit
        simp only [List.getElem_take, List.getElem_ofFn, dqmaPostState_apply,
          hiW, ↓reduceDIte] at hbit ⊢
        exact hbit
      have hu1 := decodeSampleZY_encZY_append hb_lt z1 (fHonest z1) []
      have hu2 := decodeSampleZY_encZY_append hb_lt z2 (fHonest z2) []
      have hL : unpackRawUnaryList p b NN
            ((List.ofFn (encZY hb_lt z2 (fHonest z2))).take (NN * b)) =
          unpackRawUnaryList p b NN
            ((List.ofFn (encZY hb_lt z1 (fHonest z1))).take (NN * b)) :=
        congrArg (unpackRawUnaryList p b NN) htake12
      simp only [decodeSampleZY_eq, List.append_nil, Prod.mk.injEq] at hu1 hu2
      rw [hu2.1, hu1.1] at hL
      funext i
      have hval := congrArg (fun l : List ℕ => l.getD i.val 0) hL
      rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)] at hval
      simp only [List.getElem_ofFn] at hval
      exact ZMod.val_injective p hval
    have hr_eq : r2 = r1 := funext fun i => by
      have hbit := h2_in ⟨W + i.val, by omega⟩
        (Or.inr ⟨by change W ≤ W + i.val; omega,
          by change W + i.val < ancStart; dsimp only [ancStart]; omega⟩)
      rw [hz1, hz2] at hbit
      rw [dqmaPostState_apply, dqmaPostState_apply] at hbit
      have hiR : i.val < R := i.isLt
      have hlt1 : ¬ W + i.val < fiberWitLen K N x.length := by dsimp only [W]; omega
      have hlt2 : W + i.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by
        dsimp only [W, R] at hiR ⊢; omega
      simp only [hlt1, hlt2, ↓reduceDIte] at hbit
      have hidx : (⟨W + i.val - fiberWitLen K N x.length,
          by dsimp only [W, R] at hiR ⊢; omega⟩ : Fin (fiberCoinsLen K C N x.length)) = i :=
        Fin.ext (by dsimp only [W]; omega)
      simpa only [hidx] using hbit
    have heq_states : (BitString.equivFin m).symm (h ⟨t2, by omega⟩) =
        (BitString.equivFin m).symm (h ⟨t1, by omega⟩) := by
      rw [hz2, hz1, hz_eq, hr_eq]
    rw [DQPVerifier.decodeHistory_eq]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn, heq_states]
  -- Checkpoints `ts r := t0 + r * L_sr` (`r : Fin (R_jug + 1)`).
  let ts : Fin (R_jug + 1) → ℕ := fun r => t0 + r.val * L_sr
  have hts_mono : Monotone ts := fun r₁ r₂ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hts_le : ts (Fin.last R_jug) ≤ gs.length := by
    dsimp only [ts, Fin.last, gs, L_sr, t0, R, R_jug]
    rw [dqmaLowerGates_eq]
    simp only [List.length_append, length_hadamardSeq, codesToDQPGates_eq, List.length_map,
      length_repeatCircuit]
    omega
  have ht0_le_gs : t0 ≤ gs.length := by
    have h1 := (hts_mono (Fin.zero_le (Fin.last R_jug))).trans hts_le
    dsimp only [ts] at h1; omega
  -- Per-good-fiber acceptance lower bound via `sum_checkpointProb_visit_all_ge`.
  let GoodFibs : Finset ((Fin R → Bool) × (Fin outL → Bool)) :=
    Finset.univ.filter fun q => q.2 idx0 = true ∧
      ∃ z : Fin NN → ZMod p, pdqmaOutVec K V_pcp C N x (encHonest z) q.1 = q.2
  let FibSet (q : (Fin R → Bool) × (Fin outL → Bool)) : Finset (Fin (2 ^ m)) :=
    (Finset.univ.filter fun z : Fin NN → ZMod p =>
      pdqmaOutVec K V_pcp C N x (encHonest z) q.1 = q.2).image fun z =>
        BitString.equivFin m (dqmaPostState K V_pcp C N outStart x m (encHonest z) q.1)
  have htake_z (z : Fin NN → ZMod p) :
      unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b)) =
        List.ofFn fun i => (z i).val := by
    have hdec := decodeSampleZY_encZY_append hb_lt z (fHonest z) []
    rw [List.append_nil] at hdec; exact congrArg Prod.fst hdec
  have hvec_z (z : Fin NN → ZMod p) :
      listToVec (N := NN) p (unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b))) =
        z := by
    rw [htake_z z]; funext i; simp only [listToVec_apply]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, ZMod.natCast_zmod_val]
  have hzOk_z (z : Fin NN → ZMod p) :
      (unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b))).all
        (fun a => decide (a < p)) = true := by
    rw [htake_z z, List.all_eq_true]
    intro a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; simp [(z i).val_lt]
  have hper_fib (q : (Fin R → Bool) × (Fin outL → Bool)) (hq : q ∈ GoodFibs) :
      (999 / 1000 : ℝ) *
        (∑ u ∈ FibSet q, ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp
          ((BitString.equivFin m).symm u)‖ ^ 2) ≤
      ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
          h ⟨t0, by omega⟩ ∈ FibSet q ∧
          dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
            (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
        hiddenVariableHistoryProb T m gs ψ₀ h := by
    rcases q with ⟨r_c, yOut⟩
    obtain ⟨hy0, z₀, hz₀_out⟩ := (Finset.mem_filter.mp hq).2
    dsimp only at hy0 hz₀_out
    let ρ := (List.ofFn r_c).take (V_pcp.coins x)
    let dirs := extractDirsNat p B NN ((List.ofFn r_c).drop (C x.length))
    let v0 := listToVec (N := NN) p dirs.1
    let v1 := listToVec (N := NN) p dirs.2.1
    let v2 := listToVec (N := NN) p dirs.2.2.1
    let v3 := listToVec (N := NN) p dirs.2.2.2
    let qs := V_pcp.queries (x, ρ)
    let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
    let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
    let U_nat := buildFiberBasisNat K V_pcp p B NN x ρ ((List.ofFn r_c).drop (C x.length))
    let U := rrefBasis [w' - w, v0, v1, v2, v3]
    have hρ_len : ρ.length = V_pcp.coins x := by
      simp only [ρ, List.length_take, List.length_ofFn]
      exact Nat.min_eq_left (hC_ge.trans (by dsimp only [R]; rw [fiberCoinsLen_eq]; omega))
    have hacc_ρ : V_pcp.accepts x pf ρ = true := hacc_all ρ hρ_len
    have hU_rref : IsRREF U := isRREF_rrefBasis _
    have ⟨hU_wf, hU_eq, hU_le5, hbit0, hpack₀, _⟩ :=
      pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge (encHonest z₀) r_c
    have hok₀ : (canonRep U w z₀).1 = true := by
      have h0 : (pdqmaOutBits K V_pcp C N x (encHonest z₀) r_c).getD 0 false = true :=
        (congrFun hz₀_out idx0).trans hy0
      rw [hbit0, hvec_z z₀, Bool.and_eq_true] at h0; exact h0.1
    set e := (canonRep U w z₀).2
    have hz₀_rep : canonRep U w z₀ = (true, e) := Prod.ext hok₀ rfl
    have hfibZ_eq : (Finset.univ.filter fun z : Fin NN → ZMod p =>
        pdqmaOutVec K V_pcp C N x (encHonest z) r_c = yOut) =
        Finset.univ.filter fun z : Fin NN → ZMod p => canonRep U w z = (true, e) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ⟨_, _, _, hbz, hpackz, _⟩ :=
        pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge (encHonest z) r_c
      have hcrz := canonRepNat_eq_canonRep (p := p) U_nat hU_wf
        (length_queryToFieldVec NN (qs.getD 0 0))
        (length_unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b)))
      have hcr0 := canonRepNat_eq_canonRep (p := p) U_nat hU_wf
        (length_queryToFieldVec NN (qs.getD 0 0))
        (length_unpackRawUnaryList p b NN ((List.ofFn (encHonest z₀)).take (NN * b)))
      rw [hU_eq, listToVec_queryToFieldVec, hvec_z z] at hcrz
      rw [hU_eq, listToVec_queryToFieldVec, hvec_z z₀] at hcr0
      constructor
      · intro hout_eq
        have hb0 : (pdqmaOutBits K V_pcp C N x (encHonest z) r_c).getD 0 false = true :=
          (congrFun hout_eq idx0).trans hy0
        rw [hbz, hvec_z z, hzOk_z z, Bool.and_true] at hb0
        have hout_bits_eq := pdqmaOutBits_eq_of_outVec_eq K V_pcp C N x r_c
          (hout_eq.trans hz₀_out.symm)
        have he_nat_eq : (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
              (unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b)))).2 =
            (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
              (unpackRawUnaryList p b NN ((List.ofFn (encHonest z₀)).take (NN * b)))).2 := by
          rw [← hpackz, ← hpack₀, hout_bits_eq]
        exact Prod.ext hb0 (by rw [← hcrz.2, he_nat_eq, hcr0.2])
      · intro hrep
        have he_nat_eq : (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
              (unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b)))).2 =
            (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
              (unpackRawUnaryList p b NN ((List.ofFn (encHonest z₀)).take (NN * b)))).2 := by
          rw [listToVec_eq_iff (by rw [canonRepNat_length, length_unpackRawUnaryList])
            (by rw [canonRepNat_length, length_unpackRawUnaryList])
            (canonRepNat_mem_lt hp_pos _ _ _) (canonRepNat_mem_lt hp_pos _ _ _),
            hcrz.2, hcr0.2, hrep, hz₀_rep]
        have hout_bits_eq :
            pdqmaOutBits K V_pcp C N x (encHonest z) r_c =
              pdqmaOutBits K V_pcp C N x (encHonest z₀) r_c := by
          have h1 := pdqmaOutBits_eq_cons K V_pcp C N x hC_ge (encHonest z) r_c
          have h2 := pdqmaOutBits_eq_cons K V_pcp C N x hC_ge (encHonest z₀) r_c
          have hp_eq' : fiberPrime K N x.length = p := hp_eq.symm
          rw [h1, h2]
          simp only [hp_eq']
          exact congrArg₂ List.cons
            (congrArg₂ Bool.and
              ((hcrz.1.trans (by rw [hrep, ← hz₀_rep])).trans hcr0.1.symm)
              ((hzOk_z z).trans (hzOk_z z₀).symm))
            (congrArg (packNatList p b) he_nat_eq)
        rw [← hz₀_out]; funext i
        exact (pdqmaOutVec_apply K V_pcp C N x (encHonest z) r_c i).trans
          (by rw [pdqmaOutVec_apply, hout_bits_eq])
    -- Fiber invariant block `BFib`: all wires in `[W, ancStart)` match `dqmaPostState (encHonest
    -- z₀) r_c`.
    let BFib : Set (Fin (2 ^ m)) :=
      {i | ∀ w : Fin m, (W ≤ w.val ∧ w.val < ancStart) →
        (BitString.equivFin m).symm i w =
          dqmaPostState K V_pcp C N outStart x m (encHonest z₀) r_c w}
    have hBFib_inv : ∀ (t : Fin m), (t.val < W ∨ ancStart ≤ t.val) →
        ∀ z : Fin m → Bool, BitString.equivFin m z ∈ BFib ↔
          BitString.equivFin m (Function.update z t (!z t)) ∈ BFib := by
      intro t ht z
      simp only [BFib, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      refine forall_congr' fun w => imp_congr_right fun hw => ?_
      have hne : w ≠ t := Fin.ne_of_val_ne (by omega)
      rw [Function.update_of_ne hne]
    have hBFib_supp (s : Fin m → Bool)
        (hne : (dqmaInitState K V_pcp C N outStart x m φ).ofLp s ≠ 0) :
        BitString.equivFin m s ∈ BFib ↔ BitString.equivFin m s ∈ FibSet (r_c, yOut) := by
      obtain ⟨z, r₁, rfl⟩ := hsupp_honest s hne
      constructor
      · intro hmem
        have hr_eq : r₁ = r_c := funext fun j => by
          have h1 := hmem ⟨W + j.val, by omega⟩
            ⟨by change W ≤ W + j.val; omega,
              by change W + j.val < ancStart; dsimp only [ancStart]; omega⟩
          rw [Equiv.symm_apply_apply] at h1
          rw [dqmaPostState_apply, dqmaPostState_apply] at h1
          have hjR : j.val < R := j.isLt
          have hlt1 : ¬ W + j.val < fiberWitLen K N x.length := by dsimp only [W]; omega
          have hlt2 : W + j.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by
            dsimp only [W, R] at hjR ⊢; omega
          simp only [hlt1, hlt2, ↓reduceDIte] at h1
          have hidx : (⟨W + j.val - fiberWitLen K N x.length,
              by dsimp only [W, R] at hjR ⊢; omega⟩ : Fin (fiberCoinsLen K C N x.length)) = j :=
            Fin.ext (by dsimp only [W]; omega)
          simpa only [hidx] using h1
        subst hr_eq
        have hout_eq : pdqmaOutVec K V_pcp C N x (encHonest z) r₁ = yOut := by
          rw [← hz₀_out]; funext j
          refine (pdqmaOutVec_apply K V_pcp C N x (encHonest z) r₁ j).trans
            (Eq.trans ?_ (pdqmaOutVec_apply K V_pcp C N x (encHonest z₀) r₁ j).symm)
          have h1 := hmem ⟨OS + j.val, by omega⟩
            ⟨by change W ≤ OS + j.val; omega,
              by change OS + j.val < ancStart; dsimp only [ancStart]; omega⟩
          rw [Equiv.symm_apply_apply] at h1
          rw [dqmaPostState_out_eq K V_pcp C N outStart x (by omega) hOS_le _ _ j.val j.isLt,
            dqmaPostState_out_eq K V_pcp C N outStart x (by omega) hOS_le _ _ j.val j.isLt] at h1
          exact h1
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout_eq⟩, rfl⟩
      · intro hmem
        obtain ⟨z', hz', hzeq⟩ := Finset.mem_image.mp hmem
        have ⟨hw_eq, hr_eq⟩ := dqmaPostState_eq_of_eq_comp V_pcp C N outStart x hWR_le
          ((BitString.equivFin m).injective hzeq)
        have hr_eq' : r₁ = r_c := hr_eq.symm
        subst hr_eq'
        have hz_eq : z = z' := hencH_inj hw_eq.symm
        subst hz_eq
        have hout_bits := pdqmaOutBits_eq_of_outVec_eq K V_pcp C N x r₁
          ((Finset.mem_filter.mp hz').2.trans hz₀_out.symm)
        intro w hw
        rw [Equiv.symm_apply_apply, dqmaPostState_apply, dqmaPostState_apply]
        have h1 : ¬ w.val < fiberWitLen K N x.length := by dsimp only [W] at hw; omega
        simp only [h1, ↓reduceDIte]
        by_cases h2 : w.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length
        · simp only [h2, ↓reduceDIte]
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : outStart x.length ≤ w.val ∧
            w.val < outStart x.length + fiberOutLen K N x.length
          · simp only [h3, hout_bits]
          · simp only [h3, ↓reduceDIte]
    have hFib_card_le : (FibSet (r_c, yOut)).card ≤ p ^ 6 := by
      have hcard : (Finset.univ.filter fun z : Fin NN → ZMod p =>
          canonRep U w z = (true, e)).card = (p - 1) * p ^ U.length :=
        card_fiber_eq hU_rref w z₀ hz₀_rep
      have hU_len5 : U.length ≤ 5 := by
        have hU_eq' : basisToZMod (N := NN) p U_nat = U := hU_eq
        rw [← hU_eq', basisToZMod_length U_nat hU_wf]; exact hU_le5
      calc (FibSet (r_c, yOut)).card
          ≤ (Finset.univ.filter fun z : Fin NN → ZMod p =>
              pdqmaOutVec K V_pcp C N x (encHonest z) r_c = yOut).card := Finset.card_image_le
        _ = (p - 1) * p ^ U.length := by rw [hfibZ_eq, hcard]
        _ ≤ p * p ^ 5 := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.pow_le_pow_right hp_pos hU_len5)
        _ = p ^ 6 := by ring
    let BFibFin : Finset (Fin (2 ^ m)) := Finset.univ.filter fun i => i ∈ BFib
    -- Visit-all event on `ts`: start in `FibSet (r_c, yOut)` and visit all `t ∈ FibSet (r_c,
    -- yOut)`.
    let P_vis (v : Fin (R_jug + 1) → Fin (2 ^ m)) : Prop :=
      v 0 ∈ BFibFin ∧ ∀ t ∈ FibSet (r_c, yOut), ∃ r : Fin (R_jug + 1), v r = t
    have hsub_hist :
        (∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            0 < hiddenVariableHistoryProb T m gs ψ₀ h ∧
            P_vis fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩),
          hiddenVariableHistoryProb T m gs ψ₀ h) ≤
        ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            h ⟨t0, by omega⟩ ∈ FibSet (r_c, yOut) ∧
            dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
              (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
          hiddenVariableHistoryProb T m gs ψ₀ h := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
        hiddenVariableHistoryProb_nonneg T m gs hψ₀_unit h
      obtain ⟨hpos, hv0_in, hvis⟩ := (Finset.mem_filter.mp hh).2
      have hsupp0 := hvHistoryProb_pos_mem_supp hM m gs hψ₀_unit h hpos
        ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R_jug)); omega⟩
      rw [hst_init] at hsupp0
      have hv0_fib : h ⟨t0, by omega⟩ ∈
          FibSet (r_c, yOut) := by
        have hbf := (Finset.mem_filter.mp hv0_in).2
        have hne : (dqmaInitState K V_pcp C N outStart x m φ).ofLp
            ((BitString.equivFin m).symm (h ⟨t0, by
              have := hts_mono (Fin.zero_le (Fin.last R_jug)); omega⟩)) ≠ 0 := fun h0 => by
          rw [h0, norm_zero, zero_pow two_ne_zero] at hsupp0; exact lt_irrefl 0 hsupp0
        have := (hBFib_supp _ hne).mp (by simpa [ts] using hbf)
        simpa using this
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_fib, ?_⟩
      refine dqma_honest_accept_of_visit_all hK V_pcp C N outStart gen hashGen x hp_eq hp_prime
        hKp hNNp hC_ge (by omega) hWR_le hOS_le hb_lt hqs_len
        hqs_lt pf r_c hacc_ρ yOut hy0 e hU_wf hU_eq hU_le5 z₀ (by rw [hU_eq]; exact hz₀_rep) _
        (hyConst_of_pos h hpos) ?_ ?_
      · intro r
        have htr_le : ts r ≤ gs.length := (hts_mono (Fin.le_last r)).trans hts_le
        have hsupp_r := hvHistoryProb_pos_mem_supp hM m gs hψ₀_unit h hpos ⟨ts r, by omega⟩
        rw [hst_sample r.val (Nat.lt_succ_iff.mp r.isLt)] at hsupp_r
        have hne : (dqmaInitState K V_pcp C N outStart x m φ).ofLp
            ((BitString.equivFin m).symm (h ⟨ts r, by omega⟩)) ≠ 0 := fun h0 => by
          rw [h0, norm_zero, zero_pow two_ne_zero] at hsupp_r; exact lt_irrefl 0 hsupp_r
        have hbf_r : h ⟨ts r, by omega⟩ ∈ BFib :=
          (hvHistoryProb_pos_block_preserve hI m gs hψ₀_unit h hpos
            (by change t0 ≤ ts r; dsimp only [ts]; omega) htr_le BFib fun s hs1 hs2 =>
            isMatrixBlock_dqmaLowerGates_fiber (hashOutStart := hashOutStart) hOS_ge hHOS_ge
              hHcls x hBFib_inv hs1 (by dsimp only [gs] at htr_le; omega)).mp
            (by simpa [ts] using (Finset.mem_filter.mp hv0_in).2)
        have hfib_r : h ⟨ts r, by omega⟩ ∈ FibSet (r_c, yOut) := by
          have := (hBFib_supp _ hne).mp (by simpa using hbf_r)
          simpa using this
        obtain ⟨z, hz_mem, hzeq⟩ := Finset.mem_image.mp hfib_r
        have hz_out := (Finset.mem_filter.mp hz_mem).2
        have hz_rep : canonRep (basisToZMod (N := NN) p U_nat) w z = (true, e) := by
          have hz_mem' : z ∈ Finset.univ.filter fun z : Fin NN → ZMod p =>
              canonRep U w z = (true, e) := hfibZ_eq ▸ hz_mem
          rw [hU_eq]; exact (Finset.mem_filter.mp hz_mem').2
        refine ⟨z, hz_out, hz_rep, ?_⟩
        rw [DQPVerifier.decodeHistory_eq]
        have htr_lt : t0 + r.val * L_sr < (List.ofFn fun t : Fin (gs.length + 1) =>
            List.ofFn ((BitString.equivFin m).symm (h t))).length := by
          rw [List.length_ofFn]; dsimp only [ts] at htr_le; omega
        rw [List.getD_eq_getElem _ _ htr_lt, List.getElem_ofFn]
        exact congrArg List.ofFn ((BitString.equivFin m).injective (by simpa using hzeq.symm))
      · intro z hz_rep
        have hz_mem : z ∈ Finset.univ.filter (fun z => pdqmaOutVec K V_pcp C N x (encHonest z) r_c =
            yOut) := by
          rw [hfibZ_eq]
          have hU_eq' : basisToZMod (N := NN) p U_nat = U := hU_eq
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hU_eq']
          exact hz_rep
        obtain ⟨r, hr⟩ := hvis _ (Finset.mem_image.mpr ⟨z, hz_mem, rfl⟩)
        refine ⟨r, ?_⟩
        have htr_le : ts r ≤ gs.length := (hts_mono (Fin.le_last r)).trans hts_le
        dsimp only [ts, t0, R, L_sr] at hr htr_le
        rw [DQPVerifier.decodeHistory_eq]
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega),
          List.getElem_ofFn, hr, Equiv.symm_apply_apply]
    refine le_trans ?_ hsub_hist
    have hdrop0 :
        (∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            P_vis fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩),
          hiddenVariableHistoryProb T m gs ψ₀ h) =
        ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            0 < hiddenVariableHistoryProb T m gs ψ₀ h ∧
            P_vis fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩),
          hiddenVariableHistoryProb T m gs ψ₀ h := by
      symm
      refine Finset.sum_subset (fun h hh => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2.2⟩) fun h hh hnot => ?_
      by_contra hne
      have hpos := lt_of_le_of_ne (hiddenVariableHistoryProb_nonneg T m gs hψ₀_unit h) (Ne.symm hne)
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, (Finset.mem_filter.mp hh).2⟩)
    rw [← hdrop0, sum_hiddenVariableHistoryProb_checkpoint_event hM m gs hψ₀_unit ts hts_mono hts_le
      P_vis]
    -- Apply `sum_checkpointProb_visit_all_ge` with `Inv = BFibFin`, `Targets = FibSet (r_c, yOut)`.
    have hδ0 : (0 : ℝ) ≤ 1 / (16 * (p ^ 6 : ℝ)) := by positivity
    have hδ1 : (1 / (16 * (p ^ 6 : ℝ))) ≤ 1 := by
      have hp1 : (1 : ℝ) ≤ (p ^ 6 : ℝ) := by exact_mod_cast Nat.pow_pos hp_pos
      rw [div_le_one (by positivity)]; linarith only [hp1]
    have hvis_ge := sum_checkpointProb_visit_all_ge hM m gs hψ₀_unit ts hts_mono hts_le
      BFibFin (FibSet (r_c, yOut)) (1 / (16 * (p ^ 6 : ℝ))) hδ0 hδ1
      (fun r => by
        have h1 := (hts_mono (Fin.le_last r.succ)).trans hts_le
        have h2 := hts_mono (Fin.castSucc_le_succ r)
        refine isMatrixBlock_hvTrans hI m gs hψ₀_unit (by omega) fun s hs => ?_
        have hlo : t0 ≤ ts r.castSucc + s := by dsimp [ts]; omega
        have hblk := isMatrixBlock_dqmaLowerGates_fiber (hashOutStart := hashOutStart) hOS_ge
          hHOS_ge hHcls x hBFib_inv hlo (by dsimp only [gs] at h1; omega)
        intro i j hij
        refine hblk i j ?_
        simpa [BFibFin] using hij) ?_
    · have hmass_eq :
          (∑ u ∈ BFibFin, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) =
          ∑ u ∈ FibSet (r_c, yOut),
            ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp
              ((BitString.equivFin m).symm u)‖ ^ 2 := by
        rw [show ts 0 = t0 by simp [ts], hst_init]
        symm
        refine Finset.sum_subset (fun u hu => ?_) (fun u hu hnot => ?_)
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hne : (dqmaInitState K V_pcp C N outStart x m φ).ofLp
              (dqmaPostState K V_pcp C N outStart x m (encHonest z) r_c) ≠ 0 := by
            rw [dqmaInitState_apply_post K V_pcp C N outStart x hWR_le, hφ_on z]
            exact hinv_prod_ne
          exact (hBFib_supp _ hne).mpr hu
        · by_contra hnz
          have hne : (dqmaInitState K V_pcp C N outStart x m φ).ofLp
              ((BitString.equivFin m).symm u) ≠ 0 := fun h0 => hnz (by simp [h0])
          have hmem := (hBFib_supp _ hne).mp (by simpa [BFibFin] using (Finset.mem_filter.mp hu).2)
          exact hnot (by simpa using hmem)
      rw [hmass_eq, mul_comm] at hvis_ge
      refine le_trans ?_ hvis_ge
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hcardR : ((FibSet (r_c, yOut)).card : ℝ) ≤ (p ^ 6 : ℝ) := by exact_mod_cast hFib_card_le
      have hdec := dqma_visit_miss_le hp_pos hb_lt
      have hR_eq : R_jug = 16 * p ^ 6 * (7 * b + 30) := by
        dsimp only [R_jug, b]; rw [dqmaJuggleRounds_eq, ← hp_eq]
      rw [hR_eq]
      have h1 : ((FibSet (r_c, yOut)).card : ℝ) * (1 - 1 / (16 * (p ^ 6 : ℝ))) ^
          (16 * p ^ 6 * (7 * b + 30)) ≤
          (p ^ 6 : ℝ) * (1 - 1 / (16 * (p ^ 6 : ℝ))) ^ (16 * p ^ 6 * (7 * b + 30)) :=
        mul_le_mul_of_nonneg_right hcardR (pow_nonneg (sub_nonneg.mpr hδ1) _)
      linarith only [hdec, h1]
    · -- Per-super-round transition `≥ 1 / (16 * p ^ 6)` between `u ≠ t` in `FibSet (r_c, yOut)`.
      intro r u huBF hsupp_u t htFib hut
      have hdiff_eq : ts r.succ - ts r.castSucc = L_conf + L_jug := by
        have hL_sr : L_sr = L_conf + L_jug := List.length_append
        dsimp only [ts, Fin.val_succ, Fin.val_castSucc]
        rw [hL_sr, Nat.succ_mul]; omega
      rw [hdiff_eq, hvTrans_add, Matrix.mul_apply]
      have hst_r := hst_sample r.val (by omega)
      have hst_mid := hst_afterConf r.val (by omega)
      rw [show ts r.castSucc = t0 + r.val * L_sr from rfl] at hsupp_u ⊢
      rw [hst_r] at hsupp_u
      have hu_ne : (dqmaInitState K V_pcp C N outStart x m φ).ofLp
          ((BitString.equivFin m).symm u) ≠ 0 := fun h0 => by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hsupp_u; exact lt_irrefl 0 hsupp_u
      obtain ⟨zu, r_u, hzu_eq⟩ := hsupp_honest _ hu_ne
      have hu_fib : u ∈ FibSet (r_c, yOut) := by
        have := (hBFib_supp _ hu_ne).mp (by simpa [BFibFin] using (Finset.mem_filter.mp huBF).2)
        simpa using this
      obtain ⟨zu', hzu'_mem, hzu'_eq⟩ := Finset.mem_image.mp hu_fib
      have hpost_u : dqmaPostState K V_pcp C N outStart x m (encHonest zu) r_u =
          dqmaPostState K V_pcp C N outStart x m (encHonest zu') r_c := by
        rw [← hzu_eq, ← hzu'_eq, Equiv.symm_apply_apply]
      have hru_eq : r_u = r_c :=
        (dqmaPostState_eq_of_eq_comp V_pcp C N outStart x hWR_le hpost_u).2
      subst hru_eq
      obtain ⟨zt, hzt_mem, hzt_eq⟩ := Finset.mem_image.mp htFib
      -- Across `confBlock`, `hvTrans u u = 1` via block-uniqueness on `Bz_u`.
      let Bzu : Set (Fin (2 ^ m)) :=
        {i | ∀ w : Fin m, (w.val < NN * b ∨ (W ≤ w.val ∧ w.val < ancStart)) →
          (BitString.equivFin m).symm i w =
            dqmaPostState K V_pcp C N outStart x m (encHonest zu) r_u w}
      have hconf_le : t0 + r.val * L_sr + L_conf ≤ gs.length := by
        have hL_sr : L_sr = L_conf + L_jug := List.length_append
        have h1 := (hts_mono (Fin.le_last r.succ)).trans hts_le
        dsimp only [ts, Fin.val_succ] at h1
        rw [Nat.succ_mul, hL_sr] at h1; rw [hL_sr]; omega
      have hBzu_blk : IsMatrixBlock (hvTrans T m gs ψ₀ (t0 + r.val * L_sr) L_conf) Bzu := by
        refine isMatrixBlock_hvTrans hI m gs hψ₀_unit hconf_le fun s hs => ?_
        have hBzu_inv : ∀ (wt : Fin (dqmaTotalWidth K N outStart hashOutStart x.length)),
            ((N x.length * fiberElemBits K N x.length ≤ wt.val ∧
              wt.val < N x.length * fiberElemBits K N x.length + fiberElemBits K N x.length) ∨
              outStart x.length + fiberOutLen K N x.length ≤ wt.val) →
            ∀ z : Fin (dqmaTotalWidth K N outStart hashOutStart x.length) → Bool,
              BitString.equivFin _ z ∈ Bzu ↔
                BitString.equivFin _ (Function.update z wt (!z wt)) ∈ Bzu := by
          intro wt hwt z
          change (∀ w : Fin m, (w.val < NN * b ∨ (W ≤ w.val ∧ w.val < ancStart)) →
              (BitString.equivFin m).symm (BitString.equivFin m z) w = _) ↔
            (∀ w : Fin m, (w.val < NN * b ∨ (W ≤ w.val ∧ w.val < ancStart)) →
              (BitString.equivFin m).symm (BitString.equivFin m
                (Function.update z wt (!z wt))) w = _)
          simp only [Equiv.symm_apply_apply]
          refine forall_congr' fun w => imp_congr_right fun hw => ?_
          have hne : w ≠ wt := Fin.ne_of_val_ne (by
            dsimp only [NN, b, W, ancStart, OS, outL] at hNb_W hw ⊢; omega)
          rw [Function.update_of_ne hne]
        obtain ⟨hlt, hblk⟩ := isMatrixBlock_dqmaLowerGates_confBlock (hashOutStart := hashOutStart)
          hOS_ge hHOS_ge hHcls x (B := Bzu) hBzu_inv (Nat.le_of_lt r.isLt) hs
        exact hblk
      have hconf_uu : hvTrans T m gs ψ₀ (t0 + r.val * L_sr) L_conf u u = 1 := by
        refine hvTrans_unique_output_eq hM m gs hψ₀_unit hconf_le hBzu_blk
          (fun w _ => by rw [hzu_eq]) (fun j hj hjne => ?_) (fun w _ => by rw [hzu_eq])
          (by rw [hst_r]; exact hsupp_u)
        rw [hst_mid]
        by_contra hne
        obtain ⟨zj, rj, hzj⟩ := hsupp_honest _ hne
        apply hjne
        have hz_eq : zj = zu := by
          have htk : (List.ofFn (encHonest zj)).take (NN * b) =
              (List.ofFn (encHonest zu)).take (NN * b) := by
            apply List.ext_getElem (by simp)
            intro i hi _
            simp only [List.length_take, List.length_ofFn] at hi
            have hiNb : i < NN * b := lt_of_lt_of_le hi (Nat.min_le_left _ _)
            have hiW : i < fiberWitLen K N x.length := by dsimp only [W] at hNb_W; omega
            have hbit := hj ⟨i, by omega⟩ (Or.inl hiNb)
            rw [hzj] at hbit
            simp only [List.getElem_take, List.getElem_ofFn, dqmaPostState_apply,
              hiW, ↓reduceDIte] at hbit ⊢
            exact hbit
          have h1 := decodeSampleZY_encZY_append hb_lt zj (fHonest zj) []
          have h2 := decodeSampleZY_encZY_append hb_lt zu (fHonest zu) []
          have hL : unpackRawUnaryList p b NN
                ((List.ofFn (encZY hb_lt zj (fHonest zj))).take (NN * b)) =
              unpackRawUnaryList p b NN
                ((List.ofFn (encZY hb_lt zu (fHonest zu))).take (NN * b)) :=
            congrArg (unpackRawUnaryList p b NN) htk
          simp only [decodeSampleZY_eq, List.append_nil, Prod.mk.injEq] at h1 h2
          rw [h1.1, h2.1] at hL
          funext i
          have hv := congrArg (fun l : List ℕ => l.getD i.val 0) hL
          rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)] at hv
          simp only [List.getElem_ofFn] at hv; exact ZMod.val_injective p hv
        have hr_eq : rj = r_u := funext fun i => by
          have hbit := hj ⟨W + i.val, by omega⟩
            (Or.inr ⟨by change W ≤ W + i.val; omega,
              by change W + i.val < ancStart; dsimp only [ancStart]; omega⟩)
          rw [hzj] at hbit
          rw [dqmaPostState_apply, dqmaPostState_apply] at hbit
          have hiR : i.val < R := i.isLt
          have hlt1 : ¬ W + i.val < fiberWitLen K N x.length := by dsimp only [W]; omega
          have hlt2 : W + i.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by
            dsimp only [W, R] at hiR ⊢; omega
          simp only [hlt1, hlt2, ↓reduceDIte] at hbit
          have hidx : (⟨W + i.val - fiberWitLen K N x.length,
              by dsimp only [W, R] at hiR ⊢; omega⟩ : Fin (fiberCoinsLen K C N x.length)) = i :=
            Fin.ext (by dsimp only [W]; omega)
          simpa only [hidx] using hbit
        exact (BitString.equivFin m).symm.injective (by rw [hzj, hzu_eq, hz_eq, hr_eq])
      -- Across `hashJuggleStep`, `hvTrans u t ≥ 1 / (16 * p ^ 6)`.
      have hM_eq : powCap6 (fiberPrime K N x.length) 6 = p ^ 6 := by
        rw [← hp_eq, powCap6_eq_pow le_rfl]
      have ⟨hk_lo, hk_hi⟩ := dqmaHashK_bounds K N x.length
      rw [hM_eq] at hk_lo hk_hi
      have hsupp_card : (Finset.univ.filter fun z : Fin m → Bool =>
          BitString.equivFin m z ∈ BFib ∧
            (stateAt m gs ψ₀ (t0 + r.val * L_sr + L_conf)).ofLp z ≠ 0).card ≤ p ^ 6 := by
        rw [hst_mid]
        have hsub : (Finset.univ.filter fun z : Fin m → Bool =>
            BitString.equivFin m z ∈ BFib ∧
              (dqmaInitState K V_pcp C N outStart x m φ).ofLp z ≠ 0) ⊆
            (FibSet (r_u, yOut)).image (BitString.equivFin m).symm := by
          intro z hz
          obtain ⟨hzB, hz_ne⟩ := (Finset.mem_filter.mp hz).2
          exact Finset.mem_image.mpr ⟨BitString.equivFin m z, (hBFib_supp z hz_ne).mp hzB,
            Equiv.symm_apply_apply _ z⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hFib_card_le)
      have hjug_ge := hvTrans_hashJuggleStep_pair_ge hM hI hHOS_ge hHcls hHtgt hHsem
        m 0 W (dqmaHashK K N x.length) ancStart (p ^ 6) (by omega)
        (by omega) (Nat.pow_pos hp_pos) hk_lo hk_hi
        gs hψ₀_unit (fun s hs => getElem_dqmaLowerGates_juggle K C N outStart gen hashGen x r.isLt
          hs) BFib (fun t' ht' z => hBFib_inv t' (by omega) z)
        (by rw [hst_mid]; exact dqmaInitState_zero_anc K V_pcp C N outStart x (by omega) hWR_le φ)
        (by convert hsupp_card) ((BitString.equivFin m).symm u) ((BitString.equivFin m).symm t)
        (fun h => hut ((BitString.equivFin m).symm.injective h))
        (by simpa [BFibFin] using (Finset.mem_filter.mp huBF).2)
        (by
          have hne : (dqmaInitState K V_pcp C N outStart x m φ).ofLp
              ((BitString.equivFin m).symm t) ≠ 0 := by
            rw [← hzt_eq, Equiv.symm_apply_apply, dqmaInitState_apply_post K V_pcp C N outStart x
              hWR_le, hφ_on zt]
            exact hinv_prod_ne
          exact (hBFib_supp _ hne).mpr (by simpa using htFib))
        (fun i hi => by
          have hiu : W ≤ i.val := by omega
          by_cases hia : ancStart ≤ i.val
          · rw [hzu_eq, ← hzt_eq, Equiv.symm_apply_apply,
              dqmaPostState_anc_zero K V_pcp C N outStart x (by omega) _ _ i hia,
              dqmaPostState_anc_zero K V_pcp C N outStart x (by omega) _ _ i hia]
          · have h1 := (Finset.mem_filter.mp huBF).2 i ⟨hiu, by omega⟩
            have hne : (dqmaInitState K V_pcp C N outStart x m φ).ofLp
                ((BitString.equivFin m).symm t) ≠ 0 := by
              rw [← hzt_eq, Equiv.symm_apply_apply, dqmaInitState_apply_post K V_pcp C N outStart x
                hWR_le, hφ_on zt]
              exact hinv_prod_ne
            have h2 := ((hBFib_supp _ hne).mpr (by simpa using htFib)) i ⟨hiu, by omega⟩
            simp only [Equiv.apply_symm_apply] at h2
            rw [h1, h2])
        (by rw [hst_mid]; exact hsupp_u)
        (Or.inl (by
          rw [hst_mid, hzu_eq, ← hzt_eq, Equiv.symm_apply_apply,
            dqmaInitState_apply_post K V_pcp C N outStart x hWR_le,
            dqmaInitState_apply_post K V_pcp C N outStart x hWR_le, hφ_on zu, hφ_on zt]))
      simp only [Equiv.apply_symm_apply] at hjug_ge
      have hst1 := isRowStochastic_hvTrans T m gs hψ₀_unit (t0 + r.val * L_sr) L_conf
      have hst2 := isRowStochastic_hvTrans T m gs hψ₀_unit (t0 + r.val * L_sr + L_conf) L_jug
      have hle := Finset.single_le_sum
        (f := fun k => hvTrans T m gs ψ₀ (t0 + r.val * L_sr) L_conf u k *
          hvTrans T m gs ψ₀ (t0 + r.val * L_sr + L_conf) L_jug k t)
        (fun k _ => mul_nonneg (hst1.1 u k) (hst2.1 k t)) (Finset.mem_univ u)
      rw [hconf_uu, one_mul] at hle
      have hcast : ((p ^ 6 : ℕ) : ℝ) = (p : ℝ) ^ 6 := by push_cast; rfl
      rw [hcast] at hjug_ge
      exact hjug_ge.trans hle
  -- Sum `hper_fib` over all `q ∈ GoodFibs` (pairwise disjoint initial fibers at `t0`).
  have hdisj_fibs : ∀ q₁ ∈ GoodFibs, ∀ q₂ ∈ GoodFibs, q₁ ≠ q₂ →
      Disjoint
        (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
          h ⟨t0, by omega⟩ ∈ FibSet q₁ ∧
          dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
            (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true)
        (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
          h ⟨t0, by omega⟩ ∈ FibSet q₂ ∧
          dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
            (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true) := by
    intro ⟨r₁, y₁⟩ _ ⟨r₂, y₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun h h1 h2 => hne ?_
    obtain ⟨z₁, hz₁, heq₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).2.1
    obtain ⟨z₂, hz₂, heq₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).2.1
    have ⟨hzeq, hreq⟩ := dqmaPostState_eq_of_eq_comp V_pcp C N outStart x hWR_le
      ((BitString.equivFin m).injective (heq₁.trans heq₂.symm))
    subst hreq
    have hy1 := (Finset.mem_filter.mp hz₁).2
    have hy2 := (Finset.mem_filter.mp hz₂).2
    rw [hzeq] at hy1
    exact Prod.ext rfl (hy1.symm.trans hy2)
  have hgood_mass :
      (999 / 1000 : ℝ) ≤
        ∑ q ∈ GoodFibs, ∑ u ∈ FibSet q,
          ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp
            ((BitString.equivFin m).symm u)‖ ^ 2 := by
    have hterm_eq (q : (Fin R → Bool) × (Fin outL → Bool)) :
        (∑ u ∈ FibSet q,
          ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) =
        (1 / (2 : ℝ) ^ R) *
          ∑ z ∈ Finset.univ.filter (fun z : Fin NN → ZMod p =>
              pdqmaOutVec K V_pcp C N x (encHonest z) q.1 = q.2), ‖φ.ofLp (encHonest z)‖ ^ 2 := by
      dsimp only [FibSet]
      rw [Finset.sum_image (fun z₁ _ z₂ _ h =>
        hencH_inj (dqmaPostState_eq_of_eq_comp V_pcp C N outStart x hWR_le
          ((BitString.equivFin m).injective h)).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Equiv.symm_apply_apply, dqmaInitState_norm_sq_post K V_pcp C N outStart x hWR_le]
    simp_rw [hterm_eq, ← Finset.mul_sum]
    -- Rewrite sum over `GoodFibs` as sum over `r : Fin R → Bool` of good `z` mass.
    have hsplit_sum :
        (∑ q ∈ GoodFibs, ∑ z ∈ Finset.univ.filter (fun z : Fin NN → ZMod p =>
            pdqmaOutVec K V_pcp C N x (encHonest z) q.1 = q.2), ‖φ.ofLp (encHonest z)‖ ^ 2) =
        ∑ r_c : Fin R → Bool, ∑ z ∈ Finset.univ.filter (fun z : Fin NN → ZMod p =>
            pdqmaOutVec K V_pcp C N x (encHonest z) r_c idx0 =
              true), ‖φ.ofLp (encHonest z)‖ ^ 2 := by
      have h1 : (∑ q ∈ GoodFibs, ∑ z ∈ Finset.univ.filter (fun z : Fin NN → ZMod p =>
            pdqmaOutVec K V_pcp C N x (encHonest z) q.1 = q.2), ‖φ.ofLp (encHonest z)‖ ^ 2) =
          ∑ q ∈ (Finset.univ : Finset ((Fin R → Bool) × (Fin outL → Bool))).filter
              (fun q => q.2 idx0 = true),
            ∑ z ∈ Finset.univ.filter (fun z : Fin NN → ZMod p =>
              pdqmaOutVec K V_pcp C N x (encHonest z) q.1 = q.2), ‖φ.ofLp (encHonest z)‖ ^ 2 := by
        refine Finset.sum_subset (fun q hq => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩) fun q hq hnot => ?_
        have hemp : (Finset.univ.filter fun z : Fin NN → ZMod p =>
            pdqmaOutVec K V_pcp C N x (encHonest z) q.1 = q.2) = ∅ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hq).2, z, h⟩)
        rw [hemp, Finset.sum_empty]
      rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r_c _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun z : Fin NN → ZMod p =>
          pdqmaOutVec K V_pcp C N x (encHonest z) r_c idx0 = true)
        (t := Finset.univ.filter fun yOut : Fin outL → Bool => yOut idx0 = true)
        (g := fun z => pdqmaOutVec K V_pcp C N x (encHonest z) r_c)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)]
      refine Finset.sum_congr rfl fun yOut hyOut => Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.mp hyOut).2, h⟩, fun h => h.2⟩
    rw [hsplit_sum]
    have hper_r (r_c : Fin R → Bool) :
        (999 / 1000 : ℝ) ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin NN → ZMod p =>
            pdqmaOutVec K V_pcp C N x (encHonest z) r_c idx0 =
              true), ‖φ.ofLp (encHonest z)‖ ^ 2 := by
      let ρ := (List.ofFn r_c).take (V_pcp.coins x)
      let dirs := extractDirsNat p B NN ((List.ofFn r_c).drop (C x.length))
      let qs := V_pcp.queries (x, ρ)
      let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
      let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
      let U := rrefBasis [w' - w, listToVec p dirs.1, listToVec p dirs.2.1,
        listToVec p dirs.2.2.1, listToVec p dirs.2.2.2]
      have hU_rref : IsRREF U := isRREF_rrefBasis _
      let GoodZ := Finset.univ.filter fun z : Fin NN → ZMod p => (canonRep U w z).1 = true
      have hsub : GoodZ ⊆ Finset.univ.filter fun z : Fin NN → ZMod p =>
          pdqmaOutVec K V_pcp C N x (encHonest z) r_c idx0 = true := by
        intro z hz; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have ⟨_, _, _, hb0, _, _⟩ := pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge (encHonest z) r_c
        refine (pdqmaOutVec_apply K V_pcp C N x (encHonest z) r_c idx0).trans ?_
        dsimp only [idx0]
        rw [hb0, hvec_z z, hzOk_z z, (Finset.mem_filter.mp hz).2]; rfl
      have hcard_bad : (Finset.univ.filter fun z : Fin NN → ZMod p =>
          (canonRep U w z).1 = false).card ≤ p ^ 5 := by
        have ⟨hU_wf, hU_eq, hU_le5⟩ := buildFiberBasisNat_spec (K := K) (p := p) (B := B)
          (NN := NN) V_pcp x ρ ((List.ofFn r_c).drop (C x.length))
        have hU_len5 : U.length ≤ 5 := by
          dsimp only [U]; rw [← hU_eq, basisToZMod_length _ hU_wf]; exact hU_le5
        exact (le_of_eq (card_canonRep_false_le hU_rref w)).trans
          (Nat.pow_le_pow_right hp_pos hU_len5)
      have hcard_good : p ^ NN - p ^ 5 ≤ GoodZ.card := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin NN → ZMod p))) (p := fun z => (canonRep U w z).1 = true)
        have hnot_eq : (Finset.univ.filter fun z : Fin NN → ZMod p => ¬ (canonRep U w z).1 = true) =
            Finset.univ.filter fun z : Fin NN → ZMod p => (canonRep U w z).1 = false := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases (canonRep U w z).1 <;> simp
        rw [hnot_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hsum
        change GoodZ.card + _ = _ at hsum; omega
      have hp5_le : p ^ 5 ≤ p ^ NN := Nat.pow_le_pow_right hp_pos (by omega)
      calc (999 / 1000 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
            have h1000 : (1000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1000 ≤ p)
            have hinv := one_div_le_one_div_of_le (by norm_num) h1000
            linarith only [hinv]
        _ ≤ ((p ^ NN - p ^ 5 : ℕ) : ℝ) / (p : ℝ) ^ NN := by
            rw [Nat.cast_sub hp5_le, Nat.cast_pow, Nat.cast_pow, sub_div, div_self (by positivity)]
            have hp_le : (p : ℝ) ^ 5 / (p : ℝ) ^ NN ≤ 1 / (p : ℝ) := by
              have h6 : (p : ℝ) ^ 6 ≤ (p : ℝ) ^ NN :=
                pow_le_pow_right₀ (by exact_mod_cast hp_prime.one_lt.le) hN6
              rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              calc (p : ℝ) ^ 5 * (p : ℝ) = (p : ℝ) ^ 6 := by ring
                _ ≤ (p : ℝ) ^ NN := h6
            linarith only [hp_le]
        _ ≤ (GoodZ.card : ℝ) / (p : ℝ) ^ NN :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_good) (by positivity)
        _ = ∑ z ∈ GoodZ, ‖φ.ofLp (encHonest z)‖ ^ 2 := by
            simp_rw [hφ_on_sq, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    calc (999 / 1000 : ℝ) = (1 / (2 : ℝ) ^ R) * ∑ _r : Fin R → Bool, (999 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
            one_div_mul_cancel (by positivity), one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hper_r r) (by positivity)
  calc (2 / 3 : ℝ) ≤ (999 / 1000 : ℝ) * (999 / 1000 : ℝ) := by norm_num
    _ ≤ (999 / 1000 : ℝ) * ∑ q ∈ GoodFibs, ∑ u ∈ FibSet q,
          ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hgood_mass (by norm_num)
    _ = ∑ q ∈ GoodFibs, (999 / 1000 : ℝ) * ∑ u ∈ FibSet q,
          ‖(dqmaInitState K V_pcp C N outStart x m φ).ofLp ((BitString.equivFin m).symm u)‖ ^ 2 :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ q ∈ GoodFibs, ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            h ⟨t0, by omega⟩ ∈ FibSet q ∧
            dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
              (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
          hiddenVariableHistoryProb T m gs ψ₀ h := Finset.sum_le_sum hper_fib
    _ = ∑ h ∈ GoodFibs.biUnion (fun q => Finset.univ.filter fun h : Fin (gs.length + 1) →
            Fin (2 ^ m) =>
            h ⟨t0, by omega⟩ ∈ FibSet q ∧
            dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
              (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
          hiddenVariableHistoryProb T m gs ψ₀ h := (Finset.sum_biUnion hdisj_fibs).symm
    _ ≤ ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            dqmaLowerAcceptFn K hK V_pcp C N outStart gen hashGen
              (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
          hiddenVariableHistoryProb T m gs ψ₀ h :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => by
          obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hh
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.2⟩)
          fun h _ _ => hiddenVariableHistoryProb_nonneg T m gs hψ₀_unit h
    _ = _ := by rw [Finset.sum_filter]

end Papers.arxiv_2403_02543
