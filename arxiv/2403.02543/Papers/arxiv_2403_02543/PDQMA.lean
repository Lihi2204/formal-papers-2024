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
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.PDQMASim

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Code
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Papers.arxiv_2403_02543.PDQMAComplete
import Papers.arxiv_2403_02543.PDQMALowerCore
import Papers.arxiv_2403_02543.PDQMAProtocol
import Papers.arxiv_2403_02543.ReversibleClean

/-!
# `PDQMA = NEXP` (Theorem `thm:pdqma-eq-nexp`)

This module proves completeness and soundness of `pdqmaLowerVerifier`, yielding `NEXP ⊆ PDQMA`,
and combines it with `PDQMA_subset_NEXP` to obtain the exact characterization `PDQMA = NEXP`
(Theorem 3.1 / `thm:pdqma-eq-nexp`), together with an unconditional non-vacuity witness for
`PDQPVerifier`.

## Main results

* `Papers.arxiv_2403_02543.NEXP_subset_PDQMA`: `NEXP encBits ⊆ PDQMA_std`.
* `Papers.arxiv_2403_02543.thm_pdqma_eq_nexp`: `PDQMA_std = NEXP encBits`.
* `Papers.arxiv_2403_02543.pdqpVerifier_nonvacuity`: unconditional non-degenerate witness for
  `PDQPVerifier` and `PDQMA_std`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM ComputableInPolyTime
open Finset Real
open scoped BigOperators

/-! ### Part 2: Soundness of `pdqmaLowerVerifier` -/

private theorem pdqmaLower_pair_bound {K : ℕ}
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool)
    (hC_ge : V_pcp.coins x ≤ C x.length)
    {p m c0 q : ℕ} (hp_eq : p = fiberPrime K N x.length)
    [Fact p.Prime] (hb_lt : p < 2 ^ fiberElemBits K N x.length)
    (hW_le : fiberWitLen K N x.length ≤ m)
    (φ : Qubits (fiberWitLen K N x.length))
    (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    (yOut : Fin (fiberOutLen K N x.length) → Bool)
    (w₀ : Fin (fiberWitLen K N x.length) → Bool)
    (hw₀_out : pdqmaOutVec K V_pcp C N x w₀ r = yOut)
    (U_nat : List (ℕ × List ℕ))
    (hU_nat_eq : U_nat = buildFiberBasisNat K V_pcp p (fiberRandBits K N x.length) (N x.length) x
      ((List.ofFn r).take (V_pcp.coins x)) ((List.ofFn r).drop (C x.length)))
    (hU_wf : ∀ row ∈ U_nat, row.1 < N x.length ∧ row.2.length = N x.length)
    (_hU_eq : basisToZMod (N := N x.length) p U_nat =
      rrefBasis [bitPoint (bitVecOfNat (N x.length)
          ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 1 0)) -
        bitPoint (bitVecOfNat (N x.length)
          ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0)),
        listToVec p (extractDirsNat p (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r).drop (C x.length))).1,
        listToVec p (extractDirsNat p (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r).drop (C x.length))).2.1,
        listToVec p (extractDirsNat p (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r).drop (C x.length))).2.2.1,
        listToVec p (extractDirsNat p (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r).drop (C x.length))).2.2.2])
    (hz₀_ok : (unpackRawUnaryList p (fiberElemBits K N x.length) (N x.length)
      ((List.ofFn w₀).take (N x.length * fiberElemBits K N x.length))).all
      (fun a => decide (a < p)) = true)
    (e : Fin (N x.length) → ZMod p)
    (hz₀_rep : canonRep (basisToZMod (N := N x.length) p U_nat)
      (bitPoint (bitVecOfNat (N x.length)
        ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0)))
      (listToVec (N := N x.length) p (unpackRawUnaryList p (fiberElemBits K N x.length) (N x.length)
        ((List.ofFn w₀).take (N x.length * fiberElemBits K N x.length)))) = (true, e))
    (zPt : Fin (N x.length) → ZMod p)
    (hrep_zPt : canonRep (basisToZMod (N := N x.length) p U_nat)
      (bitPoint (bitVecOfNat (N x.length)
        ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0))) zPt = (true, e))
    (yBad yBest : ZMod p) (hyne : yBad ≠ yBest)
    (hmax : ‖φ.ofLp (encZY hb_lt zPt yBad)‖ ^ 2 ≤ ‖φ.ofLp (encZY hb_lt zPt yBest)‖ ^ 2)
    (μ : (Fin m → Bool) → ℝ)
    (hμ_eq : ∀ s, μ s =
      ‖(pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp s‖ ^ 2 /
        ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2)
    (hμ_nn : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s : Fin m → Bool, μ s = 1) :
    (∑ s : Fin q → (Fin m → Bool),
      (if c0 ≤ (Finset.univ.filter fun j : Fin q =>
            s j = pdqmaPostState K V_pcp C N outStart x m (encZY hb_lt zPt yBad) r).card ∧
          ∀ j : Fin q,
            s j ≠ pdqmaPostState K V_pcp C N outStart x m (encZY hb_lt zPt yBest) r then
        (1 : ℝ) else 0) * ∏ j : Fin q, μ (s j)) ≤ (1 / 2 : ℝ) ^ c0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let b := fiberElemBits K N x.length
  let NN := N x.length
  let ρ := (List.ofFn r).take (V_pcp.coins x)
  let qs := V_pcp.queries (x, ρ)
  let sA := pdqmaPostState K V_pcp C N outStart x m (encZY hb_lt zPt yBad) r
  let sB := pdqmaPostState K V_pcp C N outStart x m (encZY hb_lt zPt yBest) r
  have hdisj : Disjoint ({sA} : Finset (Fin m → Bool)) {sB} := by
    rw [Finset.disjoint_singleton]
    intro heq
    exact hyne (Prod.mk.inj (encZY_injective hb_lt
      (pdqmaPostState_injective K V_pcp C N outStart x hW_le r heq))).2
  have hout_same (y : ZMod p) : pdqmaOutVec K V_pcp C N x (encZY hb_lt zPt y) r = yOut := by
    have htake_y : unpackRawUnaryList p b NN ((List.ofFn (encZY hb_lt zPt y)).take (NN * b)) =
        List.ofFn fun i => (zPt i).val := by
      have h1 := congrArg Prod.fst (decodeSampleZY_encZY_append hb_lt zPt y [])
      rw [List.append_nil, decodeSampleZY_eq] at h1; exact h1
    have hvec_y : listToVec (N := NN) p
        (unpackRawUnaryList p b NN ((List.ofFn (encZY hb_lt zPt y)).take (NN * b))) = zPt := by
      rw [htake_y]; funext i; rw [listToVec_apply]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn,
        ZMod.natCast_zmod_val]
    have hzOk_y : (unpackRawUnaryList p b NN
        ((List.ofFn (encZY hb_lt zPt y)).take (NN * b))).all (fun a => decide (a < p)) = true := by
      rw [htake_y, List.all_eq_true]
      intro a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; simp [(zPt i).val_lt]
    have hcr_y := canonRepNat_eq_canonRep (p := p) U_nat hU_wf
      (length_queryToFieldVec NN (qs.getD 0 0))
      (length_unpackRawUnaryList p b NN ((List.ofFn (encZY hb_lt zPt y)).take (NN * b)))
    have hcr_0 := canonRepNat_eq_canonRep (p := p) U_nat hU_wf
      (length_queryToFieldVec NN (qs.getD 0 0))
      (length_unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b)))
    rw [listToVec_queryToFieldVec, hvec_y] at hcr_y
    rw [listToVec_queryToFieldVec] at hcr_0
    have he_eq_nat : (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
          (unpackRawUnaryList p b NN ((List.ofFn (encZY hb_lt zPt y)).take (NN * b)))).2 =
        (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
          (unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b)))).2 := by
      rw [listToVec_eq_iff (by rw [canonRepNat_length, length_unpackRawUnaryList])
        (by rw [canonRepNat_length, length_unpackRawUnaryList])
        (canonRepNat_mem_lt hp_pos _ _ _) (canonRepNat_mem_lt hp_pos _ _ _),
        hcr_y.2, hcr_0.2, hrep_zPt, hz₀_rep]
    have hout_bits_eq :
        pdqmaOutBits K V_pcp C N x (encZY hb_lt zPt y) r = pdqmaOutBits K V_pcp C N x w₀ r := by
      have h1 := pdqmaOutBits_eq_cons K V_pcp C N x hC_ge (encZY hb_lt zPt y) r
      have h2 := pdqmaOutBits_eq_cons K V_pcp C N x hC_ge w₀ r
      rw [h1, h2]
      change ((canonRepNat (fiberPrime K N x.length)
          (buildFiberBasisNat K V_pcp (fiberPrime K N x.length) (fiberRandBits K N x.length) NN x ρ
            ((List.ofFn r).drop (C x.length)))
          (queryToFieldVec NN (qs.getD 0 0))
          (unpackRawUnaryList (fiberPrime K N x.length) b NN
            ((List.ofFn (encZY hb_lt zPt y)).take (NN * b)))).1 &&
          (unpackRawUnaryList (fiberPrime K N x.length) b NN
            ((List.ofFn (encZY hb_lt zPt y)).take (NN * b))).all
            fun a => decide (a < fiberPrime K N x.length)) ::
        packNatList (fiberPrime K N x.length) b
          (canonRepNat (fiberPrime K N x.length)
            (buildFiberBasisNat K V_pcp (fiberPrime K N x.length) (fiberRandBits K N x.length) NN x
              ρ ((List.ofFn r).drop (C x.length)))
            (queryToFieldVec NN (qs.getD 0 0))
            (unpackRawUnaryList (fiberPrime K N x.length) b NN
              ((List.ofFn (encZY hb_lt zPt y)).take (NN * b)))).2 =
        ((canonRepNat (fiberPrime K N x.length)
          (buildFiberBasisNat K V_pcp (fiberPrime K N x.length) (fiberRandBits K N x.length) NN x ρ
            ((List.ofFn r).drop (C x.length)))
          (queryToFieldVec NN (qs.getD 0 0))
          (unpackRawUnaryList (fiberPrime K N x.length) b NN
            ((List.ofFn w₀).take (NN * b)))).1 &&
          (unpackRawUnaryList (fiberPrime K N x.length) b NN
            ((List.ofFn w₀).take (NN * b))).all
            fun a => decide (a < fiberPrime K N x.length)) ::
        packNatList (fiberPrime K N x.length) b
          (canonRepNat (fiberPrime K N x.length)
            (buildFiberBasisNat K V_pcp (fiberPrime K N x.length) (fiberRandBits K N x.length) NN x
              ρ ((List.ofFn r).drop (C x.length)))
            (queryToFieldVec NN (qs.getD 0 0))
            (unpackRawUnaryList (fiberPrime K N x.length) b NN
              ((List.ofFn w₀).take (NN * b)))).2
      rw [← hp_eq, ← hU_nat_eq, hcr_y.1, hcr_0.1, hrep_zPt, hz₀_rep, hzOk_y, hz₀_ok, he_eq_nat]
    rw [← hw₀_out]; funext i
    exact (pdqmaOutVec_apply K V_pcp C N x (encZY hb_lt zPt y) r i).trans
      (by rw [pdqmaOutVec_apply, hout_bits_eq])
  have hAB : ∑ s ∈ ({sA} : Finset (Fin m → Bool)), μ s ≤
      ∑ s ∈ ({sB} : Finset (Fin m → Bool)), μ s := by
    simp only [Finset.sum_singleton, hμ_eq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [pdqmaBranchVec_apply K V_pcp C N outStart x hW_le,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨encZY hb_lt zPt yBad, hout_same yBad, rfl⟩),
      pdqmaBranchVec_apply K V_pcp C N outStart x hW_le,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨encZY hb_lt zPt yBest, hout_same yBest, rfl⟩)]
    have hwA : (fun i : Fin (fiberWitLen K N x.length) => sA ⟨i.val, by omega⟩) =
        encZY hb_lt zPt yBad :=
      pdqmaPostState_wit_eq K V_pcp C N outStart x hW_le (encZY hb_lt zPt yBad) r
    have hwB : (fun i : Fin (fiberWitLen K N x.length) => sB ⟨i.val, by omega⟩) =
        encZY hb_lt zPt yBest :=
      pdqmaPostState_wit_eq K V_pcp C N outStart x hW_le (encZY hb_lt zPt yBest) r
    rw [hwA, hwB]
    exact hmax
  simpa only [Finset.mem_singleton] using
    iid_wrong_val_prob_le μ hμ_nn hμ_sum {sA} {sB} hdisj hAB q c0

private theorem pdqmaLower_bad_branch {K : ℕ} (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool)
    (hC_ge : V_pcp.coins x ≤ C x.length)
    (hOS_in : fiberWitLen K N x.length + fiberCoinsLen K C N x.length + x.length + 1 ≤
      outStart x.length)
    {p m c0 q : ℕ} (hp_eq : p = fiberPrime K N x.length)
    (hc0_eq : c0 = pdqmaC0 K N x.length) (hq_eq : q = pdqmaSamples K N x.length)
    (hm_eq : m = outStart x.length + fiberOutLen K N x.length + 2)
    [Fact p.Prime] (hb_lt : p < 2 ^ fiberElemBits K N x.length)
    (φ : Qubits (fiberWitLen K N x.length))
    (f : (Fin (N x.length) → ZMod p) → ZMod p)
    (hf_max : ∀ z y, ‖φ.ofLp (encZY hb_lt z y)‖ ^ 2 ≤ ‖φ.ofLp (encZY hb_lt z (f z))‖ ^ 2)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    (yOut : Fin (fiberOutLen K N x.length) → Bool)
    (hnot : ¬ (yOut ⟨0, by rw [fiberOutLen_eq]; omega⟩ = true ∧
      ∃ w₀ : Fin (fiberWitLen K N x.length) → Bool, pdqmaOutVec K V_pcp C N x w₀ r = yOut ∧
        let ρ := (List.ofFn r).take (V_pcp.coins x)
        let dirs := extractDirsNat p (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r).drop (C x.length))
        let v0 := listToVec (N := N x.length) p dirs.1
        let v1 := listToVec (N := N x.length) p dirs.2.1
        let v2 := listToVec (N := N x.length) p dirs.2.2.1
        let v3 := listToVec (N := N x.length) p dirs.2.2.2
        let qs := V_pcp.queries (x, ρ)
        let w : Fin (N x.length) → ZMod p := bitPoint (bitVecOfNat (N x.length) (qs.getD 0 0))
        let w' : Fin (N x.length) → ZMod p := bitPoint (bitVecOfNat (N x.length) (qs.getD 1 0))
        let U := rrefBasis [w' - w, v0, v1, v2, v3]
        let z₀ := listToVec (N := N x.length) p
          (unpackRawUnaryList p (fiberElemBits K N x.length) (N x.length)
            ((List.ofFn w₀).take (N x.length * fiberElemBits K N x.length)))
        FiberConsGood K hK V_pcp p (N x.length) x ρ v0 v1 v2 v3 f (canonRep U w z₀).2)) :
    branchAcceptWeight (q := q) (pdqmaAcceptFn K hK V_pcp C N outStart) x
      (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) ≤
      (1 / 1000 : ℝ) * ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 := by
  let n := x.length
  let b := fiberElemBits K N n
  let B := fiberRandBits K N n
  let NN := N n
  let W := fiberWitLen K N n
  let R := fiberCoinsLen K C N n
  let OS := outStart n
  let outL := fiberOutLen K N n
  let idx0 : Fin outL := ⟨0, by dsimp only [outL]; rw [fiberOutLen_eq]; omega⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hfp_pos : 0 < fiberPrime K N n := hp_eq ▸ hp_pos
  change W + R + n + 1 ≤ OS at hOS_in
  change m = OS + outL + 2 at hm_eq
  have hW_le : W ≤ m := by omega
  have hWR_le : W + R ≤ m := by omega
  have hOS_le : OS + outL ≤ m := by omega
  have hq_pos : 0 < q := by
    rw [hq_eq, pdqmaSamples_eq, pdqmaC0_eq, pdqmaBlockLen_eq]
    exact Nat.mul_pos (by omega) (Nat.mul_pos
      (by rw [powCap6_eq_pow (by norm_num)]; exact Nat.pow_pos hfp_pos) (by omega))
  have hc0_pos : 1 ≤ c0 := by rw [hc0_eq, pdqmaC0_eq]; omega
  by_cases hψ0 : pdqmaBranchVec K V_pcp C N outStart x m φ r yOut = 0
  · rw [hψ0, norm_zero, zero_pow two_ne_zero, mul_zero, branchAcceptWeight_eq]; simp
  · by_cases hy0 : yOut idx0 = true
    · have hne_w : ∃ w₀ : Fin W → Bool, pdqmaOutVec K V_pcp C N x w₀ r = yOut := by
        by_contra hnex; apply hψ0
        have hnsq : ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 = 0 := by
          rw [pdqmaBranchVec_norm_sq K V_pcp C N outStart x hW_le]
          exact Finset.sum_eq_zero fun wBits hw =>
            absurd ⟨wBits, (Finset.mem_filter.mp hw).2⟩ hnex
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
      obtain ⟨w₀, hw₀_out⟩ := hne_w
      set ρ := (List.ofFn r).take (V_pcp.coins x)
      set dirs := extractDirsNat p B NN ((List.ofFn r).drop (C n))
      set v0 := listToVec (N := NN) p dirs.1
      set v1 := listToVec (N := NN) p dirs.2.1
      set v2 := listToVec (N := NN) p dirs.2.2.1
      set v3 := listToVec (N := NN) p dirs.2.2.2
      set qs := V_pcp.queries (x, ρ)
      set w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
      set w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
      obtain ⟨U_nat, hU_nat_eq⟩ : ∃ U_nat,
          U_nat = buildFiberBasisNat K V_pcp p B NN x ρ ((List.ofFn r).drop (C n)) := ⟨_, rfl⟩
      set U := rrefBasis [w' - w, v0, v1, v2, v3]
      have hU_rref : IsRREF U := isRREF_rrefBasis _
      obtain ⟨hU_wf, hU_eq, hU_le5, hbit0, hpack₀, _⟩ :=
        pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge w₀ r
      rw [← hU_nat_eq] at hU_wf hU_eq hU_le5 hpack₀
      have hU_eq' : basisToZMod (N := NN) p U_nat = U := hU_eq
      have hlenU : U_nat.length = U.length := by rw [← hU_eq', basisToZMod_length U_nat hU_wf]
      set zRaw₀ := unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b))
      set z₀ := listToVec (N := NN) p zRaw₀
      have hbit0_t : (pdqmaOutBits K V_pcp C N x w₀ r).getD 0 false = true :=
        (congrFun hw₀_out idx0).trans hy0
      rw [hbit0, Bool.and_eq_true] at hbit0_t
      set e := (canonRep U w z₀).2
      have hz₀_rep : canonRep U w z₀ = (true, e) := Prod.ext hbit0_t.1 rfl
      have hnot_cons : ¬ FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f e :=
        fun hc => hnot ⟨hy0, w₀, hw₀_out, hc⟩
      let μ (s : Fin m → Bool) : ℝ :=
        ‖(pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp s‖ ^ 2 /
          ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2
      have hμ_nn (s : Fin m → Bool) : 0 ≤ μ s := div_nonneg (sq_nonneg _) (sq_nonneg _)
      have hμ_sum : ∑ s : Fin m → Bool, μ s = 1 := by
        dsimp only [μ]; rw [← Finset.sum_div, ← EuclideanSpace.norm_sq_eq]
        exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ0))
      let Punc := Finset.univ.filter fun t : Fin (U_nat.length + 1) → ZMod p =>
        t (Fin.last U_nat.length) ≠ 0
      let ptOf (t : Fin (U_nat.length + 1) → ZMod p) : Fin NN → ZMod p :=
        pointOfCoords (basisToZMod (N := NN) p U_nat) w e
          (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
            (congrArg (· + 1) (basisToZMod_length U_nat hU_wf))⟩)
      let BadPairs : Finset ((Fin (U_nat.length + 1) → ZMod p) × ZMod p) :=
        (Punc ×ˢ (Finset.univ : Finset (ZMod p))).filter fun pr => pr.2 ≠ f (ptOf pr.1)
      let evBad (t : Fin (U_nat.length + 1) → ZMod p) (yBad : ZMod p)
          (s : Fin q → (Fin m → Bool)) : Prop :=
        let zPt := ptOf t
        let sA := pdqmaPostState K V_pcp C N outStart x m (encZY hb_lt zPt yBad) r
        let sB := pdqmaPostState K V_pcp C N outStart x m (encZY hb_lt zPt (f zPt)) r
        c0 ≤ (Finset.univ.filter fun j : Fin q => s j = sA).card ∧ ∀ j : Fin q, s j ≠ sB
      have hacc_implies_bad (s : Fin q → (Fin m → Bool))
          (hsupp : ∀ j : Fin q, (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp (s j) ≠ 0)
          (hacc : pdqmaAcceptFn K hK V_pcp C N outStart (x, List.ofFn fun j => List.ofFn (s j)) =
            true) :
          ∃ pair ∈ BadPairs, evBad pair.1 pair.2 s := by
        have hwj (j : Fin q) : ∃ wBits, pdqmaOutVec K V_pcp C N x wBits r = yOut ∧
            pdqmaPostState K V_pcp C N outStart x m wBits r = s j := by
          by_contra hnex; have := hsupp j
          rw [pdqmaBranchVec_apply K V_pcp C N outStart x hW_le,
            ite_eq_right_of_eq_false _ _ (eq_false hnex)] at this
          exact this rfl
        choose wB hwB_out hwB_post using hwj
        let S := List.ofFn fun j : Fin q => List.ofFn (s j)
        have hS_len : S.length = pdqmaSamples K N x.length := by
          simp only [S, List.length_ofFn, hq_eq]
        have hS_pos : 0 < pdqmaSamples K N x.length := hq_eq ▸ hq_pos
        change pdqmaAcceptFn K hK V_pcp C N outStart (x, S) = true at hacc
        rw [pdqmaAcceptFn_eq] at hacc; dsimp only at hacc
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hS_len, hS_pos.ne']))] at hacc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
        rcases hacc with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hsamplesOk⟩, hbuilt1⟩, hlowOk⟩, hvalW_lt⟩, hvalW'_lt⟩, hverd⟩
        rw [← hp_eq] at hsamplesOk hbuilt1 hlowOk hvalW_lt hvalW'_lt hverd
        rw [← hc0_eq] at hbuilt1 hlowOk hvalW_lt hvalW'_lt hverd
        set s0 := S.getD 0 []
        have hs0_eq : s0 = List.ofFn (s ⟨0, hq_pos⟩) := by
          dsimp only [s0, S]; rw [List.getD_eq_getElem _ _ (by simp [hq_pos]), List.getElem_ofFn]
        have ⟨hρ0, hv0, _⟩ := pdqmaPost_drop_eq K V_pcp C N outStart x hC_ge hWR_le
          (wB ⟨0, hq_pos⟩) r
        rw [hwB_post ⟨0, hq_pos⟩] at hρ0 hv0
        have hWR_OS : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤
            outStart x.length := by
          dsimp only [W, R, OS, n] at hOS_in; omega
        have he_drop : ((s0.drop (OS + 1)).take (NN * b)) =
            ((pdqmaOutBits K V_pcp C N x (wB ⟨0, hq_pos⟩) r).drop 1).take (NN * b) := by
          have hlen_o : (pdqmaOutBits K V_pcp C N x (wB ⟨0, hq_pos⟩) r).length = outL :=
            (pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge (wB ⟨0, hq_pos⟩) r).2.2.2.2.2
          have houtL_eq : 1 + NN * b = outL := rfl
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, hs0_eq, List.length_ofFn, hlen_o]; omega
          · intro i hi _
            simp only [List.length_take, List.length_drop, hs0_eq, List.length_ofFn] at hi
            have hilt : i < NN * b := lt_of_lt_of_le hi (Nat.min_le_left _ _)
            have h1i : 1 + i < fiberOutLen K N x.length := by change 1 + i < outL; omega
            have hi_m : OS + 1 + i < m := by
              dsimp only [OS, outL] at hOS_le ⊢; rw [fiberOutLen_eq] at hOS_le; omega
            have hi_m' : OS + (1 + i) < m := by omega
            simp only [List.getElem_take, List.getElem_drop, hs0_eq, List.getElem_ofFn]
            have h1 : s ⟨0, hq_pos⟩ ⟨OS + 1 + i, hi_m⟩ =
                pdqmaPostState K V_pcp C N outStart x m (wB ⟨0, hq_pos⟩) r ⟨OS + 1 + i, hi_m⟩ :=
              congrFun (hwB_post ⟨0, hq_pos⟩).symm _
            rw [h1]
            have hk := pdqmaPostState_out_eq K V_pcp C N outStart x hWR_OS hOS_le
              (wB ⟨0, hq_pos⟩) r (1 + i) h1i
            have hidx : (⟨OS + 1 + i, hi_m⟩ : Fin m) = ⟨OS + (1 + i), hi_m'⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hk, List.getD_eq_getElem _ _ (by rw [hlen_o, ← houtL_eq]; omega)]
        have hout_bits_eq0 := pdqmaOutBits_eq_of_outVec_eq K V_pcp C N x r
          ((hwB_out ⟨0, hq_pos⟩).trans hw₀_out.symm)
        have he_vec : listToVec (N := NN) p
            (unpackRawUnaryList p b NN (((List.ofFn (s ⟨0, hq_pos⟩)).drop (OS +
              1)).take (NN * b))) =
            e := by
          have he_nat_eq : unpackRawUnaryList p b NN
              (((List.ofFn (s ⟨0, hq_pos⟩)).drop (OS + 1)).take (NN * b)) =
              (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0)) zRaw₀).2 := by
            rw [← hs0_eq, he_drop, hout_bits_eq0]; exact hpack₀
          rw [he_nat_eq]
          have hcr0 := canonRepNat_eq_canonRep (p := p) U_nat hU_wf
            (length_queryToFieldVec NN (qs.getD 0 0))
            (length_unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b)))
          rw [hU_eq, listToVec_queryToFieldVec] at hcr0; exact hcr0.2
        set zyList := S.map (decodeSampleZY p b NN)
        have hzy_inRange :
            ∀ zy ∈ zyList, zy.1.length = NN ∧ (∀ a ∈ zy.1, a < p) ∧ zy.2 < p := by
          intro zy hzy
          have hmem := (List.all_eq_true.mp hsamplesOk) zy hzy
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmem
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hzy
          exact ⟨length_unpackRawUnaryList _ _ _ _, hmem.1, hmem.2⟩
        have hwB_enc (j : Fin q) :
            let dec := decodeSampleZY p b NN (List.ofFn (s j))
            wB j = encZY hb_lt (listToVec (N := NN) p dec.1) ((dec.2 : ℕ) : ZMod p) := by
          intro dec
          have ⟨_, hlt1, hlt2⟩ := hzy_inRange dec
            (List.mem_map.mpr ⟨List.ofFn (s j), List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩)
          have htw := (pdqmaPost_drop_eq K V_pcp C N outStart x hC_ge hWR_le (wB j) r).2.2
          rw [hwB_post j] at htw
          have hdec_eq : dec = decodeSampleZY p b NN (List.ofFn (wB j)) := by
            dsimp only [dec]; rw [decodeSampleZY_eq, decodeSampleZY_eq]
            have hNb_le : NN * b ≤ W := Nat.mul_le_mul_right b (Nat.le_succ NN)
            have hNb_add : NN * b + b ≤ W := le_of_eq (Nat.succ_mul NN b).symm
            have htakeNb : (List.ofFn (s j)).take (NN * b) = (List.ofFn (wB j)).take (NN * b) := by
              rw [← htw, List.take_take, Nat.min_eq_left hNb_le]
            have hdropNb : ((List.ofFn (s j)).drop (NN * b)).take b =
                ((List.ofFn (wB j)).drop (NN * b)).take b := by
              have hW_sub : b ≤ W - NN * b := by
                dsimp only [W, NN, b]; rw [fiberWitLen_eq, Nat.succ_mul]; omega
              rw [← htw, List.drop_take, List.take_take, Nat.min_eq_left hW_sub]
            rw [htakeNb, hdropNb]
          rw [hdec_eq] at hlt1 hlt2 ⊢
          exact wBits_eq_encZY_of_inRange hb_lt (wB j)
            (List.all_eq_true.mpr fun a ha => decide_eq_true (hlt1 a ha)) hlt2
        rw [hs0_eq, hρ0] at hbuilt1 hlowOk hvalW_lt hvalW'_lt hverd
        have hU_simp : buildFiberBasisNat K V_pcp p B NN x ρ
            ((List.ofFn (s ⟨0, hq_pos⟩)).drop (W + C n)) = U_nat := by
          rw [hU_nat_eq, buildFiberBasisNat_eq, buildFiberBasisNat_eq, hp_eq, hv0]
        rw [hU_simp] at hbuilt1 hlowOk hvalW_lt hvalW'_lt hverd
        have ⟨hbuilt_iff, hbuilt_val⟩ := pdqmaBuildTable_spec (c0 := c0) U_nat hU_le5 hU_wf
          (queryToFieldVec NN (qs.getD 0 0))
          (unpackRawUnaryList p b NN (((List.ofFn (s ⟨0, hq_pos⟩)).drop (OS + 1)).take (NN * b)))
          (length_queryToFieldVec _ _) (length_unpackRawUnaryList _ _ _ _) zyList hzy_inRange
        rw [listToVec_queryToFieldVec, he_vec] at hbuilt_iff hbuilt_val
        have hall_hits := hbuilt_iff.mp hbuilt1
        by_contra hno_bad
        apply hnot_cons
        have htab_eq_f (t : Fin (U_nat.length + 1) → ZMod p)
            (htne : t (Fin.last U_nat.length) ≠ 0) :
            ((pdqmaBuildTable p c0 U_nat (queryToFieldVec NN (qs.getD 0 0))
              (unpackRawUnaryList p b NN
                (((List.ofFn (s ⟨0, hq_pos⟩)).drop (OS + 1)).take (NN * b))) zyList).2.getD
                (gridIdx p fun i => ⟨(t i).val, (t i).val_lt⟩) 0 : ZMod p) =
              f (ptOf t) := by
          have ⟨hc0_ge, hsame⟩ := hall_hits t htne
          have hpos : 0 < (zyList.filter fun zy =>
              decide (listToVec (N := NN) p zy.1 = ptOf t)).length :=
            lt_of_lt_of_le (by omega) hc0_ge
          let y0_nat := ((zyList.filter fun zy =>
              decide (listToVec (N := NN) p zy.1 = ptOf t)).getD 0 ([], 0)).2
          have hy0_mem := List.getElem_mem hpos (l := zyList.filter fun zy =>
              decide (listToVec (N := NN) p zy.1 = ptOf t))
          have hy0_lt : y0_nat < p := by
            dsimp only [y0_nat]; rw [List.getD_eq_getElem _ _ hpos]
            exact (hzy_inRange _ (List.mem_filter.mp hy0_mem).1).2.2
          let y0 : ZMod p := (y0_nat : ZMod p)
          have hy0_eq : y0 = f (ptOf t) := by
            by_contra hne; apply hno_bad
            refine ⟨(t, y0), ?_, ?_⟩
            · dsimp only [BadPairs, Punc]
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htne⟩, Finset.mem_univ _⟩, hne⟩
            dsimp only [evBad]
            have hcount_eq :
                (Finset.univ.filter fun j : Fin q =>
                  s j = pdqmaPostState K V_pcp C N outStart x m
                    (encZY hb_lt (ptOf t) y0) r).card =
                (zyList.filter fun zy => decide (listToVec (N := NN) p zy.1 = ptOf t)).length := by
              have hzy_fn : zyList = (List.finRange q).map fun j =>
                  decodeSampleZY p b NN (List.ofFn (s j)) := by
                dsimp only [zyList, S]; rw [List.map_ofFn, List.ofFn_eq_map]; rfl
              rw [hzy_fn, List.filter_map, List.length_map]
              have hpred (j : Fin q) :
                  decide (listToVec (N := NN) p (decodeSampleZY p b NN (List.ofFn (s j))).1 =
                    ptOf t) =
                  decide (s j =
                    pdqmaPostState K V_pcp C N outStart x m (encZY hb_lt (ptOf t) y0) r) := by
                rw [decide_eq_decide]; constructor
                · intro hz_eq
                  have hmem_f : decodeSampleZY p b NN (List.ofFn (s j)) ∈
                      zyList.filter fun zy => decide (listToVec (N := NN) p zy.1 = ptOf t) :=
                    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨List.ofFn (s j),
                      List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩, decide_eq_true hz_eq⟩
                  have hy_eq : (decodeSampleZY p b NN (List.ofFn (s j))).2 = y0_nat := by
                    have := hsame _ hmem_f _ hy0_mem
                    dsimp only [y0_nat]; rwa [List.getD_eq_getElem _ _ hpos]
                  rw [← hwB_post j, hwB_enc j, hz_eq, hy_eq]
                · intro hs_eq
                  have hdec_eq : decodeSampleZY p b NN (List.ofFn (s j)) =
                      (List.ofFn fun i => (ptOf t i).val, y0.val) := by
                    rw [hs_eq]
                    have hsplit :
                        List.ofFn (pdqmaPostState K V_pcp C N outStart x m
                            (encZY hb_lt (ptOf t) y0) r) =
                          List.ofFn (encZY hb_lt (ptOf t) y0) ++
                            (List.ofFn (pdqmaPostState K V_pcp C N outStart x m
                              (encZY hb_lt (ptOf t) y0) r)).drop W := by
                      have htk := (pdqmaPost_drop_eq K V_pcp C N outStart x hC_ge hWR_le
                        (encZY hb_lt (ptOf t) y0) r).2.2
                      exact (List.take_append_drop W _).symm.trans (congrArg (· ++ _) htk)
                    rw [hsplit]; exact decodeSampleZY_encZY_append hb_lt _ _ _
                  rw [hdec_eq]; funext k; rw [listToVec_apply]
                  rw [List.getD_eq_getElem _ _ (by simp [k.isLt]), List.getElem_ofFn,
                    ZMod.natCast_zmod_val]
              dsimp only [Function.comp_def]
              rw [List.filter_congr fun j _ => hpred j,
                ← List.toFinset_card_of_nodup ((List.nodup_finRange q).filter _)]
              exact congrArg Finset.card (by ext j; simp)
            refine ⟨hcount_eq.symm ▸ hc0_ge, fun j hsj => ?_⟩
            have hdec_eq : decodeSampleZY p b NN (List.ofFn (s j)) =
                (List.ofFn fun i => (ptOf t i).val, (f (ptOf t)).val) := by
              rw [hsj]
              have hsplit :
                  List.ofFn (pdqmaPostState K V_pcp C N outStart x m
                      (encZY hb_lt (ptOf t) (f (ptOf t))) r) =
                    List.ofFn (encZY hb_lt (ptOf t) (f (ptOf t))) ++
                      (List.ofFn (pdqmaPostState K V_pcp C N outStart x m
                        (encZY hb_lt (ptOf t) (f (ptOf t))) r)).drop W := by
                have htk := (pdqmaPost_drop_eq K V_pcp C N outStart x hC_ge hWR_le
                  (encZY hb_lt (ptOf t) (f (ptOf t))) r).2.2
                exact (List.take_append_drop W _).symm.trans (congrArg (· ++ _) htk)
              rw [hsplit]; exact decodeSampleZY_encZY_append hb_lt _ _ _
            have hz_eq : listToVec (N := NN) p (decodeSampleZY p b NN (List.ofFn (s j))).1 =
                ptOf t := by
              rw [hdec_eq]; funext k; rw [listToVec_apply]
              rw [List.getD_eq_getElem _ _ (by simp [k.isLt]), List.getElem_ofFn,
                ZMod.natCast_zmod_val]
            have hmem_f : decodeSampleZY p b NN (List.ofFn (s j)) ∈
                zyList.filter fun zy => decide (listToVec (N := NN) p zy.1 = ptOf t) :=
              List.mem_filter.mpr ⟨List.mem_map.mpr ⟨List.ofFn (s j),
                List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩, decide_eq_true hz_eq⟩
            have hy_eq : (f (ptOf t)).val = y0_nat := by
              have := hsame _ hmem_f _ hy0_mem
              rw [hdec_eq] at this; dsimp only [y0_nat]; rwa [List.getD_eq_getElem _ _ hpos]
            exact hne (ZMod.val_injective p ((ZMod.val_natCast_of_lt hy0_lt).trans hy_eq.symm))
          rw [hbuilt_val t htne]; exact hy0_eq
        exact (table_agree_fiberConsGood_iff hK V_pcp x ρ v0 v1 v2 v3 e f
          U_nat hU_le5 hU_wf hU_eq _ htab_eq_f).mp ⟨hlowOk, hvalW_lt, hvalW'_lt, hverd⟩
      have hpair_bound (pair : (Fin (U_nat.length + 1) → ZMod p) × ZMod p)
          (hpair : pair ∈ BadPairs) :
          (∑ s : Fin q → (Fin m → Bool),
            (if evBad pair.1 pair.2 s then (1 : ℝ) else 0) * ∏ j : Fin q, μ (s j)) ≤
            (1 / 2 : ℝ) ^ c0 := by
        rcases pair with ⟨t, yBad⟩
        dsimp only [BadPairs, Punc] at hpair
        have htne : t (Fin.last U_nat.length) ≠ 0 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpair).1).1).2
        have hyne : yBad ≠ f (ptOf t) := (Finset.mem_filter.mp hpair).2
        have hrep_zPt : canonRep (basisToZMod (N := NN) p U_nat) w (ptOf t) = (true, e) := by
          rw [hU_eq]
          have hgen : ∀ (U₁ U₂ : List (Fin NN × (Fin NN → ZMod p))) (h : U₁ = U₂)
              (g : Fin (U₁.length + 1) → ZMod p),
              pointOfCoords U₁ w e g =
                pointOfCoords U₂ w e (fun i =>
                  g ⟨i.val, lt_of_lt_of_eq i.isLt
                    (congrArg (· + 1) (congrArg List.length h.symm))⟩) := by
            rintro U₁ _ rfl g; rfl
          have hpt : ptOf t = pointOfCoords U w e
              (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) hlenU.symm)⟩) :=
            hgen _ _ hU_eq _
          rw [hpt]
          exact canonRep_pointOfCoords hU_rref w z₀ hz₀_rep _ (by simpa [Fin.last,
            hlenU] using htne)
        exact pdqmaLower_pair_bound V_pcp C N outStart x hC_ge hp_eq hb_lt hW_le φ r yOut w₀
          hw₀_out U_nat hU_nat_eq hU_wf hU_eq hbit0_t.2 e (by rw [hU_eq]; exact hz₀_rep)
          (ptOf t) hrep_zPt yBad (f (ptOf t)) hyne (hf_max (ptOf t) yBad) μ (fun _ => rfl)
          hμ_nn hμ_sum
      have hBadPairs_card : (BadPairs.card : ℝ) ≤ (2 : ℝ) ^ (7 * b) := by
        have h1 : BadPairs.card ≤ p ^ 7 := by
          calc BadPairs.card
              ≤ (Punc ×ˢ (Finset.univ : Finset (ZMod p))).card := Finset.card_filter_le _ _
            _ = Punc.card * p := by rw [Finset.card_product, Finset.card_univ, ZMod.card]
            _ ≤ p ^ (U_nat.length + 1) * p := Nat.mul_le_mul_right p (by
                  calc Punc.card ≤ (Finset.univ : Finset (Fin (U_nat.length + 1) →
                    ZMod p)).card :=
                        Finset.card_filter_le _ _
                    _ = p ^ (U_nat.length + 1) := by simp [ZMod.card])
            _ ≤ p ^ 6 * p := Nat.mul_le_mul_right p (Nat.pow_le_pow_right hp_pos (by omega))
            _ = p ^ 7 := by ring
        have h2 : p ^ 7 ≤ (2 ^ b) ^ 7 := Nat.pow_le_pow_left hb_lt.le 7
        rw [← pow_mul, mul_comm] at h2; exact_mod_cast h1.trans h2
      rw [branchAcceptWeight_eq]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (norm_ne_zero_iff.mpr hψ0)),
        mul_comm (1 / 1000 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc (∑ s : Fin q → (Fin m → Bool),
            (if pdqmaAcceptFn K hK V_pcp C N outStart (x, List.ofFn fun j => List.ofFn (s j)) then
              (1 : ℝ) else 0) * ∏ j : Fin q, μ (s j))
          ≤ ∑ s : Fin q → (Fin m → Bool),
              (∑ pair ∈ BadPairs, if evBad pair.1 pair.2 s then (1 : ℝ) else 0) *
                ∏ j : Fin q, μ (s j) := by
            refine Finset.sum_le_sum fun s _ => ?_
            by_cases hacc : pdqmaAcceptFn K hK V_pcp C N outStart
                (x, List.ofFn fun j => List.ofFn (s j)) = true
            · by_cases hsupp : ∀ j : Fin q,
                  (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp (s j) ≠ 0
              · obtain ⟨pair, hp_mem, hp_ev⟩ := hacc_implies_bad s hsupp hacc
                rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
                refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => hμ_nn _)
                have hle := Finset.single_le_sum
                  (f := fun pr : (Fin (U_nat.length + 1) → ZMod p) × ZMod p =>
                    if evBad pr.1 pr.2 s then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hp_mem
                simpa [hp_ev] using hle
              · have hex0 : ∃ j₀ : Fin q,
                    (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp (s j₀) = 0 := by
                  by_contra hno; apply hsupp; intro j h0; exact hno ⟨j, h0⟩
                obtain ⟨j₀, hj₀⟩ := hex0
                have hprod0 : ∏ j : Fin q, μ (s j) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [μ, hj₀])
                rw [hprod0, mul_zero, mul_zero]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hacc), zero_mul]
              exact mul_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                (Finset.prod_nonneg fun j _ => hμ_nn _)
        _ = ∑ pair ∈ BadPairs, ∑ s : Fin q → (Fin m → Bool),
              (if evBad pair.1 pair.2 s then (1 : ℝ) else 0) * ∏ j : Fin q, μ (s j) := by
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        _ ≤ ∑ _pair ∈ BadPairs, (1 / 2 : ℝ) ^ c0 := Finset.sum_le_sum hpair_bound
        _ = (BadPairs.card : ℝ) * (1 / 2 : ℝ) ^ c0 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (BadPairs.card : ℝ) * (1 / 2 : ℝ) ^ (7 * b + 20) := by rw [hc0_eq]; rfl
        _ ≤ (2 : ℝ) ^ (7 * b) * (1 / 2 : ℝ) ^ (7 * b + 20) :=
            mul_le_mul_of_nonneg_right hBadPairs_card (by positivity)
        _ = 1 / (2 : ℝ) ^ 20 := by
            rw [one_div, inv_pow, pow_add, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (by positivity), one_mul, one_div]
        _ ≤ 1 / 1000 := by norm_num
    · have hy_false : yOut idx0 = false := Bool.eq_false_iff.mpr hy0
      have hzero_acc :
          branchAcceptWeight (q := q) (pdqmaAcceptFn K hK V_pcp C N outStart) x
            (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) = 0 := by
        rw [branchAcceptWeight_eq]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (norm_ne_zero_iff.mpr hψ0))]
        convert mul_zero (‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2)
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hsupp :
            (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp (s ⟨0, hq_pos⟩) = 0
        · have hprod0 : ∏ j : Fin q,
              ‖(pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp (s j)‖ ^ 2 /
              ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨0, hq_pos⟩) (by simp [hsupp])
          rw [hprod0, mul_zero]
        · have hex : ∃ wBits, pdqmaOutVec K V_pcp C N x wBits r = yOut ∧
              pdqmaPostState K V_pcp C N outStart x m wBits r = s ⟨0, hq_pos⟩ := by
            by_contra hnex
            rw [pdqmaBranchVec_apply K V_pcp C N outStart x hW_le,
              ite_eq_right_of_eq_false _ _ (eq_false hnex)] at hsupp
            exact hsupp rfl
          obtain ⟨w₀, hw₀_out, hw₀_post⟩ := hex
          have hacc_false : pdqmaAcceptFn K hK V_pcp C N outStart
              (x, List.ofFn fun j => List.ofFn (s j)) = false := by
            let S := List.ofFn fun j : Fin q => List.ofFn (s j)
            have hS_len : S.length = pdqmaSamples K N x.length := by
              simp only [S, List.length_ofFn, hq_eq]
            have hS_pos : 0 < pdqmaSamples K N x.length := hq_eq ▸ hq_pos
            change pdqmaAcceptFn K hK V_pcp C N outStart (x, S) = false
            rw [pdqmaAcceptFn_eq]; dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hS_len, hS_pos.ne']))]
            have hbit_f : (S.getD 0 []).getD OS false = false := by
              have hOS_lt : OS < m := by omega
              have hs0 : S.getD 0 [] = List.ofFn (s ⟨0, hq_pos⟩) := by
                dsimp only [S]
                rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hq_pos),
                  List.getElem_ofFn]
              rw [hs0, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hOS_lt),
                List.getElem_ofFn, ← hw₀_post]
              have h0 := pdqmaPostState_out_eq K V_pcp C N outStart x
                (by dsimp only [W, R, OS, n] at hOS_in; omega) hOS_le
                w₀ r 0 (by rw [fiberOutLen_eq]; omega)
              simpa only [Nat.add_zero] using
                h0.trans ((congrFun hw₀_out ⟨0, by rw [fiberOutLen_eq]; omega⟩).trans hy_false)
            rw [hbit_f]; simp
          simp [hacc_false]
      rw [hzero_acc]; exact mul_nonneg (by norm_num) (sq_nonneg _)

private theorem pdqmaLower_sound {K : ℕ} (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (hV_pt : V_pcp.PolyTime encBits (encFin K))
    (C N outStart : ℕ → ℕ) (gen : List Bool → List GateCode)
    (hC_pt : ComputableInPolyTime C encUnary encUnary)
    (hN_pt : ComputableInPolyTime N encUnary encUnary)
    (hOS_pt : ComputableInPolyTime outStart encUnary encUnary)
    (hgen_pt : ComputableInPolyTime gen encBits (encList encGateCode))
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + fiberOutLen K N x.length ≤ W →
      GateCode.IsClassical W (gen x))
    (hgen_sem : ∀ (x : List Bool) (W : ℕ), outStart x.length + fiberOutLen K N x.length ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, fiberInLen K C N x.length ≤ p → p < outStart x.length → readBit X p = false) →
      let inp := (List.range (fiberInLen K C N x.length)).map (readBit X)
      ∀ p, readBit (GateCode.classicalRun (gen x) X) p =
        if outStart x.length ≤ p ∧ p < outStart x.length + fiberOutLen K N x.length then
          readBit X p ^^ (fiberMapBits K V_pcp C N (x.length, inp ++ x)).getD
            (p - outStart x.length) false
        else readBit X p)
    (x : List Bool) (hC_ge : V_pcp.coins x ≤ C x.length) (hN6 : 6 ≤ N x.length)
    (hqs_len : ∀ ρ, ρ.length = V_pcp.coins x → (V_pcp.queries (x, ρ)).length ≤ 2)
    (hsound : ∀ pf : ℕ → Fin K, V_pcp.acceptProb x pf ≤ 1 / 1000)
    (φ : Qubits (fiberWitLen K N x.length)) (hφ_unit : ‖φ‖ = 1) :
    let V := pdqmaLowerVerifier K hK V_pcp hV_pt C N outStart gen hC_pt hN_pt hOS_pt hgen_pt
      hOS_ge hgen_cls
    V.acceptProb x φ ≤ 1 / 3 := by
  intro V
  classical
  let n := x.length
  obtain ⟨p, hp_eq⟩ : ∃ p, p = fiberPrime K N n := ⟨_, rfl⟩
  let b := fiberElemBits K N n
  let B := fiberRandBits K N n
  let NN := N n
  let W := fiberWitLen K N n
  let R := fiberCoinsLen K C N n
  let OS := outStart n
  let outL := fiberOutLen K N n
  let idx0 : Fin outL := ⟨0, by dsimp only [outL]; rw [fiberOutLen_eq]; omega⟩
  let m := V.width n
  obtain ⟨c0, hc0_eq⟩ : ∃ c0, c0 = pdqmaC0 K N n := ⟨_, rfl⟩
  obtain ⟨q, hq_eq⟩ : ∃ q, q = pdqmaSamples K N n := ⟨_, rfl⟩
  have ⟨hp_prime, _, hp_large, hp_deg_ge⟩ := hp_eq ▸ fiberPrime_spec K N n
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hfp_pos : 0 < fiberPrime K N n := hp_eq ▸ hp_pos
  have hb_lt : p < 2 ^ b := hp_eq ▸ fiberPrime_lt_two_pow_elemBits K N n
  have hNN_deg : 30000 * NN < p := by omega
  have hOS_in : W + R + n + 1 ≤ OS := hOS_ge n
  have hm_eq : m = OS + outL + 2 := by
    change W + (pdqmaTotalWidth K N outStart n - W) = OS + outL + 2
    exact Nat.add_sub_of_le (by rw [pdqmaTotalWidth_eq]; omega)
  have hW_le : W ≤ m := by omega
  have hmax (z : Fin NN → ZMod p) :
      ∃ y₀ : ZMod p, ∀ y : ZMod p,
        ‖φ.ofLp (encZY hb_lt z y)‖ ^ 2 ≤ ‖φ.ofLp (encZY hb_lt z y₀)‖ ^ 2 := by
    obtain ⟨y₀, _, hy₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
      (fun y => ‖φ.ofLp (encZY hb_lt z y)‖ ^ 2) Finset.univ_nonempty
    exact ⟨y₀, fun y => hy₀ y (Finset.mem_univ y)⟩
  let f (z : Fin NN → ZMod p) : ZMod p := Classical.choose (hmax z)
  have hf_max (z : Fin NN → ZMod p) (y : ZMod p) :
      ‖φ.ofLp (encZY hb_lt z y)‖ ^ 2 ≤ ‖φ.ofLp (encZY hb_lt z (f z))‖ ^ 2 :=
    Classical.choose_spec (hmax z) y
  let BranchConsGood (r : Fin R → Bool) (yOut : Fin outL → Bool) : Prop :=
    yOut idx0 = true ∧
    ∃ w₀ : Fin W → Bool, pdqmaOutVec K V_pcp C N x w₀ r = yOut ∧
      let ρ := (List.ofFn r).take (V_pcp.coins x)
      let dirs := extractDirsNat p B NN ((List.ofFn r).drop (C n))
      let v0 := listToVec (N := NN) p dirs.1
      let v1 := listToVec (N := NN) p dirs.2.1
      let v2 := listToVec (N := NN) p dirs.2.2.1
      let v3 := listToVec (N := NN) p dirs.2.2.2
      let qs := V_pcp.queries (x, ρ)
      let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
      let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
      let U := rrefBasis [w' - w, v0, v1, v2, v3]
      let z₀ := listToVec (N := NN) p (unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b)))
      FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z₀).2
  have hbad_branch (r : Fin R → Bool) (yOut : Fin outL → Bool)
      (hnot : ¬ BranchConsGood r yOut) :
      branchAcceptWeight (q := q) V.accept x
        (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) ≤
        (1 / 1000 : ℝ) * ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 :=
    pdqmaLower_bad_branch hK V_pcp C N outStart x hC_ge hOS_in hp_eq hc0_eq hq_eq hm_eq hb_lt φ f
      hf_max r yOut hnot
  rw [pdqmaLower_acceptProb_eq K hK V_pcp hV_pt C N outStart gen hC_pt hN_pt hOS_pt hgen_pt
    hOS_ge hgen_cls hgen_sem x φ]
  change (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
    branchAcceptWeight (q := pdqmaSamples K N x.length) V.accept x
      (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) ≤ 1 / 3
  have hq_rew :
      (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
        branchAcceptWeight (q := pdqmaSamples K N x.length) V.accept x
          (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) =
      (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
        branchAcceptWeight (q := q) V.accept x
          (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) := by
    refine congrArg ((1 / (2 : ℝ) ^ R) * ·)
      (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun yOut _ => ?_)
    rw [hq_eq]
  rw [hq_rew]
  have hsplit_sum :
      (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
        branchAcceptWeight (q := q) V.accept x
          (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) ≤
      (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
        (if BranchConsGood r yOut then
          ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 else 0) +
      (1 / 1000 : ℝ) * ((1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
        ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2) := by
    have hterm (r : Fin R → Bool) (yOut : Fin outL → Bool) :
        branchAcceptWeight (q := q) V.accept x
            (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) ≤
          (if BranchConsGood r yOut then
            ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 else 0) +
            (1 / 1000 : ℝ) * ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 := by
      by_cases hg : BranchConsGood r yOut
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
        have h1 := branchAcceptWeight_le_norm_sq (q := q) V.accept x
          (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut)
        have h2 : 0 ≤ (1 / 1000 : ℝ) * ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 :=
          mul_nonneg (by norm_num) (sq_nonneg _)
        linarith
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg), zero_add]
        exact hbad_branch r yOut hg
    calc _ ≤ (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
            ((if BranchConsGood r yOut then
              ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 else 0) +
              (1 / 1000 : ℝ) * ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun yOut _ => hterm r yOut)
            (by positivity)
      _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have htotal_mass :
      (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
        ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 = 1 := by
    have hinner (r : Fin R → Bool) :
        ∑ yOut : Fin outL → Bool, ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 = 1 := by
      simp_rw [pdqmaBranchVec_norm_sq K V_pcp C N outStart x hW_le]
      rw [Finset.sum_fiberwise_of_maps_to (g := fun wBits => pdqmaOutVec K V_pcp C N x wBits r)
        (fun _ _ => Finset.mem_univ _), ← EuclideanSpace.norm_sq_eq, hφ_unit, one_pow]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    exact one_div_mul_cancel (by positivity)
  have hcaseA :
      (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
        (if BranchConsGood r yOut then
          ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 else 0) ≤ 66 / 1000 := by
    let GoodRW (r : Fin R → Bool) (wBits : Fin W → Bool) : Prop :=
      let rBits := List.ofFn r
      let ρ := rBits.take (V_pcp.coins x)
      let dirs := extractDirsNat p B NN (rBits.drop (C n))
      let v0 := listToVec (N := NN) p dirs.1
      let v1 := listToVec (N := NN) p dirs.2.1
      let v2 := listToVec (N := NN) p dirs.2.2.1
      let v3 := listToVec (N := NN) p dirs.2.2.2
      let qs := V_pcp.queries (x, ρ)
      let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
      let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
      let U := rrefBasis [w' - w, v0, v1, v2, v3]
      let z := listToVec (N := NN) p (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b)))
      (canonRep U w z).1 = true ∧
        FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z).2
    have hinner_le (r : Fin R → Bool) :
        (∑ yOut : Fin outL → Bool,
          if BranchConsGood r yOut then
            ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 else 0) ≤
        ∑ wBits : Fin W → Bool, if GoodRW r wBits then ‖φ.ofLp wBits‖ ^ 2 else 0 := by
      have hrew : (∑ yOut : Fin outL → Bool,
          if BranchConsGood r yOut then
            ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 else 0) =
          ∑ yOut : Fin outL → Bool,
            ∑ wBits ∈ Finset.univ.filter (fun wBits => pdqmaOutVec K V_pcp C N x wBits r = yOut),
              if BranchConsGood r yOut then ‖φ.ofLp wBits‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun yOut _ => ?_
        by_cases hg : BranchConsGood r yOut
        · simp [hg, pdqmaBranchVec_norm_sq K V_pcp C N outStart x hW_le]
        · simp [hg]
      rw [hrew]
      have hstep (yOut : Fin outL → Bool) :
          (∑ wBits ∈ Finset.univ.filter (fun wBits => pdqmaOutVec K V_pcp C N x wBits r = yOut),
            if BranchConsGood r yOut then ‖φ.ofLp wBits‖ ^ 2 else 0) ≤
          ∑ wBits ∈ Finset.univ.filter (fun wBits => pdqmaOutVec K V_pcp C N x wBits r = yOut),
            if GoodRW r wBits then ‖φ.ofLp wBits‖ ^ 2 else 0 := by
        refine Finset.sum_le_sum fun wBits hw => ?_
        have hw_out : pdqmaOutVec K V_pcp C N x wBits r = yOut := (Finset.mem_filter.mp hw).2
        by_cases hg : BranchConsGood r yOut
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
          rcases hg with ⟨hy0, w₀, hw₀_out, hcons₀⟩
          have ⟨hU_wf, hU_eq, _, hb_w, hpack_w, hlen_w⟩ :=
            pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge wBits r
          have ⟨_, _, _, _, hpack_0, hlen_0⟩ := pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge w₀ r
          have h0t : (pdqmaOutBits K V_pcp C N x wBits r).getD 0 false = true :=
            (congrFun hw_out ⟨0, by rw [fiberOutLen_eq]; omega⟩).trans hy0
          rw [hb_w, Bool.and_eq_true] at h0t
          have hout_bits_eq := pdqmaOutBits_eq_of_outVec_eq K V_pcp C N x r
            (hw_out.trans hw₀_out.symm)
          have he_nat_eq : (canonRepNat p
                (buildFiberBasisNat K V_pcp p B NN x ((List.ofFn r).take (V_pcp.coins x))
                  ((List.ofFn r).drop (C n)))
                (queryToFieldVec NN
                  ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0))
                (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b)))).2 =
              (canonRepNat p
                (buildFiberBasisNat K V_pcp p B NN x ((List.ofFn r).take (V_pcp.coins x))
                  ((List.ofFn r).drop (C n)))
                (queryToFieldVec NN
                  ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0))
                (unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b)))).2 := by
            rw [← hpack_w, ← hpack_0, hout_bits_eq]
          have hcr_w := canonRepNat_eq_canonRep (p := p)
            (buildFiberBasisNat K V_pcp p B NN x ((List.ofFn r).take (V_pcp.coins x))
              ((List.ofFn r).drop (C n))) hU_wf
            (length_queryToFieldVec NN
              ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0))
            (length_unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b)))
          have hcr_0 := canonRepNat_eq_canonRep (p := p)
            (buildFiberBasisNat K V_pcp p B NN x ((List.ofFn r).take (V_pcp.coins x))
              ((List.ofFn r).drop (C n))) hU_wf
            (length_queryToFieldVec NN
              ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0))
            (length_unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b)))
          rw [hU_eq, listToVec_queryToFieldVec] at hcr_w hcr_0
          have he_eq : (canonRep
                (rrefBasis [bitPoint (bitVecOfNat NN
                    ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 1 0)) -
                  bitPoint (bitVecOfNat NN
                    ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0)),
                  listToVec p (extractDirsNat p B NN ((List.ofFn r).drop (C n))).1,
                  listToVec p (extractDirsNat p B NN ((List.ofFn r).drop (C n))).2.1,
                  listToVec p (extractDirsNat p B NN ((List.ofFn r).drop (C n))).2.2.1,
                  listToVec p (extractDirsNat p B NN ((List.ofFn r).drop (C n))).2.2.2])
                (bitPoint (bitVecOfNat NN
                  ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0)))
                (listToVec (N := NN) p
                  (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b))))).2 =
              (canonRep
                (rrefBasis [bitPoint (bitVecOfNat NN
                    ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 1 0)) -
                  bitPoint (bitVecOfNat NN
                    ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0)),
                  listToVec p (extractDirsNat p B NN ((List.ofFn r).drop (C n))).1,
                  listToVec p (extractDirsNat p B NN ((List.ofFn r).drop (C n))).2.1,
                  listToVec p (extractDirsNat p B NN ((List.ofFn r).drop (C n))).2.2.1,
                  listToVec p (extractDirsNat p B NN ((List.ofFn r).drop (C n))).2.2.2])
                (bitPoint (bitVecOfNat NN
                  ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0)))
                (listToVec (N := NN) p
                  (unpackRawUnaryList p b NN ((List.ofFn w₀).take (NN * b))))).2 := by
            rw [← hcr_w.2, he_nat_eq, hcr_0.2]
          have hcond : GoodRW r wBits := ⟨h0t.1, he_eq.symm ▸ hcons₀⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]; split_ifs <;> positivity
      refine (Finset.sum_le_sum fun yOut _ => hstep yOut).trans ?_
      rw [Finset.sum_fiberwise_of_maps_to (g := fun wBits => pdqmaOutVec K V_pcp C N x wBits r)
        (fun _ _ => Finset.mem_univ _)]
    calc _ ≤ (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ wBits : Fin W → Bool,
            (if GoodRW r wBits then ‖φ.ofLp wBits‖ ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hinner_le r) (by positivity)
      _ = ∑ wBits : Fin W → Bool, ‖φ.ofLp wBits‖ ^ 2 *
            (((Finset.univ.filter fun r : Fin R → Bool => GoodRW r wBits).card : ℝ) /
              (2 : ℝ) ^ R) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun wBits _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ wBits : Fin W → Bool, ‖φ.ofLp wBits‖ ^ 2 * (66 / 1000 : ℝ) := by
          refine Finset.sum_le_sum fun wBits _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hB_eq : B = p.size + NN.size + 30 := by
            dsimp only [B, NN]; rw [fiberRandBits_eq, fiberElemBits_eq, hp_eq]
          have hR_eq : R = C n + 4 * NN * (p.size + NN.size + 30) := by
            change C n + 4 * NN * B = C n + 4 * NN * (p.size + NN.size + 30); rw [hB_eq]
          have hNN_pos : 1 ≤ NN := by dsimp only [NN, n]; omega
          have hfg := fiber_consGood_soundness (C := C n) hK hNN_pos hp_large hNN_deg
            V_pcp x hC_ge hqs_len hsound f
            (listToVec (N := NN) p (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b))))
          have hcard_eq : (Finset.univ.filter fun r : Fin R → Bool => GoodRW r wBits).card =
              (Finset.univ.filter fun r : Fin (C n + 4 * NN * (p.size + NN.size + 30)) → Bool =>
                let rBits := List.ofFn r
                let ρ := rBits.take (V_pcp.coins x)
                let dirs := extractDirsNat p (p.size + NN.size + 30) NN (rBits.drop (C n))
                let v0 := listToVec (N := NN) p dirs.1
                let v1 := listToVec (N := NN) p dirs.2.1
                let v2 := listToVec (N := NN) p dirs.2.2.1
                let v3 := listToVec (N := NN) p dirs.2.2.2
                let qs := V_pcp.queries (x, ρ)
                let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
                let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
                let U := rrefBasis [w' - w, v0, v1, v2, v3]
                let z := listToVec (N := NN) p
                  (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b)))
                (canonRep U w z).1 = true ∧
                  FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z).2).card := by
            refine Finset.card_bij (fun r _ => fun i => r (i.cast hR_eq.symm)) ?_ ?_ ?_
            · intro r hr
              have hrG := (Finset.mem_filter.mp hr).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hofFn : List.ofFn (fun i : Fin (C n + 4 * NN * (p.size + NN.size + 30)) =>
                  r (i.cast hR_eq.symm)) = List.ofFn r := by
                apply List.ext_getElem (by simp [hR_eq])
                intro i hi _
                simp only [List.getElem_ofFn]; rfl
              dsimp only [GoodRW] at hrG
              simpa only [hofFn, hB_eq] using hrG
            · intro r₁ _ r₂ _ h
              funext i
              have := congrFun h (i.cast hR_eq)
              simpa using this
            · intro r' hr'
              refine ⟨fun i => r' (i.cast hR_eq), ?_, funext fun i => by simp⟩
              have hrG := (Finset.mem_filter.mp hr').2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hofFn : List.ofFn (fun i : Fin R => r' (i.cast hR_eq)) = List.ofFn r' := by
                apply List.ext_getElem (by simp [hR_eq])
                intro i hi _
                simp only [List.getElem_ofFn]; rfl
              dsimp only [GoodRW]
              simpa only [hofFn, hB_eq] using hrG
          rw [hcard_eq, hR_eq]; exact hfg
      _ = 66 / 1000 := by
          rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hφ_unit, one_pow, one_mul]
  linarith

/-! ### Part 3: Main Theorems (`NEXP ⊆ PDQMA`, `PDQMA = NEXP`, and Non-Vacuity) -/

/-- **Main lower bound (`NEXP ⊆ PDQMA`, Theorem `thm:pdqma-eq-nexp`)**: every language in `NEXP`
admits a P-uniform `PDQP` verifier with completeness `≥ 2 / 3` and soundness `≤ 1 / 3`. -/
theorem NEXP_subset_PDQMA : NEXP encBits ⊆ PDQMA_std := by
  intro A hA
  obtain ⟨K, hK2, hPCP_eq⟩ := mipnexp_const_alphabet (1 / 1000) (by norm_num) (by norm_num)
  have hK : 0 < K := by omega
  have hA_pcp : A ∈ PCPAlphaPoly 1 (1 / 1000) 2 (encFin K) encBits := hPCP_eq.symm ▸ hA
  obtain ⟨V_pcp, k_c, d_c, hV_pt, hV⟩ := hA_pcp
  let C (n : ℕ) : ℕ := k_c * (n + 1) ^ d_c
  have hC_pt : ComputableInPolyTime C encUnary encUnary :=
    unary_mul' (const k_c) ((unary_pow d_c).comp (unary_add' id' (const 1)))
  have hC_ge (x : List Bool) : V_pcp.coins x ≤ C x.length := by
    simpa [C, encBits_apply] using hV.coins_le x
  obtain ⟨N, hN_pt, hN6, hqs_lt⟩ := exists_query_bitwidth_bound V_pcp hV_pt hC_pt hC_ge
  obtain ⟨outStart, gen, hOS_pt, hgen_pt, hOS_ge, hgen_cls, hgen_sem⟩ :=
    exists_cleanCircuitFamily (computableInPolyTime_fiberInLen K hC_pt hN_pt)
      (computableInPolyTime_fiberOutLen K hN_pt)
      (computableInPolyTime_fiberMapBits K V_pcp hV_pt hC_pt hN_pt)
  refine ⟨pdqmaLowerVerifier K hK V_pcp hV_pt C N outStart gen hC_pt hN_pt hOS_pt hgen_pt
    hOS_ge hgen_cls, fun x => ⟨fun hx => ?_, fun hx φ hφ => ?_⟩⟩
  · obtain ⟨pf, hpf⟩ := hV.complete x hx
    exact pdqmaLower_complete hK V_pcp hV_pt C N outStart gen hC_pt hN_pt hOS_pt hgen_pt
      hOS_ge hgen_cls hgen_sem x (hC_ge x) (hN6 x.length) (hV.length_queries_le x) (hqs_lt x)
      pf hpf
  · exact pdqmaLower_sound hK V_pcp hV_pt C N outStart gen hC_pt hN_pt hOS_pt hgen_pt
      hOS_ge hgen_cls hgen_sem x (hC_ge x) (hN6 x.length) (hV.length_queries_le x)
      (hV.sound x hx) φ hφ

/-- **Theorem `thm:pdqma-eq-nexp`**: `PDQMA = NEXP` (with standard completeness `2 / 3` and
soundness `1 / 3`). -/
theorem thm_pdqma_eq_nexp : PDQMA_std = NEXP encBits :=
  Set.Subset.antisymm PDQMA_subset_NEXP NEXP_subset_PDQMA

/-- Unconditional non-degenerate witness showing that `PDQPVerifier` and `PDQMA_std` are
non-vacuously inhabited on a genuine non-trivial language (`{x | x.getD 0 false = true}`) with
a non-zero witness register, non-empty gate list, positive sample count, and separated acceptance
probabilities `1` (yes-instance) vs. `0` (no-instance). -/
theorem pdqpVerifier_nonvacuity :
    ∃ V : PDQPVerifier,
      V.witnessLength 1 = 1 ∧
      V.gates [true] ≠ [] ∧
      0 < V.samples 1 ∧
      (∃ φ : Qubits (V.witnessLength 1), ‖φ‖ = 1 ∧ V.acceptProb [true] φ = 1) ∧
      (∀ φ : Qubits (V.witnessLength 1), ‖φ‖ = 1 → V.acceptProb [false] φ = 0) := by
  let acceptHead : List Bool × List (List Bool) → Bool := fun p => p.1.getD 0 false
  have hacc_pt : ComputableInPolyTime acceptHead (encPair encBits (encList encBits)) encBool :=
    listGetDWithInput (bitsToList.comp (fst encBits (encList encBits))) (const 0) false
  let V : PDQPVerifier :=
    { witnessLength := fun _ => 1
      ancillaLength := fun _ => 1
      gates := fun _ => [.cnot 0 1]
      samples := fun _ => 1
      accept := acceptHead
      computableInPolyTime_witnessLength := const 1
      computableInPolyTime_ancillaLength := const 1
      computableInPolyTime_gates := const [PDQPGate.cnot 0 1]
      computableInPolyTime_samples := const 1
      computableInPolyTime_accept := hacc_pt
      wellFormed := fun _ g hg => by
        obtain rfl := List.mem_singleton.mp hg
        exact ⟨by omega, by omega, by omega⟩ }
  refine ⟨V, rfl, by simp [V], by simp [V], ?_, ?_⟩
  · let φ₀ : Qubits 1 := ket (fun _ => false)
    have hφ₀ : ‖φ₀‖ = 1 := norm_ket _
    refine ⟨φ₀, hφ₀, ?_⟩
    refine (PDQPVerifier.acceptProb_eq V [true] φ₀).trans ?_
    simp only [V, List.length_singleton, evalBranches_cnot, evalBranches_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    set ψ := applyCNOT (1 + 1) 0 1 (witnessInitState (anc := 1) φ₀)
    have hψ_norm : ‖ψ‖ = 1 := by
      have h1 : ‖applyCNOT (1 + 1) 0 1 (witnessInitState (anc := 1) φ₀)‖ =
          ‖witnessInitState (anc := 1) φ₀‖ := by
        rw [applyCNOT_eq]
        simp only [show (0 : ℕ) < 1 + 1 ∧ (1 : ℕ) < 1 + 1 ∧ (0 : ℕ) ≠ 1 by omega]
        exact LinearIsometryEquiv.norm_map _ _
      rw [h1, norm_witnessInitState, hφ₀]
    have hψ_ne : ‖ψ‖ ≠ 0 := by rw [hψ_norm]; norm_num
    rw [branchAcceptWeight_eq]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hψ_ne), hψ_norm, one_pow, one_mul]
    have hprod_sum :
        (∑ s : Fin 1 → (Fin (1 + 1) → Bool), ∏ j : Fin 1, ‖ψ.ofLp (s j)‖ ^ 2 / 1) = 1 := by
      simp_rw [div_one, Fin.prod_univ_one]
      have heq : (∑ s : Fin 1 → (Fin (1 + 1) → Bool), ‖ψ.ofLp (s 0)‖ ^ 2) =
          ∑ x : Fin (1 + 1) → Bool, ‖ψ.ofLp x‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (1 + 1) → Bool)) _ _ fun _ => rfl
      rw [heq, ← EuclideanSpace.norm_sq_eq, hψ_norm, one_pow]
    simp only [acceptHead, List.getD_cons_zero, ↓reduceIte, one_mul]
    exact hprod_sum
  · intro φ _
    refine (PDQPVerifier.acceptProb_eq V [false] φ).trans ?_
    simp only [V, List.length_singleton, evalBranches_cnot, evalBranches_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [branchAcceptWeight_eq]
    split_ifs
    · rfl
    · simp [acceptHead]

end Papers.arxiv_2403_02543
