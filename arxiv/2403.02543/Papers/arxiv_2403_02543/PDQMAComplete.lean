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

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.PDQMALowerCore
public import Papers.arxiv_2403_02543.PDQMAProtocol

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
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
import Papers.arxiv_2403_02543.PCPOuterCodec
import Papers.arxiv_2403_02543.PDQMAFiber
import Papers.arxiv_2403_02543.ReversibleClean

/-!
# Completeness of the `PDQMA` Lower-Bound Verifier

Proves completeness (`≥ 2 / 3`) of `pdqmaLowerVerifier` on any yes-instance admitting a PCP proof
accepted with probability `1`, via the multilinear extension witness state and coupon-collector
sampling over affine fiber blocks.

## Main results

* `Papers.arxiv_2403_02543.pdqmaLower_complete`: completeness (`≥ 2 / 3`) of
  `pdqmaLowerVerifier`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM ComputableInPolyTime
open Finset Real
open scoped BigOperators

/-! ### Part 1: Completeness of `pdqmaLowerVerifier` -/

private theorem branchAcceptWeight_ge_of_coupon_collector {q M c0 m : ℕ}
    (accept : List Bool × List (List Bool) → Bool) (x : List Bool) (ψ : Qubits m)
    (hψ0 : ψ ≠ 0) (hM_pos : 0 < M) (toState : Fin M → (Fin m → Bool))
    (htoState_inj : Function.Injective toState)
    (hprob_at : ∀ i : Fin M, ‖ψ.ofLp (toState i)‖ ^ 2 / ‖ψ‖ ^ 2 = 1 / (M : ℝ))
    (haccept_hit : ∀ tup : Fin q → Fin M,
      (∀ i : Fin M, c0 ≤ (Finset.univ.filter fun j : Fin q => tup j = i).card) →
      accept (x, List.ofFn fun j : Fin q => List.ofFn (toState (tup j))) = true)
    (hmiss_le :
      ((Finset.univ.filter fun tup : Fin q → Fin M =>
        ∃ i : Fin M, (Finset.univ.filter fun j : Fin q => tup j = i).card < c0).card : ℝ) /
      ((M : ℝ) ^ q) ≤ 1 / 1000) :
    (999 / 1000 : ℝ) * ‖ψ‖ ^ 2 ≤ branchAcceptWeight (q := q) accept x ψ := by
  rw [branchAcceptWeight_eq]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (norm_ne_zero_iff.mpr hψ0))]
  let GoodTup := Finset.univ.filter fun tup : Fin q → Fin M =>
    ∀ i : Fin M, c0 ≤ (Finset.univ.filter fun j : Fin q => tup j = i).card
  have hgood_card : (999 / 1000 : ℝ) ≤ (GoodTup.card : ℝ) / (M : ℝ) ^ q := by
    have hsum_c := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin q → Fin M)))
      (p := fun tup => ∃ i : Fin M, (Finset.univ.filter fun j : Fin q => tup j = i).card < c0)
    have hnot_eq : (Finset.univ.filter fun tup : Fin q → Fin M =>
        ¬ ∃ i : Fin M, (Finset.univ.filter fun j : Fin q => tup j = i).card < c0) = GoodTup := by
      ext tup; simp [GoodTup]
    rw [hnot_eq] at hsum_c
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum_c
    have hsum_r : ((Finset.univ.filter fun tup : Fin q → Fin M =>
        ∃ i : Fin M, (Finset.univ.filter fun j : Fin q => tup j = i).card < c0).card : ℝ) +
        (GoodTup.card : ℝ) = (M : ℝ) ^ q := by exact_mod_cast hsum_c
    have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ q := pow_pos (Nat.cast_pos.mpr hM_pos) q
    have hdiv : ((Finset.univ.filter fun tup : Fin q → Fin M =>
        ∃ i : Fin M, (Finset.univ.filter fun j : Fin q => tup j = i).card < c0).card : ℝ) /
        (M : ℝ) ^ q + (GoodTup.card : ℝ) / (M : ℝ) ^ q = 1 := by
      rw [← add_div, hsum_r, div_self hMpow_pos.ne']
    linarith
  let emb : (Fin q → Fin M) → (Fin q → (Fin m → Bool)) := fun tup j => toState (tup j)
  have hemb_inj : Function.Injective emb := fun _ _ h =>
    funext fun j => htoState_inj (congrFun h j)
  have hsum_ge :
      (999 / 1000 : ℝ) ≤
        ∑ s : Fin q → (Fin m → Bool),
          (if accept (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
            ∏ j : Fin q, ‖ψ.ofLp (s j)‖ ^ 2 / ‖ψ‖ ^ 2 := by
    calc (999 / 1000 : ℝ)
        ≤ (GoodTup.card : ℝ) / (M : ℝ) ^ q := hgood_card
      _ = ∑ _tup ∈ GoodTup, (1 / (M : ℝ)) ^ q := by
          rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]
      _ = ∑ tup ∈ GoodTup,
            (if accept (x, List.ofFn fun j => List.ofFn (emb tup j)) then (1 : ℝ) else 0) *
              ∏ j : Fin q, ‖ψ.ofLp (emb tup j)‖ ^ 2 / ‖ψ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun tup htup => ?_
          simp only [emb, haccept_hit tup (Finset.mem_filter.mp htup).2, ↓reduceIte, one_mul]
          simp_rw [hprob_at, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ s ∈ GoodTup.image emb,
            (if accept (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
              ∏ j : Fin q, ‖ψ.ofLp (s j)‖ ^ 2 / ‖ψ‖ ^ 2 :=
          (Finset.sum_image (f := fun s : Fin q → (Fin m → Bool) =>
              (if accept (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
                ∏ j : Fin q, ‖ψ.ofLp (s j)‖ ^ 2 / ‖ψ‖ ^ 2)
            (fun a _ b _ h => hemb_inj h)).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun s =>
          mul_nonneg (by split_ifs <;> norm_num)
            (Finset.prod_nonneg fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  calc (999 / 1000 : ℝ) * ‖ψ‖ ^ 2 = ‖ψ‖ ^ 2 * (999 / 1000 : ℝ) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg _)

private theorem length_filter_finRange {n : ℕ} (P : Fin n → Bool) :
    ((List.finRange n).filter P).length = (Finset.univ.filter fun i : Fin n => P i =
      true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter P)]
  congr 1; ext i; simp

private theorem bool_and8_eq_true {a b c d e f g h : Bool}
    (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true)
    (he : e = true) (hf : f = true) (hg : g = true) (hh : h = true) :
    (a && b && c && d && e && f && g && h) = true := by
  rw [ha, hb, hc, hd, he, hf, hg, hh]; rfl

private theorem pdqma_honest_accept_of_hit {K : ℕ} (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool)
    {p c0 q M : ℕ} (hp_eq : p = fiberPrime K N x.length) (hc0_eq : c0 = pdqmaC0 K N x.length)
    (hq_eq : q = pdqmaSamples K N x.length) (hq_pos : 0 < q)
    (hp_prime : p.Prime) [Fact p.Prime] (hKp : K ≤ p) (hNNp : N x.length + 1 < p)
    (hC_ge : V_pcp.coins x ≤ C x.length)
    (hWR_OS : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ outStart x.length)
    {m : ℕ} (_hW_le : fiberWitLen K N x.length ≤ m)
    (hWR_le : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    (hOS_le : outStart x.length + fiberOutLen K N x.length ≤ m)
    (hb_lt : p < 2 ^ fiberElemBits K N x.length)
    (hqs_len : ∀ ρ, ρ.length = V_pcp.coins x → (V_pcp.queries (x, ρ)).length ≤ 2)
    (hqs_lt : ∀ ρ, ρ.length = V_pcp.coins x → ∀ q' ∈ V_pcp.queries (x, ρ), q' < 2 ^ N x.length)
    (pf : ℕ → Fin K) (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    (hacc_ρ : V_pcp.accepts x pf ((List.ofFn r).take (V_pcp.coins x)) = true)
    (yOut : Fin (fiberOutLen K N x.length) → Bool)
    (hy0 : yOut ⟨0, by rw [fiberOutLen_eq]; omega⟩ = true)
    (e : Fin (N x.length) → ZMod p)
    (hU_wf : ∀ row ∈ buildFiberBasisNat K V_pcp p (fiberRandBits K N x.length) (N x.length) x
        ((List.ofFn r).take (V_pcp.coins x)) ((List.ofFn r).drop (C x.length)),
      row.1 < N x.length ∧ row.2.length = N x.length)
    (hU_eq : basisToZMod (N := N x.length) p
        (buildFiberBasisNat K V_pcp p (fiberRandBits K N x.length) (N x.length) x
          ((List.ofFn r).take (V_pcp.coins x)) ((List.ofFn r).drop (C x.length))) =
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
    (hU_le5 : (buildFiberBasisNat K V_pcp p (fiberRandBits K N x.length) (N x.length) x
      ((List.ofFn r).take (V_pcp.coins x)) ((List.ofFn r).drop (C x.length))).length ≤ 5)
    (hfibZ_eq : (Finset.univ.filter fun z : Fin (N x.length) → ZMod p =>
      pdqmaOutVec K V_pcp C N x
        (encZY hb_lt z (MvPolynomial.eval z
          (multilinearExtension fun u : Fin (N x.length) → Bool =>
            ((pf (natOfBitVec u)).val : ZMod p)))) r = yOut) =
      Finset.univ.filter fun z : Fin (N x.length) → ZMod p =>
        canonRep (rrefBasis [bitPoint (bitVecOfNat (N x.length)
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
          (bitPoint (bitVecOfNat (N x.length)
            ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0))) z = (true, e))
    (eqvM : Fin M ≃ {z : Fin (N x.length) → ZMod p //
      z ∈ Finset.univ.filter fun z : Fin (N x.length) → ZMod p =>
        canonRep (rrefBasis [bitPoint (bitVecOfNat (N x.length)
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
          (bitPoint (bitVecOfNat (N x.length)
            ((V_pcp.queries (x, (List.ofFn r).take (V_pcp.coins x))).getD 0 0))) z = (true, e)})
    (tup : Fin q → Fin M)
    (hhit : ∀ i : Fin M, c0 ≤ (Finset.univ.filter fun j : Fin q => tup j = i).card) :
    let fHonest (z : Fin (N x.length) → ZMod p) : ZMod p :=
      MvPolynomial.eval z (multilinearExtension fun u : Fin (N x.length) → Bool =>
        ((pf (natOfBitVec u)).val : ZMod p))
    let toState (i : Fin M) : Fin m → Bool :=
      pdqmaPostState K V_pcp C N outStart x m (encZY hb_lt (eqvM i).1 (fHonest (eqvM i).1)) r
    pdqmaAcceptFn K hK V_pcp C N outStart
      (x, List.ofFn fun j : Fin q => List.ofFn (toState (tup j))) = true := by
  intro fHonest toState
  let n := x.length
  let b := fiberElemBits K N n
  let B := fiberRandBits K N n
  let NN := N n
  let W := fiberWitLen K N n
  let R := fiberCoinsLen K C N n
  let OS := outStart n
  let outL := fiberOutLen K N n
  let idx0 : Fin outL := ⟨0, by dsimp only [outL]; rw [fiberOutLen_eq]; omega⟩
  have hp_pos : 0 < p := hp_prime.pos
  let encHonest (z : Fin NN → ZMod p) : Fin W → Bool := encZY hb_lt z (fHonest z)
  have htake_z (z : Fin NN → ZMod p) :
      unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b)) =
        List.ofFn fun i => (z i).val := by
    have hdec := decodeSampleZY_encZY_append hb_lt z (fHonest z) []
    rw [List.append_nil] at hdec; exact congrArg Prod.fst hdec
  have hvec_z (z : Fin NN → ZMod p) :
      listToVec (N := NN) p (unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b))) =
        z := by
    rw [htake_z z]; funext i; rw [listToVec_apply]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, ZMod.natCast_zmod_val]
  let ρ := (List.ofFn r).take (V_pcp.coins x)
  let dirs := extractDirsNat p B NN ((List.ofFn r).drop (C n))
  let v0 := listToVec (N := NN) p dirs.1
  let v1 := listToVec (N := NN) p dirs.2.1
  let v2 := listToVec (N := NN) p dirs.2.2.1
  let v3 := listToVec (N := NN) p dirs.2.2.2
  let qs := V_pcp.queries (x, ρ)
  let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
  let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
  let U_nat := buildFiberBasisNat K V_pcp p B NN x ρ ((List.ofFn r).drop (C n))
  let U := rrefBasis [w' - w, v0, v1, v2, v3]
  have hρ_len : ρ.length = V_pcp.coins x := by
    simp only [ρ, List.length_take, List.length_ofFn]
    exact Nat.min_eq_left (hC_ge.trans (by rw [fiberCoinsLen_eq]; omega))
  have hU_rref : IsRREF U := isRREF_rrefBasis _
  have hU_eq' : basisToZMod (N := NN) p U_nat = U := hU_eq
  let S := List.ofFn fun j : Fin q => List.ofFn (toState (tup j))
  have hS_len : S.length = pdqmaSamples K N x.length := by
    simp only [S, List.length_ofFn, hq_eq]
  have hq_ne : pdqmaSamples K N x.length ≠ 0 := by rw [← hq_eq]; exact hq_pos.ne'
  change pdqmaAcceptFn K hK V_pcp C N outStart (x, S) = true
  rw [pdqmaAcceptFn_eq]; dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hS_len, hq_ne]))]
  rw [← hp_eq, ← hc0_eq]
  set s0 := S.getD 0 []
  have hs0_eq : s0 = List.ofFn (toState (tup ⟨0, hq_pos⟩)) := by
    dsimp only [s0, S]; rw [List.getD_eq_getElem _ _ (by simp [hq_pos]), List.getElem_ofFn]
  set zFirst := (eqvM (tup ⟨0, hq_pos⟩)).1
  have hzFirst_out : pdqmaOutVec K V_pcp C N x (encHonest zFirst) r = yOut :=
    (Finset.mem_filter.mp (Eq.mp (congrArg (fun s => zFirst ∈ s) hfibZ_eq.symm)
      (eqvM (tup ⟨0, hq_pos⟩)).2)).2
  have ⟨hρ0, hv0, _⟩ := pdqmaPost_drop_eq K V_pcp C N outStart x hC_ge hWR_le (encHonest zFirst) r
  have hok0 : s0.getD OS false = true := by
    have hOS_lt_m : OS < m := by
      change outStart x.length < m
      have h1 : 1 ≤ fiberOutLen K N x.length := by rw [fiberOutLen_eq]; omega
      omega
    rw [hs0_eq, List.getD_eq_getElem _ _ (by simp [hOS_lt_m]), List.getElem_ofFn]
    have h0 := pdqmaPostState_out_eq K V_pcp C N outStart x hWR_OS hOS_le
      (encHonest zFirst) r 0 (by rw [fiberOutLen_eq]; omega)
    simpa only [toState, Nat.add_zero] using h0.trans ((congrFun hzFirst_out idx0).trans hy0)
  have he_drop : ((s0.drop (OS + 1)).take (NN * b)) =
      ((pdqmaOutBits K V_pcp C N x (encHonest zFirst) r).drop 1).take (NN * b) := by
    have hlen_o : (pdqmaOutBits K V_pcp C N x (encHonest zFirst) r).length = outL :=
      (pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge (encHonest zFirst) r).2.2.2.2.2
    have houtL_eq : 1 + NN * b = outL := rfl
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hs0_eq, List.length_ofFn, hlen_o]
      change min (N x.length * fiberElemBits K N x.length) (m - (outStart x.length + 1)) =
        min (N x.length * fiberElemBits K N x.length) (fiberOutLen K N x.length - 1)
      have h1 : fiberOutLen K N x.length = 1 + N x.length * fiberElemBits K N x.length := rfl
      omega
    · intro i hi _
      simp only [List.length_take, List.length_drop, hs0_eq, List.length_ofFn] at hi
      have hilt : i < NN * b := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have h1i : 1 + i < fiberOutLen K N x.length := by change 1 + i < outL; omega
      have hi_m : OS + 1 + i < m := by
        change outStart x.length + 1 + i < m
        have h1 : fiberOutLen K N x.length = 1 + N x.length * fiberElemBits K N x.length := rfl
        have hilt' : i < N x.length * fiberElemBits K N x.length := hilt
        omega
      have hi_m' : OS + (1 + i) < m := by omega
      simp only [List.getElem_take, List.getElem_drop, hs0_eq, List.getElem_ofFn]
      have hk := pdqmaPostState_out_eq K V_pcp C N outStart x hWR_OS hOS_le
        (encHonest zFirst) r (1 + i) h1i
      have hidx : (⟨OS + 1 + i, hi_m⟩ : Fin m) = ⟨OS + (1 + i), hi_m'⟩ :=
        Fin.ext (Nat.add_assoc OS 1 i)
      dsimp only [toState]; rw [hidx, hk, List.getD_eq_getElem _ _ (by rw [hlen_o]; omega)]
  have he_eq_nat : unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b)) =
      (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
        (unpackRawUnaryList p b NN ((List.ofFn (encHonest zFirst)).take (NN * b)))).2 := by
    rw [he_drop]
    exact (pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge (encHonest zFirst) r).2.2.2.2.1
  have he_ok : (unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b))).all
      (fun a => decide (a < p)) = true := by
    rw [he_eq_nat, List.all_eq_true]; intro a ha; simp [canonRepNat_mem_lt hp_pos _ _ _ a ha]
  have he_vec : listToVec (N := NN) p
      (unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b))) = e := by
    rw [he_eq_nat]
    have hcr := canonRepNat_eq_canonRep (N := NN) (p := p) U_nat hU_wf
      (w := queryToFieldVec NN (qs.getD 0 0))
      (z := unpackRawUnaryList p b NN ((List.ofFn (encHonest zFirst)).take (NN * b)))
      (length_queryToFieldVec NN (qs.getD 0 0))
      (length_unpackRawUnaryList p b NN ((List.ofFn (encHonest zFirst)).take (NN * b)))
    rw [hU_eq, listToVec_queryToFieldVec, hvec_z zFirst] at hcr
    rw [hcr.2]
    exact congrArg Prod.snd (Finset.mem_filter.mp (eqvM (tup ⟨0, hq_pos⟩)).2).2
  set zyList := S.map (decodeSampleZY p b NN)
  have hzy_eq : zyList = List.ofFn fun j : Fin q =>
      (List.ofFn fun i => ((eqvM (tup j)).1 i).val, (fHonest (eqvM (tup j)).1).val) := by
    dsimp only [zyList, S]; rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    have hsplit : List.ofFn (toState (tup j)) =
        List.ofFn (encHonest (eqvM (tup j)).1) ++ (List.ofFn (toState (tup j))).drop W := by
      have htk := (pdqmaPost_drop_eq K V_pcp C N outStart x hC_ge hWR_le
        (encHonest (eqvM (tup j)).1) r).2.2
      rw [← htk]; exact (List.take_append_drop W _).symm
    dsimp only [Function.comp_apply]
    rw [hsplit]
    exact decodeSampleZY_encZY_append hb_lt (eqvM (tup j)).1 (fHonest (eqvM (tup j)).1) _
  have hzy_ok : ∀ zy ∈ zyList, zy.1.length = NN ∧ (∀ a ∈ zy.1, a < p) ∧ zy.2 < p := by
    intro zy hzy
    rw [hzy_eq, List.mem_ofFn] at hzy
    obtain ⟨j, rfl⟩ := hzy
    refine ⟨by simp; rfl, fun a ha => ?_, ZMod.val_lt _⟩
    rw [List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; exact ZMod.val_lt _
  have hsamples_ok : allSamplesInRange p zyList = true := by
    rw [allSamplesInRange_eq, List.all_eq_true]
    intro zy hzy
    have ⟨_, hza, hzy2⟩ := hzy_ok zy hzy
    rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun a ha => decide_eq_true (hza a ha), hzy2⟩
  have ⟨hbuilt_iff, hbuilt_val⟩ := pdqmaBuildTable_spec (c0 := c0) U_nat hU_le5 hU_wf
    (queryToFieldVec NN (qs.getD 0 0))
    (unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b)))
    (length_queryToFieldVec _ _) (length_unpackRawUnaryList _ _ _ _) zyList hzy_ok
  rw [listToVec_queryToFieldVec, he_vec] at hbuilt_iff hbuilt_val
  have hzFirst_rep : canonRep U w zFirst = (true, e) :=
    (Finset.mem_filter.mp (eqvM (tup ⟨0, hq_pos⟩)).2).2
  have hfilt_info (t : Fin (U_nat.length + 1) → ZMod p) (htne : t (Fin.last U_nat.length) ≠ 0) :
      let zPt := pointOfCoords (basisToZMod (N := NN) p U_nat) w e
        (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
          (congrArg (· + 1) (basisToZMod_length U_nat hU_wf))⟩)
      let hits := zyList.filter fun zy => decide (listToVec (N := NN) p zy.1 = zPt)
      c0 ≤ hits.length ∧ ∀ zy ∈ hits, zy.2 = (fHonest zPt).val := by
    intro zPt hits
    have hzPt_mem : zPt ∈ Finset.univ.filter (fun z : Fin NN → ZMod p =>
        canonRep U w z = (true, e)) := by
      have hlenU' : U.length = U_nat.length := by
        rw [← hU_eq', basisToZMod_length U_nat hU_wf]
      have hgen : ∀ (U₁ U₂ : List (Fin NN × (Fin NN → ZMod p))) (h : U₁ = U₂)
          (g : Fin (U₁.length + 1) → ZMod p),
          pointOfCoords U₁ w e g =
            pointOfCoords U₂ w e (fun i =>
              g ⟨i.val, lt_of_lt_of_eq i.isLt
                (congrArg (· + 1) (congrArg List.length h.symm))⟩) := by
        rintro U₁ _ rfl g; rfl
      have hpt : zPt = pointOfCoords U w e
          (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) hlenU')⟩) :=
        hgen _ _ hU_eq' _
      rw [hpt]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        canonRep_pointOfCoords hU_rref w zFirst hzFirst_rep _ ?_⟩
      simpa [Fin.last, hlenU'] using htne
    let iPt : Fin M := eqvM.symm ⟨zPt, hzPt_mem⟩
    have hiPt_val : (eqvM iPt).1 = zPt := congrArg Subtype.val (Equiv.apply_symm_apply eqvM _)
    have hvec_elem (j : Fin q) :
        listToVec (N := NN) p (List.ofFn fun i : Fin NN => ((eqvM (tup j)).1 i).val) =
          (eqvM (tup j)).1 := by
      funext i; rw [listToVec_apply]
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, ZMod.natCast_zmod_val]
    constructor
    · have hlen_hits : hits.length = (Finset.univ.filter fun j : Fin q => tup j = iPt).card := by
        dsimp only [hits]; rw [hzy_eq]
        have hfn : (List.ofFn fun j : Fin q =>
              (List.ofFn fun i => ((eqvM (tup j)).1 i).val, (fHonest (eqvM (tup j)).1).val)) =
            (List.finRange q).map fun j =>
              (List.ofFn fun i => ((eqvM (tup j)).1 i).val, (fHonest (eqvM (tup j)).1).val) :=
          List.ofFn_eq_map
        rw [hfn, List.filter_map, List.length_map]
        have hpred : (fun j : Fin q =>
            decide (listToVec (N := NN) p
              (List.ofFn fun i => ((eqvM (tup j)).1 i).val) = zPt)) =
            fun j : Fin q => decide (tup j = iPt) := by
          funext j; rw [hvec_elem j, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          constructor
          · intro h; apply eqvM.injective; apply Subtype.ext; rw [h, hiPt_val]
          · intro h; rw [h, hiPt_val]
        rw [show (fun x => decide (listToVec (N := NN) p x.1 = zPt)) ∘
            (fun j : Fin q => (List.ofFn fun i => ((eqvM (tup j)).1 i).val,
              (fHonest (eqvM (tup j)).1).val)) =
            fun j : Fin q => decide (tup j = iPt) from hpred, length_filter_finRange]
        simp only [decide_eq_true_eq]
      rw [hlen_hits]; exact hhit iPt
    · intro zy hzy
      obtain ⟨hmem, hdec⟩ := List.mem_filter.mp hzy
      rw [decide_eq_true_eq] at hdec
      rw [hzy_eq, List.mem_ofFn] at hmem
      obtain ⟨j, rfl⟩ := hmem
      rw [hvec_elem j] at hdec
      dsimp only; rw [hdec]
  have hbuilt1 : (pdqmaBuildTable p c0 U_nat (queryToFieldVec NN (qs.getD 0 0))
      (unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b))) zyList).1 = true := by
    rw [hbuilt_iff]
    intro t htne
    have ⟨hc, hsame⟩ := hfilt_info t htne
    exact ⟨hc, fun zy₁ h1 zy₂ h2 => (hsame zy₁ h1).trans (hsame zy₂ h2).symm⟩
  have htab_eq : ∀ (t : Fin (U_nat.length + 1) → ZMod p), t (Fin.last U_nat.length) ≠ 0 →
      (((pdqmaBuildTable p c0 U_nat (queryToFieldVec NN (qs.getD 0 0))
          (unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b))) zyList).2.getD
        (gridIdx p fun i => ⟨(t i).val, ZMod.val_lt _⟩) 0 : ℕ) : ZMod p) =
      fHonest (pointOfCoords (basisToZMod (N := NN) p U_nat) w e
        (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
          (congrArg (· + 1) (basisToZMod_length U_nat hU_wf))⟩)) := by
    intro t htne
    have ⟨hc, hsame⟩ := hfilt_info t htne
    have hpos : 0 < (zyList.filter fun zy => decide (listToVec (N := NN) p zy.1 =
        pointOfCoords (basisToZMod (N := NN) p U_nat) w e
          (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
            (congrArg (· + 1) (basisToZMod_length U_nat hU_wf))⟩))).length := by
      have hc0_pos : 1 ≤ c0 := by rw [hc0_eq, pdqmaC0_eq]; omega
      omega
    rw [hbuilt_val t htne, List.getD_eq_getElem _ _ hpos,
      hsame _ (List.getElem_mem hpos), ZMod.natCast_zmod_val]
  have hcons := fiber_honest_completeness hK hKp hNNp V_pcp x ρ
    (hqs_len ρ hρ_len) (hqs_lt ρ hρ_len) pf hacc_ρ v0 v1 v2 v3 e
  have hiff := (table_agree_fiberConsGood_iff hK V_pcp x ρ v0 v1 v2 v3 e fHonest
    U_nat hU_le5 hU_wf hU_eq _ htab_eq).mpr hcons
  have hρ0' : (s0.drop W).take (min (C x.length) (V_pcp.coins x)) = ρ := by
    rw [hs0_eq]; exact hρ0
  have hU_simp : buildFiberBasisNat K V_pcp p B NN x ρ (s0.drop (W + C n)) = U_nat := by
    rw [hs0_eq]
    have hgen : ∀ q', q' = fiberPrime K N x.length →
        extractDirsNat q' B NN
          ((List.ofFn (pdqmaPostState K V_pcp C N outStart x m (encHonest zFirst) r)).drop
            (W + C x.length)) =
        extractDirsNat q' B NN ((List.ofFn r).drop (C x.length)) := by
      rintro _ rfl; exact hv0
    have hv0' := hgen p hp_eq
    dsimp only [U_nat, toState]; rw [buildFiberBasisNat_eq, buildFiberBasisNat_eq, hv0']
  have hrew : ∀ (ρ' : List Bool), ρ' = ρ → ∀ (U' : List (ℕ × List ℕ)), U' = U_nat →
      let eRaw := unpackRawUnaryList p b NN ((s0.drop (OS + 1)).take (NN * b))
      let qs' := V_pcp.queries (x, ρ')
      let w' := queryToFieldVec NN (qs'.getD 0 0)
      let w2' := queryToFieldVec NN (qs'.getD 1 0)
      let tab := pdqmaBuildTable p c0 U' w' eRaw (S.map (decodeSampleZY p b NN))
      let extTab := extFromUnitsNat p U'.length tab.2
      let valW := extTab.getD 0 0
      let idxW' := idxOfWPrimeNat p U' w' w2'
      let valW' := extTab.getD idxW' 0
      let ans := evalTwoFin K hK qs' valW valW'
      (s0.getD OS false && eRaw.all (fun a => decide (a < p)) &&
        allSamplesInRange p (S.map (decodeSampleZY p b NN)) && tab.1 &&
        checkLowDegOnPuncturedNat p U'.length NN tab.2 &&
        decide (valW < K) && decide (valW' < K) &&
        V_pcp.verdict ((x, ρ'), ans)) = true := by
    intro ρ' hρ' U' hU'
    dsimp only
    rw [hρ', hU', show S.map (decodeSampleZY p b NN) = zyList from rfl,
      show V_pcp.queries (x, ρ) = qs from rfl]
    exact bool_and8_eq_true hok0 he_ok hsamples_ok hbuilt1 hiff.1
      (decide_eq_true hiff.2.1) (decide_eq_true hiff.2.2.1) hiff.2.2.2
  exact hrew ((s0.drop W).take (min (C x.length) (V_pcp.coins x))) hρ0'
    (buildFiberBasisNat K V_pcp p B NN x
      ((s0.drop W).take (min (C x.length) (V_pcp.coins x))) (s0.drop (W + C n)))
    (by rw [hρ0', hU_simp])

theorem pdqmaLower_complete {K : ℕ} (hK : 0 < K)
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
    (hqs_lt : ∀ ρ, ρ.length = V_pcp.coins x → ∀ q ∈ V_pcp.queries (x, ρ), q < 2 ^ N x.length)
    (pf : ℕ → Fin K) (hpf : 1 ≤ V_pcp.acceptProb x pf) :
    let V := pdqmaLowerVerifier K hK V_pcp hV_pt C N outStart gen hC_pt hN_pt hOS_pt hgen_pt
      hOS_ge hgen_cls
    ∃ φ : Qubits (V.witnessLength x.length), ‖φ‖ = 1 ∧ (2 / 3 : ℝ) ≤ V.acceptProb x φ := by
  intro V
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
  have hq_pos : 0 < q := by
    rw [hq_eq, pdqmaSamples_eq, pdqmaC0_eq, pdqmaBlockLen_eq]
    exact Nat.mul_pos (by omega) (Nat.mul_pos
      (by
        rw [powCap6_eq_pow (by norm_num)]
        exact Nat.pow_pos (hp_eq ▸ (fiberPrime_spec K N n).1.pos))
      (by omega))
  have hc0_pos : 1 ≤ c0 := by rw [hc0_eq, pdqmaC0_eq]; omega
  have ⟨hp_prime, hKp, hp_large, hp_deg_ge⟩ := hp_eq ▸ fiberPrime_spec K N n
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hfp_pos : 0 < fiberPrime K N n := hp_eq ▸ hp_pos
  have hb_lt : p < 2 ^ b := hp_eq ▸ fiberPrime_lt_two_pow_elemBits K N n
  have hb_ge24 : 24 ≤ b := fiberElemBits_ge_24 K N n
  have hNNp : NN + 1 < p := by omega
  have hOS_in : W + R + n + 1 ≤ OS := hOS_ge n
  have hm_eq : m = OS + outL + 2 := by
    change W + (pdqmaTotalWidth K N outStart n - W) = OS + outL + 2
    exact Nat.add_sub_of_le (by rw [pdqmaTotalWidth_eq]; omega)
  have hW_le : W ≤ m := by omega
  have hWR_le : W + R ≤ m := by omega
  have hOS_le : OS + outL ≤ m := by omega
  have hC_ge' : V_pcp.coins x ≤ C n := hC_ge
  have hacc_all : ∀ ρ : List Bool, ρ.length = V_pcp.coins x → V_pcp.accepts x pf ρ = true :=
    (V_pcp.one_le_acceptProb_iff x pf).mp hpf
  let P_mle : MvPolynomial (Fin NN) (ZMod p) :=
    multilinearExtension fun u : Fin NN → Bool => ((pf (natOfBitVec u)).val : ZMod p)
  let fHonest (z : Fin NN → ZMod p) : ZMod p := MvPolynomial.eval z P_mle
  let encHonest (z : Fin NN → ZMod p) : Fin W → Bool := encZY hb_lt z (fHonest z)
  have hencH_inj : Function.Injective encHonest := fun z₁ z₂ h =>
    (Prod.mk.inj (encZY_injective hb_lt h)).1
  let invNorm : ℂ := ((Real.sqrt ((p : ℝ) ^ NN))⁻¹ : ℝ)
  let φ : Qubits W := invNorm • ∑ z : Fin NN → ZMod p, ket (encHonest z)
  have hφ_on_enc (z : Fin NN → ZMod p) : ‖φ.ofLp (encHonest z)‖ ^ 2 = 1 / (p : ℝ) ^ NN := by
    dsimp only [φ]
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by positivity), one_div]
    have h1 : (∑ z' : Fin NN → ZMod p, ket (encHonest z')).ofLp (encHonest z) = 1 := by
      rw [WithLp.ofLp_sum]; simp only [Finset.sum_apply, ket_apply]
      rw [Finset.sum_eq_single z]
      · simp
      · intro z₁ _ hne
        exact ite_eq_right_of_eq_false _ _
          (eq_false (fun (h : encHonest z = encHonest z₁) => hne (hencH_inj h.symm)))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, norm_one, one_pow, mul_one]
  have hφ_off_enc (wBits : Fin W → Bool) (hnot : ¬ ∃ z, encHonest z = wBits) :
      φ.ofLp wBits = 0 := by
    dsimp only [φ]
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, ket_apply]
    rw [Finset.sum_eq_zero fun z _ => ite_eq_right_of_eq_false _ _
      (eq_false (fun (h : wBits = encHonest z) => hnot ⟨z, h.symm⟩)), mul_zero]
  have hφ_unit : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsub : (∑ wBits : Fin W → Bool, ‖φ.ofLp wBits‖ ^ 2) =
          ∑ wBits ∈ Finset.univ.image encHonest, ‖φ.ofLp wBits‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun wBits _ hnot => ?_
        have hnex : ¬ ∃ z, encHonest z = wBits := fun ⟨z, hz⟩ =>
          hnot (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩)
        rw [hφ_off_enc wBits hnex, norm_zero, zero_pow two_ne_zero]
      rw [hsub, Finset.sum_image (fun a _ b _ h => hencH_inj h)]
      simp_rw [hφ_on_enc, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, nsmul_eq_mul, Nat.cast_pow, mul_one_div]
      exact div_self (pow_ne_zero NN (Nat.cast_ne_zero.mpr hp_pos.ne'))
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg φ])
  refine ⟨φ, hφ_unit, ?_⟩
  rw [pdqmaLower_acceptProb_eq K hK V_pcp hV_pt C N outStart gen hC_pt hN_pt hOS_pt hgen_pt
    hOS_ge hgen_cls hgen_sem x φ]
  change (2 / 3 : ℝ) ≤ (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
    branchAcceptWeight (q := pdqmaSamples K N x.length) V.accept x
      (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut)
  rw [show pdqmaSamples K N x.length = q from hq_eq.symm]
  have htake_z (z : Fin NN → ZMod p) :
      unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b)) =
        List.ofFn fun i => (z i).val := by
    have hdec := decodeSampleZY_encZY_append hb_lt z (fHonest z) []
    rw [List.append_nil] at hdec
    exact congrArg Prod.fst hdec
  have hvec_z (z : Fin NN → ZMod p) :
      listToVec (N := NN) p (unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b))) =
        z := by
    rw [htake_z z]; funext i; rw [listToVec_apply]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, ZMod.natCast_zmod_val]
  have hzOk_z (z : Fin NN → ZMod p) :
      (unpackRawUnaryList p b NN ((List.ofFn (encHonest z)).take (NN * b))).all
        (fun a => decide (a < p)) = true := by
    rw [htake_z z, List.all_eq_true]
    intro a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; simp [(z i).val_lt]
  have hper_r (r : Fin R → Bool) :
      (9 / 10 : ℝ) ≤ ∑ yOut : Fin outL → Bool,
        branchAcceptWeight (q := q) V.accept x
          (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) := by
    set ρ := (List.ofFn r).take (V_pcp.coins x)
    set dirs := extractDirsNat p B NN ((List.ofFn r).drop (C n))
    set v0 := listToVec (N := NN) p dirs.1
    set v1 := listToVec (N := NN) p dirs.2.1
    set v2 := listToVec (N := NN) p dirs.2.2.1
    set v3 := listToVec (N := NN) p dirs.2.2.2
    set qs := V_pcp.queries (x, ρ)
    set w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
    set w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
    set U_nat := buildFiberBasisNat K V_pcp p B NN x ρ ((List.ofFn r).drop (C n))
    set U := rrefBasis [w' - w, v0, v1, v2, v3]
    have hρ_len : ρ.length = V_pcp.coins x := by
      rw [List.length_take, List.length_ofFn, Nat.min_eq_left]
      dsimp only [R]; rw [fiberCoinsLen_eq]; omega
    have hacc_ρ : V_pcp.accepts x pf ρ = true := hacc_all ρ hρ_len
    have hU_rref : IsRREF U := isRREF_rrefBasis _
    have hgood_branch (yOut : Fin outL → Bool) (hy0 : yOut idx0 = true) :
        (999 / 1000 : ℝ) * ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 ≤
          branchAcceptWeight (q := q) V.accept x
            (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) := by
      by_cases hψ0 : pdqmaBranchVec K V_pcp C N outStart x m φ r yOut = 0
      · rw [hψ0, norm_zero, zero_pow two_ne_zero, mul_zero]; exact branchAcceptWeight_nonneg _ _ _
      · have hne_supp : (Finset.univ.filter fun z : Fin NN → ZMod p =>
            pdqmaOutVec K V_pcp C N x (encHonest z) r = yOut).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hψ0
          have hnsq : ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 = 0 := by
            rw [pdqmaBranchVec_norm_sq K V_pcp C N outStart x hW_le]
            refine Finset.sum_eq_zero fun wBits hw => ?_
            have hnex : ¬ ∃ z, encHonest z = wBits := by
              rintro ⟨z, rfl⟩
              have : z ∈ (Finset.univ.filter fun z : Fin NN → ZMod p =>
                  pdqmaOutVec K V_pcp C N x (encHonest z) r = yOut) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
              rw [hempty] at this; exact Finset.notMem_empty _ this
            rw [hφ_off_enc wBits hnex, norm_zero, zero_pow two_ne_zero]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
        obtain ⟨z₀, hz₀_mem⟩ := hne_supp
        have hz₀_out : pdqmaOutVec K V_pcp C N x (encHonest z₀) r = yOut :=
          (Finset.mem_filter.mp hz₀_mem).2
        have ⟨hU_wf, hU_eq, hU_le5, hbit0, hpack₀, hlen₀⟩ :=
          pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge (encHonest z₀) r
        have hU_eq' : basisToZMod (N := NN) p U_nat = U := hU_eq
        have hok₀ : (canonRep U w z₀).1 = true := by
          have h0 : (pdqmaOutBits K V_pcp C N x (encHonest z₀) r).getD 0 false = true :=
            (congrFun hz₀_out idx0).trans hy0
          rw [hbit0, hvec_z z₀, Bool.and_eq_true] at h0; exact h0.1
        set e := (canonRep U w z₀).2
        have hz₀_rep : canonRep U w z₀ = (true, e) := Prod.ext hok₀ rfl
        let fibZ := Finset.univ.filter fun z : Fin NN → ZMod p => canonRep U w z = (true, e)
        have hfibZ_eq : (Finset.univ.filter fun z : Fin NN → ZMod p =>
            pdqmaOutVec K V_pcp C N x (encHonest z) r = yOut) = fibZ := by
          ext z
          simp only [fibZ, Finset.mem_filter, Finset.mem_univ, true_and]
          have ⟨_, _, _, hbz, hpackz, hlenz⟩ :=
            pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge (encHonest z) r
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
            have hb0 : (pdqmaOutBits K V_pcp C N x (encHonest z) r).getD 0 false = true :=
              (congrFun hout_eq ⟨0, by rw [fiberOutLen_eq]; omega⟩).trans hy0
            rw [hbz, hvec_z z, hzOk_z z, Bool.and_true] at hb0
            have hout_bits_eq := pdqmaOutBits_eq_of_outVec_eq K V_pcp C N x r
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
                pdqmaOutBits K V_pcp C N x (encHonest z) r =
                  pdqmaOutBits K V_pcp C N x (encHonest z₀) r := by
              rw [pdqmaOutBits_eq_cons K V_pcp C N x hC_ge,
                pdqmaOutBits_eq_cons K V_pcp C N x hC_ge]
              rw [← hp_eq]
              rw [hcrz.1, hcr0.1, hrep, hz₀_rep, hzOk_z z, hzOk_z z₀, he_nat_eq]
            rw [← hz₀_out]; funext i; rw [pdqmaOutVec_apply, pdqmaOutVec_apply, hout_bits_eq]
        set M := fibZ.card
        have hM_eq : M = (p - 1) * p ^ U.length := card_fiber_eq hU_rref w z₀ hz₀_rep
        have hU_len_le5 : U.length ≤ 5 := by
          rw [← hU_eq', basisToZMod_length U_nat hU_wf]; exact hU_le5
        have hM_ge1 : 1 ≤ M := by
          rw [hM_eq]; exact Nat.mul_pos (by omega) (Nat.pow_pos hp_pos)
        have hM_le_p6 : M ≤ p ^ 6 := by
          rw [hM_eq]
          calc (p - 1) * p ^ U.length ≤ p * p ^ 5 :=
                Nat.mul_le_mul (Nat.sub_le p 1) (Nat.pow_le_pow_right hp_pos hU_len_le5)
            _ = p ^ 6 := by ring
        let eqvM : Fin M ≃ fibZ := (Fintype.equivFinOfCardEq (by simp [M])).symm
        let toState (i : Fin M) : Fin m → Bool :=
          pdqmaPostState K V_pcp C N outStart x m (encHonest (eqvM i).1) r
        have htoState_inj : Function.Injective toState := fun i₁ i₂ h =>
          eqvM.injective (Subtype.ext (hencH_inj
            (pdqmaPostState_injective K V_pcp C N outStart x hW_le r h)))
        have hnorm_bv :
            ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 = (M : ℝ) / (p : ℝ) ^ NN := by
          rw [pdqmaBranchVec_norm_sq K V_pcp C N outStart x hW_le]
          have hsub :
              (∑ wBits ∈ Finset.univ.filter (fun wBits => pdqmaOutVec K V_pcp C N x wBits r = yOut),
                ‖φ.ofLp wBits‖ ^ 2) = ∑ wBits ∈ fibZ.image encHonest, ‖φ.ofLp wBits‖ ^ 2 := by
            rw [← hfibZ_eq]; refine (Finset.sum_subset ?_ ?_).symm
            · intro wBits hw
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
            · intro wBits hw hnot
              have hnex : ¬ ∃ z, encHonest z = wBits := by
                rintro ⟨z, rfl⟩
                exact hnot (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
              rw [hφ_off_enc wBits hnex, norm_zero, zero_pow two_ne_zero]
          rw [hsub, Finset.sum_image (fun a _ b _ h => hencH_inj h)]
          simp_rw [hφ_on_enc, Finset.sum_const, nsmul_eq_mul, mul_one_div]
          rfl
        have hprob_at (i : Fin M) :
            ‖(pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp (toState i)‖ ^ 2 /
              ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 = 1 / (M : ℝ) := by
          have hz_out : pdqmaOutVec K V_pcp C N x (encHonest (eqvM i).1) r = yOut :=
            (Finset.mem_filter.mp (Eq.mp (congrArg (fun s => (eqvM i).1 ∈ s) hfibZ_eq.symm)
              (eqvM i).2)).2
          rw [pdqmaBranchVec_apply K V_pcp C N outStart x hW_le,
            ite_eq_left_of_eq_true _ _ (eq_true ⟨encHonest (eqvM i).1, hz_out, rfl⟩),
            pdqmaPostState_wit_eq K V_pcp C N outStart x hW_le, hφ_on_enc, hnorm_bv]
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
          have hppos : (0 : ℝ) < (p : ℝ) ^ NN := by positivity
          field_simp
        have haccept_hit (tup : Fin q → Fin M)
            (hhit : ∀ i : Fin M, c0 ≤ (Finset.univ.filter fun j : Fin q => tup j = i).card) :
            V.accept (x, List.ofFn fun j : Fin q => List.ofFn (toState (tup j))) = true :=
          pdqma_honest_accept_of_hit hK V_pcp C N outStart x hp_eq hc0_eq hq_eq hq_pos hp_prime
            hKp hNNp hC_ge (by dsimp only [W, R, OS, n] at hOS_in; omega) hW_le hWR_le hOS_le hb_lt
            hqs_len hqs_lt pf r hacc_ρ yOut hy0 e hU_wf hU_eq hU_le5 hfibZ_eq eqvM tup hhit
        have hmiss_le :
            ((Finset.univ.filter fun tup : Fin q → Fin M =>
              ∃ i : Fin M, (Finset.univ.filter fun j : Fin q => tup j = i).card < c0).card : ℝ) /
            ((M : ℝ) ^ q) ≤ 1 / 1000 := by
          have hq_mul : q = c0 * pdqmaBlockLen K N n := by
            rw [hq_eq, hc0_eq]; rfl
          have hcc_raw := coupon_collector_blocks_le (c₀ := c0) (B := pdqmaBlockLen K N n) hM_ge1
          have hcc_eq : ∀ q' (hq' : q' = c0 * pdqmaBlockLen K N n),
              ((Finset.univ.filter fun tup : Fin q' → Fin M =>
                ∃ i : Fin M, (Finset.univ.filter fun j : Fin q' => tup j = i).card < c0).card : ℝ) /
              ((M : ℝ) ^ q') ≤ (c0 : ℝ) * (M : ℝ) * (1 - 1 / (M : ℝ)) ^ pdqmaBlockLen K N n := by
            rintro _ rfl; exact hcc_raw
          have hcc := hcc_eq q hq_mul
          have hB_ge : M * (7 * b + 30) ≤ pdqmaBlockLen K N n := by
            rw [pdqmaBlockLen_eq, powCap6_eq_pow (by norm_num), ← hp_eq]
            exact Nat.mul_le_mul_right _ hM_le_p6
          have h1sub_nn : 0 ≤ 1 - 1 / (M : ℝ) := by
            have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
            rw [sub_nonneg, div_le_one (by linarith)]; exact hMr
          have h1sub_le1 : 1 - 1 / (M : ℝ) ≤ 1 := by
            have : (0 : ℝ) ≤ 1 / (M : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg M)
            linarith
          have hpow_le : (1 - 1 / (M : ℝ)) ^ pdqmaBlockLen K N n ≤
              (1 / 2 : ℝ) ^ (7 * b + 30) :=
            (pow_le_pow_of_le_one h1sub_nn h1sub_le1 hB_ge).trans
              (one_sub_inv_pow_mul_le hM_ge1)
          have hM_real : (M : ℝ) ≤ (2 : ℝ) ^ (6 * b) := by
            have h1 : M ≤ (2 ^ b) ^ 6 := hM_le_p6.trans (Nat.pow_le_pow_left hb_lt.le 6)
            rw [← pow_mul, mul_comm] at h1; exact_mod_cast h1
          have hc0_real : (c0 : ℝ) ≤ (2 : ℝ) ^ b := by
            have h2b : ∀ k, 24 ≤ k → 7 * k + 20 ≤ 2 ^ k := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => norm_num
              | succ k hk ih => rw [pow_succ']; omega
            rw [hc0_eq, pdqmaC0_eq]
            exact_mod_cast h2b b hb_ge24
          calc _ ≤ (c0 : ℝ) * (M : ℝ) * (1 - 1 / (M : ℝ)) ^ pdqmaBlockLen K N n := hcc
            _ ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ (6 * b) * (1 / 2 : ℝ) ^ (7 * b + 30) :=
                mul_le_mul (mul_le_mul hc0_real hM_real (Nat.cast_nonneg M) (by positivity))
                  hpow_le (pow_nonneg h1sub_nn _) (by positivity)
            _ = 1 / (2 : ℝ) ^ 30 := by
                rw [← pow_add, show b + 6 * b = 7 * b by ring, one_div, inv_pow, pow_add,
                  mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, one_div]
            _ ≤ 1 / 1000 := by norm_num
        exact branchAcceptWeight_ge_of_coupon_collector V.accept x
          (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) hψ0 (by omega) toState
          htoState_inj hprob_at haccept_hit hmiss_le
    have hgood_mass :
        (999 / 1000 : ℝ) ≤
          ∑ yOut ∈ Finset.univ.filter (fun yOut : Fin outL → Bool => yOut idx0 = true),
            ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 := by
      simp_rw [pdqmaBranchVec_norm_sq K V_pcp C N outStart x hW_le]
      have hfib_sum :
          (∑ yOut ∈ Finset.univ.filter (fun yOut : Fin outL → Bool => yOut idx0 = true),
            ∑ wBits ∈ Finset.univ.filter (fun wBits : Fin W → Bool =>
              pdqmaOutVec K V_pcp C N x wBits r = yOut), ‖φ.ofLp wBits‖ ^ 2) =
          ∑ wBits ∈ Finset.univ.filter (fun wBits : Fin W → Bool =>
            pdqmaOutVec K V_pcp C N x wBits r idx0 = true), ‖φ.ofLp wBits‖ ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun wBits : Fin W → Bool =>
            pdqmaOutVec K V_pcp C N x wBits r idx0 = true)
          (t := Finset.univ.filter fun yOut : Fin outL → Bool => yOut idx0 = true)
          (g := fun wBits => pdqmaOutVec K V_pcp C N x wBits r)
          (fun wBits hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)]
        refine Finset.sum_congr rfl fun yOut hyOut => Finset.sum_congr ?_ fun _ _ => rfl
        ext wBits; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.mp hyOut).2, h⟩, fun h => h.2⟩
      rw [hfib_sum]
      let GoodZ := Finset.univ.filter fun z : Fin NN → ZMod p => (canonRep U w z).1 = true
      have hGoodZ_sub : GoodZ.image encHonest ⊆
          Finset.univ.filter fun wBits : Fin W → Bool =>
            pdqmaOutVec K V_pcp C N x wBits r idx0 = true := by
        intro wBits hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have ⟨_, _, _, hb0, _, _⟩ := pdqmaOutBits_spec K V_pcp C N x hp_eq hC_ge (encHonest z) r
        dsimp only [idx0]; rw [pdqmaOutVec_apply]
        rw [hb0, hvec_z z, hzOk_z z, (Finset.mem_filter.mp hz).2]; rfl
      have hcard_bad : (Finset.univ.filter fun z : Fin NN → ZMod p =>
          (canonRep U w z).1 = false).card ≤ p ^ 5 := by
        have ⟨hU_wf, hU_eq, hU_le5⟩ := buildFiberBasisNat_spec (K := K) (p := p) (B := B)
          (NN := NN) V_pcp x ρ ((List.ofFn r).drop (C n))
        have hU_len5 : U.length ≤ 5 := by
          dsimp only [U]
          rw [← hU_eq, basisToZMod_length U_nat hU_wf]; exact hU_le5
        exact (le_of_eq (card_canonRep_false_le hU_rref w)).trans
          (Nat.pow_le_pow_right hp_pos hU_len5)
      have hcard_good : p ^ NN - p ^ 5 ≤ GoodZ.card := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin NN → ZMod p)))
          (p := fun z => (canonRep U w z).1 = true)
        have hnot_eq : (Finset.univ.filter fun z : Fin NN → ZMod p =>
            ¬ (canonRep U w z).1 = true) =
            Finset.univ.filter fun z : Fin NN → ZMod p => (canonRep U w z).1 = false := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases (canonRep U w z).1 <;> simp
        rw [hnot_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hsum
        change GoodZ.card + _ = _ at hsum
        omega
      have hp5_le : p ^ 5 ≤ p ^ NN :=
        Nat.pow_le_pow_right hp_pos (le_trans (by norm_num : 5 ≤ 6) hN6)
      calc (999 / 1000 : ℝ)
          ≤ 1 - 1 / (p : ℝ) := by
            have : (1000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1000 ≤ p)
            have : 1 / (p : ℝ) ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) this
            linarith
        _ ≤ ((p ^ NN - p ^ 5 : ℕ) : ℝ) / (p : ℝ) ^ NN := by
            rw [Nat.cast_sub hp5_le, Nat.cast_pow, Nat.cast_pow, sub_div, div_self (by positivity)]
            have hp_le : (p : ℝ) ^ 5 / (p : ℝ) ^ NN ≤ 1 / (p : ℝ) := by
              have h6 : (p : ℝ) ^ 6 ≤ (p : ℝ) ^ NN :=
                pow_le_pow_right₀ (by exact_mod_cast hp_prime.one_lt.le) hN6
              rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              calc (p : ℝ) ^ 5 * (p : ℝ) = (p : ℝ) ^ 6 := by ring
                _ ≤ (p : ℝ) ^ NN := h6
            linarith
        _ ≤ (GoodZ.card : ℝ) / (p : ℝ) ^ NN :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_good) (by positivity)
        _ = ∑ z ∈ GoodZ, ‖φ.ofLp (encHonest z)‖ ^ 2 := by
            simp_rw [hφ_on_enc, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ = ∑ wBits ∈ GoodZ.image encHonest, ‖φ.ofLp wBits‖ ^ 2 :=
            (Finset.sum_image (f := fun wBits => ‖φ.ofLp wBits‖ ^ 2)
              (fun a _ b _ h => hencH_inj h)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hGoodZ_sub fun _ _ _ => sq_nonneg _
    calc (9 / 10 : ℝ)
        ≤ (999 / 1000 : ℝ) * (999 / 1000 : ℝ) := by norm_num
      _ ≤ (999 / 1000 : ℝ) *
          ∑ yOut ∈ Finset.univ.filter (fun yOut : Fin outL → Bool => yOut idx0 = true),
            ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hgood_mass (by norm_num)
      _ = ∑ yOut ∈ Finset.univ.filter (fun yOut : Fin outL → Bool => yOut idx0 = true),
            (999 / 1000 : ℝ) * ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ yOut ∈ Finset.univ.filter (fun yOut : Fin outL → Bool => yOut idx0 = true),
            branchAcceptWeight (q := q) V.accept x
              (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) :=
          Finset.sum_le_sum fun yOut hy => hgood_branch yOut (Finset.mem_filter.mp hy).2
      _ ≤ ∑ yOut : Fin outL → Bool,
            branchAcceptWeight (q := q) V.accept x
              (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => branchAcceptWeight_nonneg _ _ _
  calc (2 / 3 : ℝ) ≤ 9 / 10 := by norm_num
    _ = (1 / (2 : ℝ) ^ R) * ∑ _r : Fin R → Bool, (9 / 10 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
          one_div_mul_cancel (by positivity), one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hper_r r) (by positivity)


end Papers.arxiv_2403_02543
