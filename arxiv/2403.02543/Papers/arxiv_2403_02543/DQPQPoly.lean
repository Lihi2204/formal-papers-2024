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

public import Papers.arxiv_2403_02543.Defs

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.AffineCubeRREF
import Papers.arxiv_2403_02543.DQMALowerState
import Papers.arxiv_2403_02543.DQPQPolyCore
import Papers.arxiv_2403_02543.Juggle
import Papers.arxiv_2403_02543.JuggleCore
import Papers.arxiv_2403_02543.JuggleHash
import Papers.arxiv_2403_02543.JuggleHashCore
import Papers.arxiv_2403_02543.PCPOuterCodec
import Papers.arxiv_2403_02543.PDQMAFiber
import Papers.arxiv_2403_02543.PDQMAProtocol
import Papers.arxiv_2403_02543.ReversibleClean

/-!
# Proof of `DQP/qpoly = ALL`

Proves Theorem `thm:dqp/qpoly=all`: every decision language `L ⊆ {0, 1}^*` belongs to
`DQPQPoly_std`, using the universal P-uniform verifier `allVerifier`, the multilinear-extension
quantum advice state `allAdvice L`, and hash-assisted juggling along projective lines through `x`.

## Main results

* `Papers.arxiv_2403_02543.thm_dqp_qpoly_eq_all`: `DQPQPoly_std = ALL`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode
open Matrix Finset Real
open scoped BigOperators

private theorem norm_castQubits_qpoly {m₁ m₂ : ℕ} (h : m₁ = m₂) (ψ : Qubits m₁) :
    ‖(h ▸ ψ : Qubits m₂)‖ = ‖ψ‖ := by
  subst h; rfl

private theorem castQubits_witnessInit_apply {W anc m : ℕ} (h : W + anc = m) (φ : Qubits W)
    (s : Fin m → Bool) :
    (h ▸ witnessInitState (anc := anc) φ : Qubits m).ofLp s =
      if ∀ i : Fin anc, s ⟨W + i.val, by omega⟩ = false then
        φ.ofLp (fun i : Fin W => s ⟨i.val, by omega⟩)
      else 0 := by
  subst h
  rw [witnessInitState_eq, embedState_apply]
  have hiff : AgreeOff (Fin.castLEEmb (Nat.le_add_right W anc)) s (fun _ => false) ↔
      ∀ i : Fin anc, s ⟨W + i.val, by omega⟩ = false := by
    constructor
    · intro h i
      exact h ⟨W + i.val, by omega⟩ fun a ha => by
        have := congrArg Fin.val ha; dsimp at this; omega
    · intro h j hj
      have hge : W ≤ j.val := by by_contra hlt; exact hj ⟨j.val, by omega⟩ (Fin.ext rfl)
      have hje : (⟨W + (j.val - W), by omega⟩ : Fin (W + anc)) = j := Fin.ext (by dsimp; omega)
      simpa [hje] using h ⟨j.val - W, by omega⟩
  by_cases hanc0 : ∀ i : Fin anc, s ⟨W + i.val, by omega⟩ = false
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hanc0)),
      ite_eq_left_of_eq_true _ _ (eq_true hanc0)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp hanc0)),
      ite_eq_right_of_eq_false _ _ (eq_false hanc0)]

private theorem acceptProb_eq_of_fields_qpoly (V : DQPVerifier) (T : HiddenVariableTheory)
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

/-- **Theorem `thm:dqp/qpoly=all`**: `DQP/qpoly = ALL` (every decision language over `{0, 1}^*`
belongs to `DQPQPoly_std`). -/
theorem thm_dqp_qpoly_eq_all : DQPQPoly_std = ALL := by
  classical
  refine Set.Subset.antisymm (Set.subset_univ _) fun L _ => ?_
  obtain ⟨outStart, gen, hOS_pt, hgen_pt, hOS_ge, hgen_cls, hgen_sem⟩ :=
    exists_cleanCircuitFamily computableInPolyTime_allWitLen computableInPolyTime_allOutLen
      computableInPolyTime_allFiberMapBits
  obtain ⟨hashOutStart, hashGen, hHOS_pt, hHgen_pt, hHOS_ge, hHcls, hHtgt, hHsem⟩ :=
    exists_cleanHashCircuitFamily
  let V := allVerifier outStart hashOutStart gen hashGen hOS_pt hHOS_pt hgen_pt hHgen_pt
    hOS_ge hgen_cls hHOS_ge hHcls
  refine ⟨V, allAdvice L, norm_allAdvice L, fun T ⟨hM, hI, _⟩ x => ?_⟩
  let n := x.length
  let p := allPrime n
  let b := allElemBits n
  let W := allWitLen n
  let OS := outStart n
  let outL := allOutLen n
  let ancStart := OS + outL
  let m := allTotalWidth outStart hashOutStart n
  have ⟨hp_prime, hp10, hnp3⟩ := allPrime_spec n
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hb_lt : p < 2 ^ b := allPrime_lt_two_pow n
  have hOS_in : W + n + 1 ≤ OS := hOS_ge n
  have houtL_eq : outL = 1 + n * b := allOutLen_eq n
  have hm_def : m = OS + outL + (hashOutStart (W + allHashK n) + (W + allHashK n)) :=
    allTotalWidth_eq outStart hashOutStart n
  have hW_le : W ≤ m := by omega
  have hOS_m : OS + outL ≤ m := by omega
  let P_mle : MvPolynomial (Fin n) (ZMod p) :=
    multilinearExtension fun u : Fin n → Bool => if List.ofFn u ∈ L then (1 : ZMod p) else 0
  let fH (z : Fin n → ZMod p) : ZMod p := MvPolynomial.eval z P_mle
  let encH (z : Fin n → ZMod p) : Fin W → Bool := encZY hb_lt z (fH z)
  have hencH_inj : Function.Injective encH := fun z₁ z₂ h =>
    (Prod.mk.inj (encZY_injective hb_lt h)).1
  have hP_deg : P_mle.totalDegree ≤ n := by
    simpa [Fintype.card_fin] using totalDegree_multilinearExtension_le
      (fun u : Fin n → Bool => if List.ofFn u ∈ L then (1 : ZMod p) else 0)
  let xVec : Fin n → Bool := fun i => x[i.val]'i.isLt
  have hxVec_ofFn : List.ofFn xVec = x := by
    apply List.ext_getElem (by simp [n]); intro i hi _; simp [xVec]
  have hP_at_x : fH (bitPoint xVec) = if x ∈ L then (1 : ZMod p) else 0 := by
    dsimp only [fH, P_mle]
    rw [eval_multilinearExtension, hxVec_ofFn]
  let gs := allGates outStart gen hashGen x
  have hex_ψ₀ : ∃ ψ₀ : Qubits m,
      ‖ψ₀‖ = 1 ∧
      (∀ s : Fin m → Bool, ψ₀.ofLp s =
        if ∀ i : Fin (m - W), s ⟨W + i.val, by omega⟩ = false then
          (allAdvice L n).ofLp (fun i : Fin W => s ⟨i.val, by omega⟩) else 0) ∧
      V.acceptProb T x (allAdvice L n) =
        ∑ h : Fin (gs.length + 1) → Fin (2 ^ m),
          if allAcceptFn outStart gen hashGen
              (x, DQPVerifier.decodeHistory m (gs.length + 1) h) then
            hiddenVariableHistoryProb T m gs ψ₀ h
          else 0 := by
    have hm_eq : W + (m - W) = m := Nat.add_sub_of_le hW_le
    refine ⟨hm_eq ▸ witnessInitState (anc := m - W) (allAdvice L n), ?_, ?_, ?_⟩
    · exact (norm_castQubits_qpoly hm_eq _).trans (by rw [norm_witnessInitState, norm_allAdvice])
    · intro s; exact castQubits_witnessInit_apply hm_eq (allAdvice L n) s
    · have hW_eq : V.witnessLength x.length = W := rfl
      have hAnc_eq : V.ancillaLength x.length = m - W := rfl
      have hgs_eq' : V.gates x = gs := rfl
      have hacc_fn : V.accept = allAcceptFn outStart gen hashGen := rfl
      exact acceptProb_eq_of_fields_qpoly V T x hW_eq hAnc_eq hm_eq hgs_eq' hacc_fn (allAdvice L n)
  obtain ⟨ψ₀, hψ₀_unit, hψ₀_apply, hacc_eq⟩ := hex_ψ₀
  -- Case 1: `n = 0` (empty input `x = []`).
  by_cases hn0 : n = 0
  · have hx0 : x.length = 0 := hn0
    have hgs_nil : gs = [] := by
      dsimp only [gs]; rw [allGates_eq]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)]
    let z0 : Fin n → ZMod p := fun i => Fin.elim0 (hn0 ▸ i)
    let w0 : Fin m → Bool := fun j => if hj : j.val < W then encH z0 ⟨j.val, hj⟩ else false
    have hψ₀_eq : ψ₀ = ket w0 := by
      ext s
      rw [hψ₀_apply s]
      have hcard0 : (p : ℝ) ^ n = 1 := by rw [hn0, pow_zero]
      have hsum1 : (∑ z : Fin n → ZMod p, ket (encZY hb_lt z (MvPolynomial.eval z P_mle))) =
          ket (encH z0) :=
        Finset.sum_eq_single z0
          (fun z _ hne => absurd (funext fun i => Fin.elim0 (hn0 ▸ i)) hne)
          (fun h => absurd (Finset.mem_univ _) h)
      by_cases hanc0 : ∀ i : Fin (m - W), s ⟨W + i.val, by omega⟩ = false
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hanc0)]
        have h2 : (allAdvice L n).ofLp (fun i => s ⟨i.val, by omega⟩) =
            (ket (encH z0)).ofLp (fun i => s ⟨i.val, by omega⟩) := by
          rw [allAdvice_eq]; dsimp only
          change ((((Real.sqrt ((p : ℝ) ^ n))⁻¹ : ℝ) : ℂ) •
            ∑ z : Fin n → ZMod p, ket (encZY hb_lt z (MvPolynomial.eval z P_mle))).ofLp _ = _
          rw [hcard0, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul, hsum1]
        rw [h2, ket_apply, ket_apply]
        have hiff : (fun i : Fin W => s ⟨i.val, by omega⟩) = encH z0 ↔ s = w0 := by
          constructor
          · intro h; funext j; dsimp only [w0]; split_ifs with hj
            · exact congrFun h ⟨j.val, hj⟩
            · have := hanc0 ⟨j.val - W, by omega⟩
              have hje : (⟨W + (j.val - W), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              rwa [hje] at this
          · intro h; rw [h]; funext i; simp only [w0, i.isLt, ↓reduceDIte]
        by_cases hs : s = w0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hs)),
            ite_eq_left_of_eq_true _ _ (eq_true hs)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp hs)),
            ite_eq_right_of_eq_false _ _ (eq_false hs)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hanc0), ket_apply]
        have hne : s ≠ w0 := fun h => hanc0 fun i => by
          rw [h]; simp [w0, show ¬ W + i.val < W by omega]
        simp [hne]
    have hbin_w0 : binaryValue ((List.ofFn w0).take b) = (fH z0).val := by
      have hWb : W = b := by dsimp only [W, b]; rw [allWitLen_eq, hn0]; ring
      have htake : (List.ofFn w0).take b = List.ofFn (encZY hb_lt z0 (fH z0)) := by
        apply List.ext_getElem (by
          rw [List.length_take, List.length_ofFn, List.length_ofFn, hn0, zero_add, one_mul,
            Nat.min_eq_left (hWb ▸ hW_le)])
        intro i hi _
        simp only [List.length_take, List.length_ofFn] at hi
        have hiW : i < W := by omega
        simp only [List.getElem_take, List.getElem_ofFn, w0, encH, hiW, ↓reduceDIte]
        rfl
      rw [htake, ofFn_encZY, encZYBits_eq]
      have h0pack : packNatList p b (List.ofFn fun i : Fin n => (z0 i).val) = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [length_packNatList hp_pos hb_lt, List.length_ofFn, hn0, zero_mul]
      rw [h0pack, List.nil_append, binaryValue_binaryWord]
    have hval0 : (fH z0).val = if x ∈ L then 1 else 0 := by
      have hz_eq : z0 = bitPoint xVec := funext fun i => Fin.elim0 (hn0 ▸ i)
      rw [hz_eq, hP_at_x]
      by_cases hxL : x ∈ L
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hxL), ite_eq_left_of_eq_true _ _ (eq_true hxL),
          ZMod.val_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxL),
          ite_eq_right_of_eq_false _ _ (eq_false hxL), ZMod.val_zero]
    have hhist_eval (h : Fin (gs.length + 1) → Fin (2 ^ m)) :
        hiddenVariableHistoryProb T m gs ψ₀ h =
          if h 0 = BitString.equivFin m w0 then 1 else 0 := by
      rw [hiddenVariableHistoryProb_eq]
      have hlen0 : gs.length = 0 := by rw [hgs_nil]; rfl
      have hprod1 : (∏ t : Fin gs.length,
          T.S (2 ^ m) (pureDensity (stateAt m gs ψ₀ t.val))
            ((gs[t.val]).unitary m) (h ⟨t.val, by omega⟩) (h ⟨t.val + 1, by omega⟩)) = 1 :=
        Finset.prod_eq_one fun t _ =>
          absurd (show t.val < 0 by have := t.isLt; omega) (Nat.not_lt_zero _)
      rw [hprod1, mul_one, hψ₀_eq, ket_apply]
      by_cases h0 : h 0 = BitString.equivFin m w0
      · rw [h0, Equiv.symm_apply_apply]; simp
      · have hne : (BitString.equivFin m).symm (h 0) ≠ w0 := fun heq =>
          h0 ((BitString.equivFin m).symm.injective (by simpa using heq))
        simp [h0, hne]
    rw [hacc_eq]
    have hsum_eq : (∑ h : Fin (gs.length + 1) → Fin (2 ^ m),
        if allAcceptFn outStart gen hashGen (x, DQPVerifier.decodeHistory m (gs.length + 1) h) then
          hiddenVariableHistoryProb T m gs ψ₀ h
        else 0) = if x ∈ L then 1 else 0 := by
      let h0fn : Fin (gs.length + 1) → Fin (2 ^ m) := fun _ => BitString.equivFin m w0
      rw [Finset.sum_eq_single h0fn]
      · rw [hhist_eval h0fn, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        rw [allAcceptFn_eq, DQPVerifier.decodeHistory_eq]; dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hx0),
          List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        dsimp only [h0fn]
        rw [Equiv.symm_apply_apply, hbin_w0, hval0]
        by_cases hxL : x ∈ L <;> simp [hxL]
      · intro h _ hne
        have hne0 : h 0 ≠ BitString.equivFin m w0 := fun h0 => by
          apply hne; funext i
          have hlen0 : gs.length = 0 := by rw [hgs_nil]; rfl
          have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega)
          rw [hi0, h0]
        rw [hhist_eval h, ite_eq_right_of_eq_false _ _ (eq_false hne0), ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq]
    exact ⟨fun hx => by rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]; norm_num,
      fun hx => by rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]; norm_num⟩
  -- Case 2: `n ≥ 1`.
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let wRaw : List ℕ := (List.range n).map fun i => if x.getD i false then 1 else 0
  have hwRaw_len : wRaw.length = n := by simp [wRaw]
  have hwRaw_vec : listToVec (N := n) p wRaw = bitPoint xVec := by
    funext i; simp only [listToVec_apply, wRaw, bitPoint, xVec]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ i.isLt]
    cases x[i.val]'i.isLt <;> simp
  let outBits (z : Fin n → ZMod p) : List Bool :=
    let zRaw := List.ofFn fun i : Fin n => (z i).val
    let res := canonRepNat p [] wRaw zRaw
    res.1 :: packNatList p b res.2
  have houtBits_len (z : Fin n → ZMod p) : (outBits z).length = outL := by
    dsimp only [outBits]; rw [houtL_eq]
    rw [List.length_cons, length_packNatList hp_pos hb_lt, canonRepNat_length, List.length_ofFn,
      add_comm]
  let postState (z : Fin n → ZMod p) : Fin m → Bool := fun j =>
    if h1 : j.val < W then encH z ⟨j.val, h1⟩
    else if _h2 : OS ≤ j.val ∧ j.val < OS + outL then (outBits z).getD (j.val - OS) false
    else false
  have hpost_inj : Function.Injective postState := fun z₁ z₂ h => hencH_inj (funext fun i => by
    have := congrFun h ⟨i.val, by omega⟩; simpa [postState, i.isLt] using this)
  let invN : ℂ := ((Real.sqrt ((p : ℝ) ^ n))⁻¹ : ℝ)
  have hinvN_ne : invN ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
  let initSt : Qubits m := invN • ∑ z : Fin n → ZMod p, ket (postState z)
  have hinit_apply (s : Fin m → Bool) :
      initSt.ofLp s = if ∃ z, postState z = s then invN else 0 := by
    dsimp only [initSt]
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, ket_apply]
    split_ifs with h
    · obtain ⟨z₀, hz₀⟩ := h
      rw [Finset.sum_eq_single z₀ (fun z₁ _ hne =>
          ite_eq_right_of_eq_false _ _ (eq_false fun h1 =>
            hne (hpost_inj (hz₀.trans h1)).symm))
        (fun h1 => absurd (Finset.mem_univ _) h1),
        ite_eq_left_of_eq_true _ _ (eq_true hz₀.symm), mul_one]
    · rw [Finset.sum_eq_zero fun z _ => ite_eq_right_of_eq_false _ _ (eq_false fun h1 =>
        h ⟨z, h1.symm⟩), mul_zero]
  have hinit_post (z : Fin n → ZMod p) : initSt.ofLp (postState z) = invN := by
    rw [hinit_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨z, rfl⟩)]
  have hinit_norm_sq (z : Fin n → ZMod p) : ‖initSt.ofLp (postState z)‖ ^ 2 = 1 / (p : ℝ) ^ n := by
    rw [hinit_post z]; dsimp only [invN]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by positivity), one_div]
  have hinit_zero_anc (s : Fin m → Bool) (hne : initSt.ofLp s ≠ 0) (j : Fin m)
      (hj : ancStart ≤ j.val) : s j = false := by
    rw [hinit_apply] at hne
    have hex : ∃ z, postState z = s := by by_contra h0; simp [h0] at hne
    obtain ⟨z, rfl⟩ := hex
    simp [postState, show ¬ j.val < W by omega, show ¬ (OS ≤ j.val ∧ j.val < OS + outL) by omega]
  let t0 := (gen x).length
  let jugStep := hashJuggleStep hashGen 0 W (allHashK n) ancStart
  let L_jug := jugStep.length
  let R := allJuggleRounds n
  have hgs_eq : gs = codesToDQPGates (gen x) ++ repeatCircuit R jugStep := by
    have hxne : x.length ≠ 0 := hn0
    dsimp only [gs]; rw [allGates_eq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hxne)]
  have hlen_c : (codesToDQPGates (gen x)).length = t0 := by simp [codesToDQPGates_eq, t0]
  have hgs_len : gs.length = t0 + R * L_jug := by
    rw [hgs_eq, List.length_append, hlen_c, length_repeatCircuit]
  have hgen_cl : IsClassical m (gen x) := hgen_cls x m hOS_m
  have hst_t0 : stateAt m gs ψ₀ t0 = initSt := by
    rw [hgs_eq, stateAt_append_left m (codesToDQPGates (gen x)) _ ψ₀ hlen_c.ge]
    have hψ₀_exp : ψ₀ = invN • ∑ z : Fin n → ZMod p,
        ket (fun j : Fin m => if h1 : j.val < W then encH z ⟨j.val, h1⟩ else false) := by
      ext s
      rw [hψ₀_apply s, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum]
      simp only [Finset.sum_apply, ket_apply]
      by_cases hanc0 : ∀ i : Fin (m - W), s ⟨W + i.val, by omega⟩ = false
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hanc0)]
        change (invN • ∑ z : Fin n → ZMod p, ket (encH z)).ofLp
          (fun i => s ⟨i.val, by omega⟩) = _
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum]
        simp only [Finset.sum_apply, ket_apply]
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        have hiff : (fun i : Fin W => s ⟨i.val, by omega⟩) = encH z ↔
            s = (fun j : Fin m => if h1 : j.val < W then encH z ⟨j.val, h1⟩ else false) := by
          constructor
          · intro h; funext j; split_ifs with hj
            · exact congrFun h ⟨j.val, hj⟩
            · have := hanc0 ⟨j.val - W, by omega⟩
              have hje : (⟨W + (j.val - W), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              rwa [hje] at this
          · intro h; subst h; funext i; simp [i.isLt]
        by_cases hs : (fun i : Fin W => s ⟨i.val, by omega⟩) = encH z
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hs),
            ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hs))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hs),
            ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr hs))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hanc0)]
        symm; rw [Finset.sum_eq_zero, mul_zero]; intro z _
        have hne : s ≠ fun j : Fin m => if h1 : j.val < W then encH z ⟨j.val, h1⟩ else false :=
          fun h => hanc0 fun i => by rw [h]; simp [show ¬ W + i.val < W by omega]
        simp [hne]
    rw [hψ₀_exp, stateAt_smul, stateAt_sum]
    dsimp only [initSt]; congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [stateAt_codesToDQPGates_ket hgen_cl]
    congr 1; funext j
    set X0 : Fin m → Bool := fun j => if h1 : j.val < W then encH z ⟨j.val, h1⟩ else false
    have hX0_scr : ∀ q, W ≤ q → q < OS → readBit X0 q = false := fun q hq1 hq2 => by
      rw [readBit_of_lt X0 (by omega)]; simp [X0, show ¬ q < W by omega]
    have hsem := hgen_sem x m hOS_m X0 hX0_scr j.val
    rw [readBit_of_lt _ j.isLt, readBit_of_lt _ j.isLt] at hsem
    rw [hsem]
    have hinp_eq : (List.range W).map (readBit X0) = List.ofFn (encH z) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      rw [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        readBit_of_lt X0 (lt_of_lt_of_le hi hW_le), X0, hi, ↓reduceDIte]
    have hmap_eq : allFiberMapBits (n, (List.range W).map (readBit X0) ++ x) = outBits z := by
      rw [allFiberMapBits_eq]; dsimp only [outBits]
      have hlenW : ((List.range W).map (readBit X0)).length = W := by simp
      rw [List.take_left' hlenW, List.drop_left' hlenW, hinp_eq]
      have htake_z : (List.ofFn (encH z)).take (n * b) =
          packNatList p b (List.ofFn fun i : Fin n => (z i).val) := by
        change (List.ofFn (encZY hb_lt z (fH z))).take (n * b) = _
        rw [ofFn_encZY, encZYBits_eq]
        have hlen : (packNatList p b (List.ofFn fun i : Fin n => (z i).val)).length = n * b := by
          rw [length_packNatList hp_pos hb_lt, List.length_ofFn]
        rw [List.take_left' hlen]
      rw [htake_z]
      have hunp : unpackRawUnaryList p b n
            (packNatList p b (List.ofFn fun i : Fin n => (z i).val)) =
          List.ofFn fun i : Fin n => (z i).val := by
        have := unpackRawUnaryList_packNatList_append hp_pos hb_lt
          (List.ofFn fun i : Fin n => (z i).val) (fun a ha => by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact ZMod.val_lt _) []
        simpa using this
      rw [hunp]
      have hzOk : (List.ofFn fun i : Fin n => (z i).val).all (fun a => decide (a < p)) = true := by
        rw [List.all_eq_true]; intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact decide_eq_true (ZMod.val_lt _)
      rw [hzOk, Bool.and_true]
    rw [hmap_eq]
    by_cases hjO : OS ≤ j.val ∧ j.val < OS + outL
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjO)]
      have hjW : ¬ j.val < W := by omega
      dsimp only [X0, postState]
      rw [dite_eq_right hjW, dite_eq_right hjW, dite_eq_left hjO, Bool.false_xor]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hjO)]
      dsimp only [X0, postState]
      split_ifs with hjW
      · rfl
      · rfl
  have hst_jug_self (ψ : Qubits m) : stateAt m jugStep ψ L_jug = ψ :=
    stateAt_hashJuggleStep_self hHOS_ge hHcls (by omega)
      (by dsimp only [ancStart]; omega) ψ
  have hst_ckpt (r : ℕ) (hr : r ≤ R) : stateAt m gs ψ₀ (t0 + r * L_jug) = initSt := by
    induction r with
    | zero => simpa using hst_t0
    | succ r ih =>
      have h1 : t0 + (r + 1) * L_jug = (t0 + r * L_jug) + L_jug := by rw [Nat.succ_mul]; omega
      rw [h1]
      have hsl : ∀ s ≤ L_jug, stateAt m gs ψ₀ (t0 + r * L_jug + s) =
        stateAt m jugStep initSt s := by
        intro s hs; induction s with
        | zero => simp only [add_zero, stateAt_zero]; exact ih (by omega)
        | succ s ihs =>
          rw [show t0 + r * L_jug + (s + 1) = (t0 + r * L_jug + s) + 1 by omega]
          have hidx : t0 + r * L_jug + s < gs.length := by
            rw [hgs_len]; have : r * L_jug + L_jug ≤ R * L_jug := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
            omega
          have hge : gs[t0 + r * L_jug + s]'hidx = jugStep[s]'(by omega) := by
            simp only [hgs_eq]
            rw [List.getElem_append_right (by rw [hlen_c]; omega)]
            convert getElem_repeatCircuit (R := R) (step := jugStep) (by omega : r < R)
              (by omega : s < L_jug) using 2
            dsimp only [L_jug]; rw [hlen_c]; omega
          simp only [stateAt_succ, List.getElem?_eq_getElem hidx,
            List.getElem?_eq_getElem (by omega : s < L_jug), ihs (by omega), hge]
      rw [hsl L_jug le_rfl, hst_jug_self]
  let ts : Fin (R + 1) → ℕ := fun r => t0 + r.val * L_jug
  have hts_mono : Monotone ts := fun i j hij => Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) t0
  have hts_le : ts (Fin.last R) ≤ gs.length := by rw [hgs_len]; dsimp [ts]; omega
  -- Helper: decoding any `postState z` recovers `(z, fH z)`.
  have hdec_post (z : Fin n → ZMod p) :
      decodeSampleZY p b n (List.ofFn (postState z)) =
        (List.ofFn fun i : Fin n => (z i).val, (fH z).val) := by
    have htake : (List.ofFn (postState z)).take W = List.ofFn (encH z) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi _
      simp only [List.length_take, List.length_ofFn] at hi
      have hilt : i < W := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      simp [postState, hilt]
    have hsplit : List.ofFn (postState z) =
      List.ofFn (encH z) ++ (List.ofFn (postState z)).drop W := by
      rw [← htake, List.take_append_drop]
    rw [hsplit]
    exact decodeSampleZY_encZY_append hb_lt z (fH z) _
  -- Helper: for any `z`, `(outBits z).getD 0 false = (canonRep [] (bitPoint xVec) z).1` and
  -- unpacking the direction slice gives `(canonRepNat p [] wRaw zList).2`.
  have hout_spec (z : Fin n → ZMod p) :
      let zList := List.ofFn fun i : Fin n => (z i).val
      let res := canonRepNat p [] wRaw zList
      (List.ofFn (postState z)).getD OS false = res.1 ∧
      unpackRawUnaryList p b n (((List.ofFn (postState z)).drop (OS + 1)).take (n * b)) = res.2 ∧
      res.1 = (canonRep ([] : List (Fin n × (Fin n → ZMod p))) (bitPoint xVec) z).1 ∧
      listToVec (N := n) p res.2 =
        (canonRep ([] : List (Fin n × (Fin n → ZMod p))) (bitPoint xVec) z).2 := by
    intro zList res
    have hcr := canonRepNat_eq_canonRep (N := n) (p := p) [] (fun _ h => nomatch h)
      hwRaw_len (List.length_ofFn (f := fun i : Fin n => (z i).val))
    have hzv : listToVec (N := n) p zList = z := by
      funext i; simp only [listToVec_apply, zList]
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, ZMod.natCast_zmod_val]
    rw [hwRaw_vec, hzv] at hcr
    refine ⟨?_, ?_, hcr.1, hcr.2⟩
    · rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
      dsimp only [postState, outBits, res, zList]
      rw [dite_eq_right (by omega), dite_eq_left (by omega), Nat.sub_self, List.getD_cons_zero]
    · have hpack_len : (packNatList p b res.2).length = n * b := by
        rw [length_packNatList hp_pos hb_lt, canonRepNat_length, List.length_ofFn]
      have hslice : ((List.ofFn (postState z)).drop (OS + 1)).take (n * b) =
          packNatList p b res.2 := by
        apply List.ext_getElem (by
          simp only [List.length_take, List.length_drop, List.length_ofFn, hpack_len]; omega)
        intro i hi _
        simp only [List.length_take, List.length_drop, List.length_ofFn] at hi
        have hilt : i < n * b := lt_of_lt_of_le hi (Nat.min_le_left _ _)
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, postState,
          show ¬ OS + 1 + i < W by omega,
          show OS ≤ OS + 1 + i ∧ OS + 1 + i < OS + outL by omega,
          true_and, ↓reduceDIte, show OS + 1 + i - OS = i + 1 by omega, outBits]
        rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by rw [hpack_len]; exact hilt)]
      rw [hslice]
      have hlen_res : res.2.length = n := by
        rw [canonRepNat_length, List.length_ofFn]
      have h_unp := unpackRawUnaryList_packNatList_append hp_pos hb_lt res.2
        (canonRepNat_mem_lt hp_pos [] wRaw zList) []
      rw [List.append_nil, hlen_res] at h_unp
      exact h_unp
  -- Split into completeness (`x ∈ L`) and soundness (`x ∉ L`).
  constructor
  · intro hxL
    -- Every nonzero fiber `e` of size `p - 1` visits all its points with prob `≥ 999 / 1000`.
    let U0 : List (Fin n × (Fin n → ZMod p)) := []
    have hU0_rref : IsRREF U0 := ⟨by simp [U0], fun i => Fin.elim0 i⟩
    let GoodE : Finset (Fin n → ZMod p) :=
      Finset.univ.filter fun e => ∃ z : Fin n → ZMod p, canonRep U0 (bitPoint xVec) z = (true, e)
    let FibZ (e : Fin n → ZMod p) : Finset (Fin n → ZMod p) :=
      Finset.univ.filter fun z => canonRep U0 (bitPoint xVec) z = (true, e)
    let FibSet (e : Fin n → ZMod p) : Finset (Fin (2 ^ m)) :=
      (FibZ e).image fun z => BitString.equivFin m (postState z)
    have hper_fib (e : Fin n → ZMod p) (he : e ∈ GoodE) :
        (999 / 1000 : ℝ) *
            (∑ u ∈ FibSet e, ‖initSt.ofLp ((BitString.equivFin m).symm u)‖ ^ 2) ≤
          ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
              h ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R)); omega⟩ ∈ FibSet e ∧
              allAcceptFn outStart gen hashGen
                (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
            hiddenVariableHistoryProb T m gs ψ₀ h := by
      obtain ⟨z₀, hz₀_rep⟩ := (Finset.mem_filter.mp he).2
      have hcard_fib : (FibZ e).card = p - 1 := by
        simpa [U0] using card_fiber_eq hU0_rref (bitPoint xVec) z₀ hz₀_rep
      have hcard_set : (FibSet e).card ≤ p :=
        Finset.card_image_le.trans (by rw [hcard_fib]; exact Nat.sub_le p 1)
      let BFib : Set (Fin (2 ^ m)) :=
        {i | ∀ j : Fin m, W ≤ j.val → j.val < ancStart →
          (BitString.equivFin m).symm i j = postState z₀ j}
      have hBFib_inv (t : Fin m) (ht : t.val < W ∨ ancStart ≤ t.val) (s : Fin m → Bool) :
          BitString.equivFin m s ∈ BFib ↔
            BitString.equivFin m (Function.update s t (!s t)) ∈ BFib := by
        simp only [BFib, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
        refine forall_congr' fun j => imp_congr_right fun hj1 => imp_congr_right fun hj2 => ?_
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega))]
      have hBFib_supp (s : Fin m → Bool) (hne : initSt.ofLp s ≠ 0) :
          BitString.equivFin m s ∈ BFib ↔ BitString.equivFin m s ∈ FibSet e := by
        rw [hinit_apply] at hne
        have hex : ∃ z, postState z = s := by by_contra h0; simp [h0] at hne
        obtain ⟨z, rfl⟩ := hex
        constructor
        · intro hbf
          refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hs_z := hout_spec z
          have hs_0 := hout_spec z₀
          have hbit0 : (List.ofFn (postState z)).getD OS false =
              (List.ofFn (postState z₀)).getD OS false := by
            have hOS_lt : OS < m := by omega
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hOS_lt),
              List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hOS_lt),
              List.getElem_ofFn, List.getElem_ofFn]
            have := hbf ⟨OS, hOS_lt⟩ (by change W ≤ OS; omega)
              (by change OS < ancStart; dsimp only [ancStart]; omega)
            simpa using this
          have hslice_eq : ((List.ofFn (postState z)).drop (OS + 1)).take (n * b) =
              ((List.ofFn (postState z₀)).drop (OS + 1)).take (n * b) := by
            have hOSnb : OS + 1 + n * b ≤ m := by omega
            apply List.ext_getElem (by
              simp only [List.length_take, List.length_drop, List.length_ofFn])
            intro i hi _
            simp only [List.length_take, List.length_drop, List.length_ofFn] at hi
            have hilt : i < n * b := lt_of_lt_of_le hi (Nat.min_le_left _ _)
            simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
            have := hbf ⟨OS + 1 + i, by omega⟩ (by change W ≤ OS + 1 + i; omega) (by
              change OS + 1 + i < ancStart
              dsimp only [ancStart]
              omega)
            simpa using this
          have h1 : (canonRep U0 (bitPoint xVec) z).1 = true := by
            rw [← hs_z.2.2.1, ← hs_z.1, hbit0, hs_0.1, hs_0.2.2.1, hz₀_rep]
          have h2 : (canonRep U0 (bitPoint xVec) z).2 = e := by
            rw [← hs_z.2.2.2, ← hs_z.2.1, hslice_eq, hs_0.2.1, hs_0.2.2.2, hz₀_rep]
          exact Prod.ext h1 h2
        · intro hmem
          obtain ⟨z', hz', heq⟩ := Finset.mem_image.mp hmem
          have hz_eq : z' = z := hpost_inj ((BitString.equivFin m).injective heq)
          subst hz_eq
          have hz_rep : canonRep U0 (bitPoint xVec) z' = (true, e) := (Finset.mem_filter.mp hz').2
          have hout_eq : outBits z' = outBits z₀ := by
            have hs1 := hout_spec z'
            have hs0 := hout_spec z₀
            have h1 : (canonRepNat p [] wRaw (List.ofFn fun i => (z' i).val)).1 =
                (canonRepNat p [] wRaw (List.ofFn fun i => (z₀ i).val)).1 := by
              rw [hs1.2.2.1, hs0.2.2.1, hz_rep, hz₀_rep]
            have h2 : (canonRepNat p [] wRaw (List.ofFn fun i => (z' i).val)).2 =
                (canonRepNat p [] wRaw (List.ofFn fun i => (z₀ i).val)).2 := by
              have hl1 : (canonRepNat p [] wRaw (List.ofFn fun i => (z' i).val)).2.length = n := by
                rw [canonRepNat_length, List.length_ofFn]
              have hl0 : (canonRepNat p [] wRaw (List.ofFn fun i => (z₀ i).val)).2.length = n := by
                rw [canonRepNat_length, List.length_ofFn]
              apply List.ext_getElem (hl1.trans hl0.symm)
              intro i hi _
              have hilt : i < n := hl1 ▸ hi
              have hv : listToVec (N := n) p
                  (canonRepNat p [] wRaw (List.ofFn fun i => (z' i).val)).2 ⟨i, hilt⟩ =
                  listToVec (N := n) p
                    (canonRepNat p [] wRaw (List.ofFn fun i => (z₀ i).val)).2 ⟨i, hilt⟩ := by
                rw [hs1.2.2.2, hs0.2.2.2, hz_rep, hz₀_rep]
              simp only [listToVec_apply, List.getD_eq_getElem _ _ hi,
                List.getD_eq_getElem _ _ (hl0 ▸ hilt)] at hv
              have hm1 := canonRepNat_mem_lt hp_pos [] wRaw (List.ofFn fun i => (z' i).val) _
                (List.getElem_mem hi)
              have hm0 := canonRepNat_mem_lt hp_pos [] wRaw (List.ofFn fun i => (z₀ i).val) _
                (List.getElem_mem (hl0 ▸ hilt))
              have hval := congrArg ZMod.val hv
              rwa [ZMod.val_natCast_of_lt hm1, ZMod.val_natCast_of_lt hm0] at hval
            unfold outBits; dsimp only; rw [h1, h2]
          intro j hj1 hj2
          simp only [Equiv.symm_apply_apply, postState, show ¬ j.val < W by omega, ↓reduceDIte]
          by_cases hjo : OS ≤ j.val ∧ j.val < OS + outL
          · simp [hjo, hout_eq]
          · simp [hjo]
      let BFibFin : Finset (Fin (2 ^ m)) := Finset.univ.filter fun i => i ∈ BFib
      let P_vis (v : Fin (R + 1) → Fin (2 ^ m)) : Prop :=
        v 0 ∈ BFibFin ∧ ∀ t ∈ FibSet e, ∃ r : Fin (R + 1), v r = t
      have hsub_hist :
          (∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
              0 < hiddenVariableHistoryProb T m gs ψ₀ h ∧
              P_vis fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩),
            hiddenVariableHistoryProb T m gs ψ₀ h) ≤
          ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
              h ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R)); omega⟩ ∈ FibSet e ∧
              allAcceptFn outStart gen hashGen
                (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
            hiddenVariableHistoryProb T m gs ψ₀ h := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
          hiddenVariableHistoryProb_nonneg T m gs hψ₀_unit h
        obtain ⟨hpos, hv0_in, hvis⟩ := (Finset.mem_filter.mp hh).2
        have hsupp0 := hvHistoryProb_pos_mem_supp hM m gs hψ₀_unit h hpos
          ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R)); omega⟩
        rw [hst_t0] at hsupp0
        have hne0 : initSt.ofLp ((BitString.equivFin m).symm
            (h ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R)); omega⟩)) ≠ 0 := fun h0 => by
          rw [h0, norm_zero, zero_pow two_ne_zero] at hsupp0; exact lt_irrefl 0 hsupp0
        have hv0_fib : h ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R)); omega⟩ ∈
            FibSet e := by
          have := (hBFib_supp _ hne0).mp (by simpa [ts,
            BFibFin] using (Finset.mem_filter.mp hv0_in).2)
          simpa using this
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_fib, ?_⟩
        -- Show `allAcceptFn` returns `true` on `h`.
        rw [allAcceptFn_eq]; dsimp only
        simp only [show x.length ≠ 0 from hn0, ↓reduceIte]
        set hist := DQPVerifier.decodeHistory m (gs.length + 1) h
        set S := (List.range (R + 1)).map fun r => hist.getD (t0 + r * L_jug) []
        set eRaw := unpackRawUnaryList p b n (((S.getD 0 []).drop (OS + 1)).take (n * b))
        set zyList := S.map (decodeSampleZY p b n)
        -- Every checkpoint `r` in `S` equals `List.ofFn (postState z_r)` for some `z_r`.
        have hS_get (r : Fin (R + 1)) :
            ∃ z : Fin n → ZMod p, S.getD r.val [] = List.ofFn (postState z) := by
          have htr : ts r ≤ gs.length := (hts_mono (Fin.le_last r)).trans hts_le
          have hsuppr := hvHistoryProb_pos_mem_supp hM m gs hψ₀_unit h hpos ⟨ts r, by omega⟩
          rw [hst_ckpt r.val (Nat.lt_succ_iff.mp r.isLt), hinit_apply] at hsuppr
          have hex : ∃ z, postState z = (BitString.equivFin m).symm (h ⟨ts r, by omega⟩) := by
            by_contra h0; simp [h0] at hsuppr
          obtain ⟨z, hz⟩ := hex
          refine ⟨z, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [S, r.isLt])]
          simp only [S, List.getElem_map, List.getElem_range, hist, DQPVerifier.decodeHistory_eq]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn, ← hz]
        have hS0_z0 : ∃ z1 ∈ FibZ e, S.getD 0 [] = List.ofFn (postState z1) := by
          obtain ⟨z1, hz1, heq1⟩ := Finset.mem_image.mp hv0_fib
          refine ⟨z1, hz1, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [S])]
          simp only [S, List.getElem_map, List.getElem_range, zero_mul, add_zero, hist,
            DQPVerifier.decodeHistory_eq]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
          exact congrArg List.ofFn ((BitString.equivFin m).injective (by simpa using heq1.symm))
        obtain ⟨z1, hz1_mem, hS0_eq⟩ := hS0_z0
        have hz1_rep : canonRep U0 (bitPoint xVec) z1 = (true, e) :=
          (Finset.mem_filter.mp hz1_mem).2
        have hs1 := hout_spec z1
        have hflag0 : (S.getD 0 []).getD OS false = true := by
          rw [hS0_eq, hs1.1, hs1.2.2.1, hz1_rep]
        have heRaw_eq : eRaw = (canonRepNat p [] wRaw (List.ofFn fun i => (z1 i).val)).2 := by
          dsimp only [eRaw]; rw [hS0_eq]; exact hs1.2.1
        have heRaw_len : eRaw.length = n := by
          rw [heRaw_eq, canonRepNat_length, List.length_ofFn]
        have heRaw_vec : listToVec (N := n) p eRaw = e := by
          rw [heRaw_eq, hs1.2.2.2, hz1_rep]
        have heOk : eRaw.all (fun a => decide (a < p)) = true := by
          rw [List.all_eq_true]; intro a ha
          rw [heRaw_eq] at ha
          exact decide_eq_true (canonRepNat_mem_lt hp_pos [] wRaw _ a ha)
        have hzy_all : ∀ zy ∈ zyList, ∃ z : Fin n → ZMod p,
            zy = (List.ofFn fun i : Fin n => (z i).val, (fH z).val) := by
          intro zy hzy
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hzy
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
          rw [List.mem_range] at hr
          obtain ⟨z, hz⟩ := hS_get ⟨r, hr⟩
          refine ⟨z, ?_⟩
          have hs_eq : hist.getD (t0 + r * L_jug) [] = S.getD r [] := by
            have hSlen : r < S.length := by
              simp only [S, List.length_map, List.length_range]; exact hr
            rw [List.getD_eq_getElem _ _ hSlen]
            simp only [S, List.getElem_map, List.getElem_range]
          rw [hs_eq, hz, hdec_post z]
        have hsamplesOk : allSamplesInRange p zyList = true := by
          rw [allSamplesInRange_eq]
          rw [List.all_eq_true]; intro zy hzy
          obtain ⟨z, rfl⟩ := hzy_all zy hzy
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          exact ⟨fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact ZMod.val_lt _,
            ZMod.val_lt _⟩
        have hentry_spec (j : ℕ) (hj : j < p - 1) :
            let tZ : ZMod p := ((j + 1 : ℕ) : ZMod p)
            (allLineEntry p wRaw eRaw zyList (j + 1)).1 = true ∧
            (allLineEntry p wRaw eRaw zyList (j + 1)).2 = (fH (bitPoint xVec + tZ • e)).val := by
          intro tZ
          have htZ_ne : tZ ≠ 0 := by
            intro h0
            have hdvd : p ∣ j + 1 := (ZMod.natCast_eq_zero_iff (j + 1) p).mp h0
            have hle : p ≤ j + 1 := Nat.le_of_dvd (by omega) hdvd
            omega
          let zt : Fin n → ZMod p := bitPoint xVec + tZ • e
          have hzt_rep : canonRep U0 (bitPoint xVec) zt = (true, e) := by
            have := canonRep_pointOfCoords hU0_rref (bitPoint xVec) z₀ hz₀_rep (fun _ => tZ) htZ_ne
            simpa [pointOfCoords_eq, U0, zt] using this
          have hzt_mem : BitString.equivFin m (postState zt) ∈ FibSet e :=
            Finset.mem_image.mpr ⟨zt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzt_rep⟩, rfl⟩
          obtain ⟨r, hr⟩ := hvis _ hzt_mem
          have htr : ts r ≤ gs.length := (hts_mono (Fin.le_last r)).trans hts_le
          have hSr : S.getD r.val [] = List.ofFn (postState zt) := by
            dsimp only [ts] at htr hr
            rw [List.getD_eq_getElem _ _ (by simp [S, r.isLt])]
            simp only [S, List.getElem_map, List.getElem_range, hist, DQPVerifier.decodeHistory_eq]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; omega),
              List.getElem_ofFn, hr, Equiv.symm_apply_apply]
          have hzPt_eq : vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw) =
              List.ofFn fun i : Fin n => (zt i).val := by
            have hlen : (vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw)).length = n := by
              rw [vecAddMod_length, hwRaw_len]
            apply List.ext_getElem (by simp [hlen])
            intro i hi _
            have hilt : i < n := hlen ▸ hi
            have hv : listToVec (N :=
              n) p (vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw)) ⟨i, hilt⟩ =
                zt ⟨i, hilt⟩ := by
              rw [listToVec_vecAddMod hp_pos hwRaw_len, listToVec_vecSmulMod hp_pos heRaw_len,
                hwRaw_vec, heRaw_vec]
            simp only [listToVec_apply, List.getD_eq_getElem _ _ hi] at hv
            have hlt_p : (vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw))[i]'hi < p := by
              simp only [vecAddMod_eq, List.getElem_map, List.getElem_range]
              exact modUnary_lt hp_pos
            rw [List.getElem_ofFn, ← hv, ZMod.val_natCast_of_lt hlt_p]
          have hmem_zy : (List.ofFn fun i : Fin n => (zt i).val, (fH zt).val) ∈ zyList := by
            rw [← hdec_post zt, ← hSr]
            exact List.mem_map.mpr ⟨S[r.val]'(by simp [S, r.isLt]), List.getElem_mem _, by
              rw [List.getD_eq_getElem _ _ (by simp [S, r.isLt])]⟩
          have hmem_hits : (List.ofFn fun i : Fin n => (zt i).val, (fH zt).val) ∈
              zyList.filter (fun zy => zy.1 == vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw)) :=
            List.mem_filter.mpr ⟨hmem_zy, by rw [hzPt_eq, beq_self_eq_true]⟩
          have hhits_pos : 1 ≤ (zyList.filter fun zy =>
              zy.1 == vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw)).length :=
            List.length_pos_of_mem hmem_hits
          refine ⟨by simp [allLineEntry_eq, hhits_pos], ?_⟩
          rw [allLineEntry_eq]; dsimp only
          rw [List.getD_eq_getElem _ _ hhits_pos]
          have hget_mem := List.mem_filter.mp (List.getElem_mem hhits_pos)
          obtain ⟨z', hz'eq⟩ := hzy_all _ hget_mem.1
          have h1eq : (zyList.filter fun zy =>
              zy.1 == vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw))[0].1 =
              List.ofFn fun i : Fin n => (zt i).val := by
            rw [← hzPt_eq]; exact beq_iff_eq.mp hget_mem.2
          have hz'z : z' = zt := funext fun i => by
            have hli : (List.ofFn fun k : Fin n => (z' k).val)[i.val]'(by simp) =
                (List.ofFn fun k : Fin n => (zt k).val)[i.val]'(by simp) := by
              have := congrArg (fun l : List ℕ => l.getD i.val 0)
                (by rw [← h1eq, hz'eq] : (List.ofFn fun k : Fin n => (z' k).val) =
                  List.ofFn fun k : Fin n => (zt k).val)
              rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)] at this
              exact this
            simp only [List.getElem_ofFn] at hli
            exact ZMod.val_injective p hli
          rw [hz'eq, hz'z]
        have hallEnt : (((List.range (p - 1)).map fun j =>
            allLineEntry p wRaw eRaw zyList (j + 1)).all (·.1)) = true := by
          rw [List.all_eq_true]; intro ent hent
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hent
          exact (hentry_spec j (List.mem_range.mp hj)).1
        have hsum_cast :
            (((((List.range (p - 1)).map fun j =>
                allLineEntry p wRaw eRaw zyList (j + 1)).map (·.2)).sum : ℕ) : ZMod p) =
            ∑ t ∈ Finset.univ.erase (0 : ZMod p), fH (bitPoint xVec + t • e) := by
          rw [List.map_map]
          have hfn : (List.range (p - 1)).map (fun j => (allLineEntry p wRaw eRaw zyList (j +
            1)).2) =
              List.ofFn fun j : Fin (p - 1) => (fH (bitPoint xVec + ((j.val +
                1 : ℕ) : ZMod p) • e)).val := by
            apply List.ext_getElem (by simp)
            intro j hj _
            simp only [List.length_map, List.length_range] at hj
            simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
            exact (hentry_spec j hj).2
          simp only [Function.comp_def]
          rw [hfn, List.sum_ofFn, Nat.cast_sum]
          simp_rw [ZMod.natCast_zmod_val]
          refine Finset.sum_bij (fun j _ => ((j.val + 1 : ℕ) : ZMod p))
            (fun j _ => Finset.mem_erase.mpr ⟨fun h0 => by
              have hdvd := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h0
              have := Nat.le_of_dvd (by omega) hdvd; omega, Finset.mem_univ _⟩)
            (fun j₁ _ j₂ _ h => Fin.ext (by
              have hv := congrArg ZMod.val h
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
              omega))
            (fun t ht => by
              have htne := (Finset.mem_erase.mp ht).1
              have htv_pos : 0 < t.val := Nat.pos_of_ne_zero fun h0 => htne (by
                rw [← ZMod.natCast_zmod_val t, h0, Nat.cast_zero])
              exact ⟨⟨t.val - 1, by have := t.val_lt; omega⟩, Finset.mem_univ _, by
                dsimp; rw [Nat.sub_add_cancel htv_pos, ZMod.natCast_zmod_val]⟩)
            (fun _ _ => rfl)
        have hval0_eq :
            modUnary (p - modUnary (((List.range (p - 1)).map fun j =>
              allLineEntry p wRaw eRaw zyList (j + 1)).map (·.2)).sum p) p = 1 := by
          set sumY := (((List.range (p - 1)).map fun j =>
            allLineEntry p wRaw eRaw zyList (j + 1)).map (·.2)).sum
          have hcast : ((modUnary (p - modUnary sumY p) p : ℕ) : ZMod p) = (1 : ZMod p) := by
            rw [modUnary_eq_mod hp_pos, ZMod.natCast_mod,
              Nat.cast_sub (modUnary_lt hp_pos).le, ZMod.natCast_self, zero_sub,
              modUnary_eq_mod hp_pos, ZMod.natCast_mod, hsum_cast]
            exact (neg_sum_line_eval_eq (by omega) P_mle hP_deg (bitPoint xVec) e).trans
              (by rw [show MvPolynomial.eval (bitPoint xVec) P_mle = fH (bitPoint xVec) from rfl,
                hP_at_x, ite_eq_left_of_eq_true _ _ (eq_true hxL)])
          have hval := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast_of_lt (modUnary_lt hp_pos), ZMod.val_one] at hval
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hflag0, heOk⟩, hsamplesOk⟩, hallEnt⟩, hval0_eq⟩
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
        have hpos := lt_of_le_of_ne (hiddenVariableHistoryProb_nonneg T m gs hψ₀_unit h)
          (Ne.symm hne)
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, (Finset.mem_filter.mp hh).2⟩)
      rw [← hdrop0, sum_hiddenVariableHistoryProb_checkpoint_event hM m gs hψ₀_unit ts hts_mono
        hts_le P_vis]
      have hδ0 : (0 : ℝ) ≤ 1 / (16 * (p : ℝ)) := by positivity
      have hδ1 : (1 / (16 * (p : ℝ))) ≤ 1 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
        rw [div_le_one (by positivity)]; linarith
      have hvis_ge := sum_checkpointProb_visit_all_ge hM m gs hψ₀_unit ts hts_mono hts_le
        BFibFin (FibSet e) (1 / (16 * (p : ℝ))) hδ0 hδ1
        (fun r => by
          refine isMatrixBlock_hvTrans hI m gs hψ₀_unit (by
            have h1 := hts_mono (Fin.le_last r.succ); have h2 := hts_mono (Fin.castSucc_le_succ r)
            omega) fun s hs => ?_
          have hs_lt : s < L_jug := by dsimp [ts] at hs; rw [Nat.succ_mul] at hs; omega
          have hge : gs[ts r.castSucc + s]'(by
              have hr1 : r.val + 1 ≤ R := r.isLt
              have hmul : (r.val + 1) * L_jug ≤ R * L_jug := Nat.mul_le_mul_right _ hr1
              rw [Nat.succ_mul] at hmul
              rw [hgs_len]; dsimp only [ts, Fin.val_castSucc]; omega) = jugStep[s]'hs_lt := by
            simp only [hgs_eq]
            rw [List.getElem_append_right (by rw [hlen_c]; dsimp only [ts]; omega)]
            convert getElem_repeatCircuit (R := R) (step := jugStep) r.isLt hs_lt using 2
            dsimp only [ts, Fin.val_castSucc, L_jug]; rw [hlen_c]; omega
          rw [hge]
          have hblk := isMatrixBlock_hashStep_of_invariant hHOS_ge hHcls (by omega)
            (by dsimp only [ancStart]; omega) (B := BFib)
            (fun t ht z => hBFib_inv t (by omega) z)
            (wellFormed_hadamardRound (by omega))
            (fun g hg => by
              rcases List.mem_append.mp hg with hg | hg
              · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
                have := List.mem_range.mp hj; rw [DQPGate.targetWire_hadamard]; omega
              · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
                have := List.mem_range.mp hj; rw [DQPGate.targetWire_hadamard]; omega)
            _ (List.getElem_mem hs_lt)
          intro i j hij; exact hblk i j (by simpa [BFibFin] using hij)) ?_
      · have hmass_eq :
            (∑ u ∈ BFibFin, ‖(stateAt m gs ψ₀ (ts 0)).ofLp ((BitString.equivFin m).symm u)‖ ^ 2) =
            ∑ u ∈ FibSet e, ‖initSt.ofLp ((BitString.equivFin m).symm u)‖ ^ 2 := by
          rw [show ts 0 = t0 by simp [ts], hst_t0]
          symm
          refine Finset.sum_subset (fun u hu => ?_) (fun u hu hnot => ?_)
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hne : initSt.ofLp (postState z) ≠ 0 := by
              rw [hinit_post z]; exact hinvN_ne
            exact (hBFib_supp _ hne).mpr hu
          · by_contra hnz
            have hne : initSt.ofLp ((BitString.equivFin m).symm u) ≠ 0 :=
              fun h0 => hnz (by simp [h0])
            have hmem := (hBFib_supp _ hne).mp
              (by simpa [BFibFin] using (Finset.mem_filter.mp hu).2)
            exact hnot (by simpa using hmem)
        rw [hmass_eq, mul_comm] at hvis_ge
        refine le_trans ?_ hvis_ge
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hcardR : ((FibSet e).card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcard_set
        have hdec := all_visit_miss_le hp_pos hb_lt
        have hR_eq : R = 16 * p * (b + 30) := allJuggleRounds_eq n
        have h1 : ((FibSet e).card : ℝ) * (1 - 1 / (16 * (p : ℝ))) ^ R ≤
            (p : ℝ) * (1 - 1 / (16 * (p : ℝ))) ^ (16 * p * (b + 30)) := by
          rw [hR_eq]
          exact mul_le_mul_of_nonneg_right hcardR (pow_nonneg (by linarith) _)
        linarith
      · intro r u huBF hsupp_u t htFib hut
        have hdiff_eq : ts r.succ - ts r.castSucc = L_jug := by
          dsimp [ts]; rw [Nat.succ_mul]; omega
        rw [hdiff_eq]
        have hst_r := hst_ckpt r.val (by omega)
        rw [show ts r.castSucc = t0 + r.val * L_jug from rfl] at hsupp_u ⊢
        rw [hst_r] at hsupp_u
        have hu_ne : initSt.ofLp ((BitString.equivFin m).symm u) ≠ 0 := fun h0 => by
          rw [h0, norm_zero, zero_pow two_ne_zero] at hsupp_u; exact lt_irrefl 0 hsupp_u
        have hu_fib : u ∈ FibSet e := by
          have := (hBFib_supp _ hu_ne).mp (by simpa [BFibFin] using (Finset.mem_filter.mp huBF).2)
          simpa using this
        obtain ⟨zu, hzu_mem, hzu_eq⟩ := Finset.mem_image.mp hu_fib
        obtain ⟨zt, hzt_mem, hzt_eq⟩ := Finset.mem_image.mp htFib
        have ⟨hk_lo, hk_hi⟩ := allHashK_bounds n
        have hsupp_card : (Finset.univ.filter fun s : Fin m → Bool =>
            BitString.equivFin m s ∈ BFib ∧
              (stateAt m gs ψ₀ (t0 + r.val * L_jug)).ofLp s ≠ 0).card ≤ p := by
          rw [hst_r]
          have hsub : (Finset.univ.filter fun s : Fin m → Bool =>
              BitString.equivFin m s ∈ BFib ∧ initSt.ofLp s ≠ 0) ⊆
              (FibSet e).image (BitString.equivFin m).symm := fun s hs => by
            obtain ⟨hsB, hsne⟩ := (Finset.mem_filter.mp hs).2
            exact Finset.mem_image.mpr ⟨BitString.equivFin m s, (hBFib_supp s hsne).mp hsB,
              Equiv.symm_apply_apply _ s⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_set)
        have hjug_ge := hvTrans_hashJuggleStep_pair_ge hM hI hHOS_ge hHcls hHtgt hHsem
          m 0 W (allHashK n) ancStart p (by omega)
          (by dsimp only [ancStart]; omega)
          hp_pos hk_lo hk_hi gs hψ₀_unit (fun s hs => by
            have hidx : t0 + r.val * L_jug + s < gs.length := by
              rw [hgs_len]; have : r.val * L_jug + L_jug ≤ R * L_jug := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ r.isLt
              have hs_lt : s < L_jug := hs
              omega
            refine ⟨hidx, ?_⟩
            simp only [hgs_eq]
            rw [List.getElem_append_right (by rw [hlen_c]; omega)]
            convert getElem_repeatCircuit (R := R) (step := jugStep) r.isLt hs using 2
            dsimp only [L_jug]; rw [hlen_c]; omega)
          BFib (fun t' ht' s => hBFib_inv t' (by omega) s)
          (by rw [hst_r]; exact hinit_zero_anc) (by convert hsupp_card)
          ((BitString.equivFin m).symm u) ((BitString.equivFin m).symm t)
          (fun h => hut ((BitString.equivFin m).symm.injective h))
          (by simpa [BFibFin] using (Finset.mem_filter.mp huBF).2)
          (by
            have hne : initSt.ofLp ((BitString.equivFin m).symm t) ≠ 0 := by
              rw [← hzt_eq, Equiv.symm_apply_apply, hinit_post zt]; exact hinvN_ne
            exact (hBFib_supp _ hne).mpr (by simpa using htFib))
          (fun i hi => by
            have hiu : W ≤ i.val := by omega
            by_cases hia : ancStart ≤ i.val
            · rw [← hzu_eq, ← hzt_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
                hinit_zero_anc (postState zu) (by rw [hinit_post]; exact hinvN_ne) i hia,
                hinit_zero_anc (postState zt) (by rw [hinit_post]; exact hinvN_ne) i hia]
            · have h1 := (Finset.mem_filter.mp huBF).2 i hiu (by omega)
              have hne : initSt.ofLp ((BitString.equivFin m).symm t) ≠ 0 := by
                rw [← hzt_eq, Equiv.symm_apply_apply, hinit_post zt]; exact hinvN_ne
              have h2 := ((hBFib_supp _ hne).mpr (by simpa using htFib)) i hiu (by omega)
              simp only [Equiv.apply_symm_apply] at h2
              rw [h1, h2])
          (by rw [hst_r]; exact hsupp_u)
          (Or.inl (by
            rw [hst_r, ← hzu_eq, ← hzt_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              hinit_post zu, hinit_post zt]))
        simpa using hjug_ge
    -- Sum `hper_fib` over all `e ∈ GoodE` (pairwise disjoint initial fibers).
    have hdisj : ∀ e₁ ∈ GoodE, ∀ e₂ ∈ GoodE, e₁ ≠ e₂ →
        Disjoint
          (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            h ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R)); omega⟩ ∈ FibSet e₁ ∧
            allAcceptFn outStart gen hashGen
              (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true)
          (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            h ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R)); omega⟩ ∈ FibSet e₂ ∧
            allAcceptFn outStart gen hashGen
              (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true) := by
      intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun h h1 h2 => hne ?_
      obtain ⟨z₁, hz₁, heq₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).2.1
      obtain ⟨z₂, hz₂, heq₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).2.1
      have hz_eq : z₁ = z₂ := hpost_inj ((BitString.equivFin m).injective (heq₁.trans heq₂.symm))
      subst hz_eq
      have hrep1 := (Finset.mem_filter.mp hz₁).2
      have hrep2 := (Finset.mem_filter.mp hz₂).2
      exact (Prod.mk.inj (hrep1.symm.trans hrep2)).2
    have hgood_mass : (9 / 10 : ℝ) ≤
        ∑ e ∈ GoodE, ∑ u ∈ FibSet e, ‖initSt.ofLp ((BitString.equivFin m).symm u)‖ ^ 2 := by
      have hterm (e : Fin n → ZMod p) :
          (∑ u ∈ FibSet e, ‖initSt.ofLp ((BitString.equivFin m).symm u)‖ ^ 2) =
            ∑ z ∈ FibZ e, (1 / (p : ℝ) ^ n) := by
        dsimp only [FibSet]
        rw [Finset.sum_image fun a _ b _ h => hpost_inj ((BitString.equivFin m).injective h)]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Equiv.symm_apply_apply, hinit_norm_sq z]
      simp_rw [hterm]
      have hfib_sum : (∑ e ∈ GoodE, ∑ z ∈ FibZ e, (1 / (p : ℝ) ^ n)) =
          ∑ z ∈ Finset.univ.filter (fun z : Fin n →
            ZMod p => (canonRep U0 (bitPoint xVec) z).1 = true),
            (1 / (p : ℝ) ^ n) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun z : Fin n →
            ZMod p => (canonRep U0 (bitPoint xVec) z).1 = true)
          (t := GoodE) (g := fun z => (canonRep U0 (bitPoint xVec) z).2)
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z,
            Prod.ext (Finset.mem_filter.mp hz).2 rfl⟩)]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext z; simp only [FibZ, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun ⟨h1, h2⟩ => Prod.ext h1 h2⟩
      rw [hfib_sum, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hcard_bad : (Finset.univ.filter fun z : Fin n → ZMod p =>
          (canonRep U0 (bitPoint xVec) z).1 = false).card = 1 := by
        simpa [U0] using card_canonRep_false_le hU0_rref (bitPoint xVec)
      have hcard_good : (Finset.univ.filter fun z : Fin n → ZMod p =>
          (canonRep U0 (bitPoint xVec) z).1 = true).card = p ^ n - 1 := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n → ZMod p)))
          (p := fun z => (canonRep U0 (bitPoint xVec) z).1 = true)
        have hnot : (Finset.univ.filter fun z : Fin n → ZMod p =>
            ¬ (canonRep U0 (bitPoint xVec) z).1 = true) =
            Finset.univ.filter fun z : Fin n → ZMod p =>
              (canonRep U0 (bitPoint xVec) z).1 = false := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases (canonRep U0 (bitPoint xVec) z).1 <;> simp
        rw [hnot, hcard_bad, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          ZMod.card] at hsum
        omega
      rw [hcard_good, Nat.cast_sub (Nat.pow_pos hp_pos), Nat.cast_pow, Nat.cast_one,
        sub_div, div_self (by positivity)]
      have hpn10 : (10 : ℝ) ≤ (p : ℝ) ^ n := by
        have h1 : 10 ≤ p ^ n := le_trans hp10 (Nat.le_self_pow hn0 p)
        exact_mod_cast h1
      have hinv : 1 / (p : ℝ) ^ n ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hpn10
      linarith
    rw [hacc_eq]
    calc (2 / 3 : ℝ) ≤ (999 / 1000 : ℝ) * (9 / 10 : ℝ) := by norm_num
      _ ≤ (999 / 1000 : ℝ) * ∑ e ∈ GoodE, ∑ u ∈ FibSet e,
            ‖initSt.ofLp ((BitString.equivFin m).symm u)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hgood_mass (by norm_num)
      _ = ∑ e ∈ GoodE, (999 / 1000 : ℝ) * ∑ u ∈ FibSet e,
            ‖initSt.ofLp ((BitString.equivFin m).symm u)‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ e ∈ GoodE, ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
              h ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R)); omega⟩ ∈ FibSet e ∧
              allAcceptFn outStart gen hashGen
                (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
            hiddenVariableHistoryProb T m gs ψ₀ h := Finset.sum_le_sum hper_fib
      _ = ∑ h ∈ GoodE.biUnion (fun e => Finset.univ.filter fun h : Fin (gs.length + 1) →
              Fin (2 ^ m) =>
              h ⟨t0, by have := hts_mono (Fin.zero_le (Fin.last R)); omega⟩ ∈ FibSet e ∧
              allAcceptFn outStart gen hashGen
                (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
            hiddenVariableHistoryProb T m gs ψ₀ h := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
              allAcceptFn outStart gen hashGen
                (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true),
            hiddenVariableHistoryProb T m gs ψ₀ h :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => by
            obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hh
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩)
            fun h _ _ => hiddenVariableHistoryProb_nonneg T m gs hψ₀_unit h
      _ = _ := by rw [Finset.sum_filter]
  · -- Soundness (`x ∉ L`, `n ≥ 1`): NO positive-probability history accepts (`acceptProb = 0`).
    intro hxL
    rw [hacc_eq]
    have hzero : ∀ h : Fin (gs.length + 1) → Fin (2 ^ m),
        (if allAcceptFn outStart gen hashGen
            (x, DQPVerifier.decodeHistory m (gs.length + 1) h) then
          hiddenVariableHistoryProb T m gs ψ₀ h
        else 0) = 0 := by
      intro h
      by_cases hacc : allAcceptFn outStart gen hashGen
          (x, DQPVerifier.decodeHistory m (gs.length + 1) h) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
        by_contra hnz
        have hpos : 0 < hiddenVariableHistoryProb T m gs ψ₀ h :=
          lt_of_le_of_ne (hiddenVariableHistoryProb_nonneg T m gs hψ₀_unit h) (Ne.symm hnz)
        rw [allAcceptFn_eq] at hacc; dsimp only at hacc
        simp only [show x.length ≠ 0 from hn0, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hacc
        obtain ⟨⟨⟨⟨_, _⟩, _⟩, hallEnt⟩, hvalEq⟩ := hacc
        set hist := DQPVerifier.decodeHistory m (gs.length + 1) h
        set S := (List.range (R + 1)).map fun r => hist.getD (t0 + r * L_jug) []
        set eRaw := unpackRawUnaryList p b n (((S.getD 0 []).drop (OS + 1)).take (n * b))
        set zyList := S.map (decodeSampleZY p b n)
        have heRaw_len : eRaw.length = n := length_unpackRawUnaryList p b n _
        have hzy_honest : ∀ zy ∈ zyList, ∃ z : Fin n → ZMod p,
            zy = (List.ofFn fun i : Fin n => (z i).val, (fH z).val) := by
          intro zy hzy
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hzy
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
          rw [List.mem_range] at hr
          have htr : ts ⟨r, hr⟩ ≤ gs.length := (hts_mono (Fin.le_last ⟨r, hr⟩)).trans hts_le
          have hsuppr := hvHistoryProb_pos_mem_supp hM m gs hψ₀_unit h hpos ⟨ts ⟨r, hr⟩, by omega⟩
          rw [hst_ckpt r (Nat.lt_succ_iff.mp hr), hinit_apply] at hsuppr
          have hex : ∃ z, postState z = (BitString.equivFin m).symm (h ⟨ts ⟨r, hr⟩, by omega⟩) := by
            by_contra h0; simp [h0] at hsuppr
          obtain ⟨z, hz⟩ := hex
          refine ⟨z, ?_⟩
          have hs_eq : hist.getD (t0 + r * L_jug) [] = List.ofFn (postState z) := by
            dsimp only [hist]; rw [DQPVerifier.decodeHistory_eq]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn, ← hz]
          rw [hs_eq, hdec_post z]
        have hentry_val (j : ℕ) (hj : j < p - 1) :
            (allLineEntry p wRaw eRaw zyList (j + 1)).2 =
              (fH (bitPoint xVec + ((j + 1 : ℕ) : ZMod p) • listToVec (N := n) p eRaw)).val := by
          have hok : (allLineEntry p wRaw eRaw zyList (j + 1)).1 = true := by
            rw [List.all_eq_true] at hallEnt
            exact hallEnt _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
          have hhits_pos : 1 ≤ (zyList.filter fun zy =>
              zy.1 == vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw)).length := by
            simpa [allLineEntry_eq] using hok
          rw [allLineEntry_eq]; dsimp only
          rw [List.getD_eq_getElem _ _ hhits_pos]
          have hget_mem := List.mem_filter.mp (List.getElem_mem hhits_pos)
          obtain ⟨z', hz'eq⟩ := hzy_honest _ hget_mem.1
          have hz'_eq : z' = bitPoint xVec + ((j + 1 : ℕ) : ZMod p) • listToVec (N :=
            n) p eRaw := by
            have h1eq : (List.ofFn fun i : Fin n => (z' i).val) =
                vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw) := by
              have hfst : ((zyList.filter fun zy =>
                  zy.1 == vecAddMod p wRaw (vecSmulMod p (j + 1) eRaw))[0]'hhits_pos).1 =
                  List.ofFn fun i : Fin n => (z' i).val := congrArg Prod.fst hz'eq
              rw [← hfst]; exact beq_iff_eq.mp hget_mem.2
            have hv := congrArg (listToVec (N := n) p) h1eq
            rw [listToVec_vecAddMod hp_pos hwRaw_len, listToVec_vecSmulMod hp_pos heRaw_len,
              hwRaw_vec] at hv
            have hzv : listToVec (N := n) p (List.ofFn fun i : Fin n => (z' i).val) = z' := by
              funext i; simp only [listToVec_apply]
              rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn,
                ZMod.natCast_zmod_val]
            rwa [hzv] at hv
          rw [hz'eq, hz'_eq]
        have hsum_cast :
            (((((List.range (p - 1)).map fun j =>
                allLineEntry p wRaw eRaw zyList (j + 1)).map (·.2)).sum : ℕ) : ZMod p) =
            ∑ t ∈ Finset.univ.erase (0 : ZMod p),
              fH (bitPoint xVec + t • listToVec (N := n) p eRaw) := by
          rw [List.map_map]
          have hfn : (List.range (p - 1)).map (fun j => (allLineEntry p wRaw eRaw zyList (j +
            1)).2) =
              List.ofFn fun j : Fin (p - 1) =>
                (fH (bitPoint xVec + ((j.val + 1 : ℕ) : ZMod p) • listToVec (N :=
                  n) p eRaw)).val := by
            apply List.ext_getElem (by simp)
            intro j hj _
            simp only [List.length_map, List.length_range] at hj
            simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
            exact hentry_val j hj
          simp only [Function.comp_def]
          rw [hfn, List.sum_ofFn, Nat.cast_sum]
          simp_rw [ZMod.natCast_zmod_val]
          refine Finset.sum_bij (fun j _ => ((j.val + 1 : ℕ) : ZMod p))
            (fun j _ => Finset.mem_erase.mpr ⟨fun h0 => by
              have hdvd := (ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h0
              have := Nat.le_of_dvd (by omega) hdvd; omega, Finset.mem_univ _⟩)
            (fun j₁ _ j₂ _ h => Fin.ext (by
              have hv := congrArg ZMod.val h
              rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
              omega))
            (fun t ht => by
              have htne := (Finset.mem_erase.mp ht).1
              have htv_pos : 0 < t.val := Nat.pos_of_ne_zero fun h0 => htne (by
                rw [← ZMod.natCast_zmod_val t, h0, Nat.cast_zero])
              exact ⟨⟨t.val - 1, by have := t.val_lt; omega⟩, Finset.mem_univ _, by
                dsimp; rw [Nat.sub_add_cancel htv_pos, ZMod.natCast_zmod_val]⟩)
            (fun _ _ => rfl)
        set sumY := (((List.range (p - 1)).map fun j =>
          allLineEntry p wRaw eRaw zyList (j + 1)).map (·.2)).sum
        have hcast : ((modUnary (p - modUnary sumY p) p : ℕ) : ZMod p) = (0 : ZMod p) := by
          rw [modUnary_eq_mod hp_pos, ZMod.natCast_mod,
            Nat.cast_sub (modUnary_lt hp_pos).le, ZMod.natCast_self, zero_sub,
            modUnary_eq_mod hp_pos, ZMod.natCast_mod, hsum_cast]
          exact (neg_sum_line_eval_eq (by omega) P_mle hP_deg (bitPoint xVec) _).trans
            (by rw [show MvPolynomial.eval (bitPoint xVec) P_mle = fH (bitPoint xVec) from rfl,
              hP_at_x, ite_eq_right_of_eq_false _ _ (eq_false hxL)])
        rw [hvalEq, Nat.cast_one] at hcast
        have : (1 : ZMod p).val = (0 : ZMod p).val := congrArg ZMod.val hcast
        rw [ZMod.val_one, ZMod.val_zero] at this
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hacc)]
    rw [Finset.sum_eq_zero fun h _ => hzero h]
    norm_num

end Papers.arxiv_2403_02543
