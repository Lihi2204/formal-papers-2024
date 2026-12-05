module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.IteratedPigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight Unary Long Choice (`T-UPLC`) and `PAP^{dt}`-Completeness

This module completes Section 6.2 of *On Pigeonhole Principles and Ramsey in TFNP*
(arXiv:2401.12604): the `PAP^{dt}`-completeness of `T-UPLC` (Lemma `lem: tuplc pap`,
`main.tex:1684`).

## Main results

* `PAPdt_subset_TUPLCdt`: `PAP^{dt} ⊆ T-UPLC^{dt}` (`T-UPLC` is `PAP^{dt}`-hard).
* `tuplcFamily_mem_PAPdt`: `tuplcFamily ∈ PAP^{dt}`.
* `TUPLCdt_eq_PAPdt`: Lemma `lem: tuplc pap` (`T-UPLC^{dt} = PAP^{dt}`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib

/-- `PAP^{dt}`-hardness of `tuplcFamily`: `tightPigeonFamily (max 2 ·) ≤_m tuplcFamily`. -/
theorem PAPdt_subset_TUPLCdt : PAPdt ⊆ TUPLCdt := by
  intro R hR
  refine polyLogRed_trans hR ?_
  refine ⟨100, 3, fun m => ?_⟩
  let ℓ : ℕ := Nat.clog 2 (m + 2) + 2
  let n : ℕ := 2 ^ ℓ
  have hℓ_ge : 3 ≤ ℓ := by
    have h1 : 1 ≤ Nat.clog 2 (m + 2) := Nat.clog_pos (by omega) (by omega)
    omega
  have hn_ge : 4 * (m + 2) ≤ n := by
    dsimp only [n, ℓ]
    rw [pow_add]
    have hclog := Nat.le_pow_clog (by omega : 1 < 2) (m + 2)
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4]; nlinarith
  have hn_le : n ≤ 8 * (m + 2) := by
    dsimp only [n, ℓ]
    rw [pow_add]
    have hpos : 1 ≤ Nat.clog 2 (m + 2) := Nat.clog_pos (by omega) (by omega)
    have hlt : 2 ^ (Nat.clog 2 (m + 2) - 1) < m + 2 :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have h2 : 2 ^ Nat.clog 2 (m + 2) = 2 * 2 ^ (Nat.clog 2 (m + 2) - 1) := by
      conv_lhs => rw [show Nat.clog 2 (m + 2) = (Nat.clog 2 (m + 2) - 1) + 1 by omega]
      rw [pow_succ']
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4]; omega
  have hℓ_le_half : ℓ ≤ n / 2 := by
    have hgen : ∀ k, k + 3 ≤ 2 ^ (k + 2) := by
      intro k; induction k with
      | zero => decide
      | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']; omega
    have h1 := hgen (ℓ - 3)
    rw [show ℓ - 3 + 3 = ℓ by omega, show ℓ - 3 + 2 = ℓ - 1 by omega] at h1
    have h2 : n = 2 * 2 ^ (ℓ - 1) := by
      have hsub : (ℓ - 1) + 1 = ℓ := by omega
      calc n = 2 ^ ((ℓ - 1) + 1) := by dsimp only [n]; rw [hsub]
        _ = 2 * 2 ^ (ℓ - 1) := by rw [pow_succ']
    omega
  have hm_le_sub : m ≤ n - ℓ := by omega
  have hmax_le : max 2 m ≤ n + 1 := by omega
  have hsub_pos : 1 ≤ n - ℓ := by omega
  have hM_eq : (max 2 m - 1) * 2 ^ m + 1 + (n + 1 - max 2 m) * 2 ^ m = n * 2 ^ m + 1 := by
    have h1 : (max 2 m - 1) + (n + 1 - max 2 m) = n := by omega
    calc (max 2 m - 1) * 2 ^ m + 1 + (n + 1 - max 2 m) * 2 ^ m
        = ((max 2 m - 1) + (n + 1 - max 2 m)) * 2 ^ m + 1 := by ring
      _ = n * 2 ^ m + 1 := by rw [h1]
  have hM_eq2 : ((n + 1) - 1) * 2 ^ (n - ℓ) + 1 = 2 ^ n + 1 := by
    simp only [Nat.add_sub_cancel]
    have hpow : 2 ^ ℓ * 2 ^ (n - ℓ) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    simpa [n] using hpow
  let r1 : DTReduction
      (pigeonRel (max 2 m) ((max 2 m - 1) * 2 ^ m + 1) (2 ^ m) (Nat.two_pow_pos m))
      (pigeonRel (n + 1) (n * 2 ^ m + 1) (2 ^ m) (Nat.two_pow_pos m)) :=
    (pigeonPaddingReduction hmax_le (Nat.two_pow_pos m)).comp
      (pigeonRelCast hM_eq (Nat.two_pow_pos m))
  let r2 : DTReduction
      (pigeonRel (n + 1) (n * 2 ^ m + 1) (2 ^ m) (Nat.two_pow_pos m))
      (pigeonRel (n + 1) (2 ^ n + 1) (2 ^ (n - ℓ)) (Nat.two_pow_pos (n - ℓ))) :=
    (pigeonTightCopyReduction (t := n + 1) (by omega) hm_le_sub).comp
      (pigeonRelCast hM_eq2 (Nat.two_pow_pos (n - ℓ)))
  have hbw_sub : bitWidth (2 ^ (n - ℓ)) = n - ℓ := by rw [bitWidth_two_pow]; omega
  let r3 : DTReduction
      (pigeonRel (n + 1) (2 ^ n + 1) (2 ^ (n - ℓ)) (Nat.two_pow_pos (n - ℓ)))
      (tuplcRel ℓ) :=
    { f := fun idx =>
        let pair := finProdFinEquiv.symm idx
        let u : Fin (2 ^ n + 1) := pair.1
        let b : Fin n := pair.2
        if hb : b.val < n - ℓ then
          .node (finProdFinEquiv (u, ⟨b.val, by rw [hbw_sub]; exact hb⟩)) (.leaf false) (.leaf true)
        else
          .leaf false
      g := fun a => .leaf (Finset.univ.image a)
      correct := fun x a ⟨hainj, hatri⟩ => by
        have hScard : (Finset.univ.image a).card = n + 1 := by
          rw [Finset.card_image_of_injective _ hainj, Finset.card_univ, Fintype.card_fin]
        let y := decodeMap (Nat.two_pow_pos (n - ℓ)) x (a ⟨0, Nat.succ_pos n⟩)
        refine ⟨by simpa [DecisionTree.eval_leaf] using hScard, y, fun p hp => ?_⟩
        simp only [DecisionTree.eval_leaf, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨k, rfl⟩ := hp
        unfold y
        rw [decodeMap_apply, decodeMap_apply, decodeFin_eq_dite, decodeFin_eq_dite]
        have hbits : (fun b : Fin (bitWidth (2 ^ (n - ℓ))) => x (finProdFinEquiv (a k, b))) =
            (fun b : Fin (bitWidth (2 ^ (n - ℓ))) =>
              x (finProdFinEquiv (a ⟨0, Nat.succ_pos n⟩, b))) := by
          funext b
          have hb_lt : b.val < n - ℓ := b.isLt.trans_eq hbw_sub
          have htri := hatri ℓ le_rfl k ⟨0, Nat.succ_pos n⟩
            (by rw [Nat.sub_self]; exact Nat.zero_le _) (by rw [Nat.sub_self])
            ⟨b.val, by omega⟩ hb_lt
          rw [decodeCircuit_apply, decodeCircuit_apply] at htri
          simp only [Equiv.symm_apply_apply, hb_lt, ↓reduceDIte] at htri
          have hbeq : (⟨b.val, b.isLt⟩ : Fin (bitWidth (2 ^ (n - ℓ)))) = b := Fin.ext rfl
          rw [hbeq] at htri
          dsimp only [DecisionTree.eval] at htri
          cases hx1 : x (finProdFinEquiv (a k, b)) <;>
            cases hx2 : x (finProdFinEquiv (a ⟨0, Nat.succ_pos n⟩, b)) <;> simp_all
        rw [hbits] }
  refine ⟨ℓ, ?_, (r1.comp r2).comp r3, ?_⟩
  · have hL_ge : m ≤ logSize ((tightPigeonFamily (fun k => max 2 k)
        (fun _ => le_max_left 2 _)).inputLen m) :=
      le_logSize_tightPigeon _ m
    have hL1 := one_le_logSize ((tightPigeonFamily (fun k => max 2 k)
      (fun _ => le_max_left 2 _)).inputLen m)
    rw [tuplcFamily_inputLen]
    have h1 : (2 ^ n + 1) * n ≤ 2 ^ (2 * n + 2) := by
      have hn2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      have h2n : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
        have := Nat.one_le_two_pow (n := n); rw [pow_succ']; omega
      calc (2 ^ n + 1) * n ≤ 2 ^ (n + 1) * 2 ^ n := Nat.mul_le_mul h2n hn2
        _ = 2 ^ (2 * n + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 * n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hup : logSize ((2 ^ n + 1) * n) ≤ 2 * n + 4 :=
      (logSize_mono h1).trans (logSize_two_pow_le (2 * n + 2))
    have hcube : logSize ((tightPigeonFamily (fun k => max 2 k)
          (fun _ => le_max_left 2 _)).inputLen m) ≤
        (logSize ((tightPigeonFamily (fun k => max 2 k)
          (fun _ => le_max_left 2 _)).inputLen m)) ^ 3 := by
      calc logSize _ = logSize _ * 1 * 1 := by ring
        _ ≤ logSize _ * logSize _ * logSize _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hL1) hL1
        _ = (logSize _) ^ 3 := by ring
    nlinarith
  · have hr1 : r1.IsDepthBounded 2 := by
      have h := DTReduction.isDepthBounded_comp
        (isDepthBounded_pigeonPaddingReduction hmax_le (Nat.two_pow_pos m))
        (isDepthBounded_pigeonRelCast hM_eq (Nat.two_pow_pos m))
      simpa using h
    have hr2 : r2.IsDepthBounded 2 := by
      have h := DTReduction.isDepthBounded_comp
        (isDepthBounded_pigeonTightCopyReduction (t := n + 1) (by omega) hm_le_sub)
        (isDepthBounded_pigeonRelCast hM_eq2 (Nat.two_pow_pos (n - ℓ)))
      simpa using h
    have hr3 : r3.IsDepthBounded 1 := by
      refine ⟨fun idx => ?_, fun _ => by simp [r3]⟩
      dsimp only [r3]; split_ifs <;> simp
    have h12 := DTReduction.isDepthBounded_comp hr1 hr2
    have h123 := DTReduction.isDepthBounded_comp h12 hr3
    exact ⟨fun j => (h123.1 j).trans (by omega), fun o => (h123.2 o).trans (by omega)⟩

/-- `T-UPLC^{dt} ⊆ PAP^{dt}` (`tuplcFamily ∈ PAPdt`): use the first `2^ℓ - ℓ` bits as a
`(2^ℓ + 1)-Pigeon^{2^(2^ℓ) + 1}_{2^(2^ℓ - ℓ)}` instance, copy up to `m = 2^ℓ + 1` in `PAP`, and
solve the tiny `ℓ`-bit `T-UPLC` subinstance on the `(2^ℓ + 1)`-collision by brute force. -/
theorem tuplcFamily_mem_PAPdt : tuplcFamily ∈ PAPdt := by
  classical
  refine ⟨100, 3, fun ℓ => ?_⟩
  let n : ℕ := 2 ^ ℓ
  have hℓ_le_n : ℓ ≤ n := Nat.lt_two_pow_self.le
  by_cases hℓ2 : 2 ≤ ℓ
  · have hn_ge : 4 ≤ n := by
      have : 2 ^ 2 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ2
      simpa [n] using this
    have hsub_pos : 1 ≤ n - ℓ := by
      have hgen : ∀ k, k + 2 < 2 ^ (k + 2) := by
        intro k; induction k with
        | zero => decide
        | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']; omega
      have := hgen (ℓ - 2)
      rw [show ℓ - 2 + 2 = ℓ by omega] at this
      omega
    have hbw_sub : bitWidth (2 ^ (n - ℓ)) = n - ℓ := by rw [bitWidth_two_pow]; omega
    have hM_eq : ((n + 1) - 1) * 2 ^ (n - ℓ) + 1 = 2 ^ n + 1 := by
      simp only [Nat.add_sub_cancel]
      have hpow : 2 ^ ℓ * 2 ^ (n - ℓ) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hℓ_le_n]
      simpa [n] using hpow
    let r1 : DTReduction (tuplcRel ℓ)
        (pigeonRel (n + 1) (2 ^ n + 1) (2 ^ (n - ℓ)) (Nat.two_pow_pos (n - ℓ))) :=
      { f := fun idx =>
          let pair := finProdFinEquiv.symm idx
          let u : Fin (2 ^ n + 1) := pair.1
          let bit : Fin (bitWidth (2 ^ (n - ℓ))) := pair.2
          .node (finProdFinEquiv (u, ⟨bit.val, by have := bit.isLt; omega⟩))
            (.leaf false) (.leaf true)
        g := fun U =>
          if hU : U.card = n + 1 then
            let queries : List (Fin ((2 ^ n + 1) * n)) :=
              (U.sort (· ≤ ·)).flatMap fun u =>
                (List.finRange ℓ).map fun r => finProdFinEquiv (u, ⟨n - ℓ + r.val, by omega⟩)
            dtQueryList (fun vals =>
              let P_rem : Fin (2 ^ n + 1) → Fin ℓ → Bool := fun u r =>
                vals (finProdFinEquiv (u, ⟨n - ℓ + r.val, by omega⟩))
              Classical.choose
                (exists_isTightLowerTriangular le_rfl U P_rem (by dsimp only [n] at hU; omega)))
              queries (fun _ => false)
          else
            .leaf (fun i => ⟨i.val, lt_of_lt_of_le i.isLt (by
              have := Nat.lt_two_pow_self (n := 2 ^ ℓ); omega)⟩)
        correct := fun x U ⟨hUcard, y, hy⟩ => by
          simp only [hUcard, ↓reduceDIte]
          rw [eval_dtQueryList]
          let queries : List (Fin ((2 ^ n + 1) * n)) :=
            (U.sort (· ≤ ·)).flatMap fun u =>
              (List.finRange ℓ).map fun r => finProdFinEquiv (u, ⟨n - ℓ + r.val, by omega⟩)
          let vals := fun j => if j ∈ queries then x j else false
          have hvals_eq : ∀ u ∈ U, ∀ r : Fin ℓ,
              vals (finProdFinEquiv (u, ⟨n - ℓ + r.val, by omega⟩)) =
                decodeCircuit x u ⟨n - ℓ + r.val, by omega⟩ := by
            intro u hu r
            have hmem : finProdFinEquiv (u, ⟨n - ℓ + r.val, by omega⟩) ∈ queries := by
              simp only [queries, List.mem_flatMap, List.mem_map]
              exact ⟨u, (Finset.mem_sort (r := (· ≤ ·))).mpr hu, r, List.mem_finRange r, rfl⟩
            simp [vals, hmem, decodeCircuit_apply]
          let P_rem : Fin (2 ^ n + 1) → Fin ℓ → Bool := fun u r =>
            vals (finProdFinEquiv (u, ⟨n - ℓ + r.val, by omega⟩))
          let a := Classical.choose
            (exists_isTightLowerTriangular le_rfl U P_rem (by dsimp only [n] at hUcard; omega))
          obtain ⟨haU, hainj, hatri⟩ :=
            Classical.choose_spec
              (exists_isTightLowerTriangular le_rfl U P_rem (by dsimp only [n] at hUcard; omega))
          have hU_first : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ b : Fin n, b.val < n - ℓ →
              decodeCircuit x u₁ b = decodeCircuit x u₂ b := by
            intro u₁ hu₁ u₂ hu₂ b hb
            have heq : (decodeMap (Nat.two_pow_pos (n - ℓ))
                (fun idx => (DecisionTree.node (finProdFinEquiv ((finProdFinEquiv.symm idx).1,
                  ⟨(finProdFinEquiv.symm idx).2.val,
                    by have := (finProdFinEquiv.symm idx).2.isLt; omega⟩))
                  (.leaf false) (.leaf true)).eval x) u₁).val =
                (decodeMap (Nat.two_pow_pos (n - ℓ))
                (fun idx => (DecisionTree.node (finProdFinEquiv ((finProdFinEquiv.symm idx).1,
                  ⟨(finProdFinEquiv.symm idx).2.val,
                    by have := (finProdFinEquiv.symm idx).2.isLt; omega⟩))
                  (.leaf false) (.leaf true)).eval x) u₂).val :=
              congrArg Fin.val ((hy u₁ hu₁).trans (hy u₂ hu₂).symm)
            have hdn : ∀ u : Fin (2 ^ n + 1),
                (decodeMap (Nat.two_pow_pos (n - ℓ))
                  (fun idx => (DecisionTree.node (finProdFinEquiv ((finProdFinEquiv.symm idx).1,
                    ⟨(finProdFinEquiv.symm idx).2.val,
                      by have := (finProdFinEquiv.symm idx).2.isLt; omega⟩))
                    (.leaf false) (.leaf true)).eval x) u).val =
                  decodeNat (fun b' : Fin (n - ℓ) =>
                    x (finProdFinEquiv (u, ⟨b'.val, by omega⟩))) := by
              intro u
              rw [decodeMap_apply, decodeFin_eq_dite]
              have hbits : (fun b' : Fin (bitWidth (2 ^ (n - ℓ))) =>
                  (DecisionTree.node (finProdFinEquiv
                    ((finProdFinEquiv.symm (finProdFinEquiv (u, b'))).1,
                    ⟨(finProdFinEquiv.symm (finProdFinEquiv (u, b'))).2.val,
                      by have := (finProdFinEquiv.symm (finProdFinEquiv (u, b'))).2.isLt; omega⟩))
                    (.leaf false) (.leaf true)).eval x) =
                  fun b' : Fin (bitWidth (2 ^ (n - ℓ))) =>
                    x (finProdFinEquiv (u, ⟨b'.val, by have := b'.isLt; omega⟩)) := by
                funext b'; simp [DecisionTree.eval]
              rw [hbits]
              have hlt : decodeNat (fun b' : Fin (bitWidth (2 ^ (n - ℓ))) =>
                  x (finProdFinEquiv (u, ⟨b'.val, by have := b'.isLt; omega⟩))) < 2 ^ (n - ℓ) :=
                (decodeNat_lt_two_pow _).trans_eq (by rw [hbw_sub])
              simp only [hlt, ↓reduceDIte]
              rw [decodeNat_eq_sum]
              refine Finset.sum_bij
                (fun b' _ => (⟨b'.val, b'.isLt.trans_eq hbw_sub⟩ : Fin (n - ℓ)))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n - ℓ)) h))
                (fun b' _ =>
                  ⟨⟨b'.val, b'.isLt.trans_eq hbw_sub.symm⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun _ _ => rfl)
            rw [hdn u₁, hdn u₂] at heq
            have e1 := testBit_decodeNat (fun b' : Fin (n - ℓ) =>
              x (finProdFinEquiv (u₁, ⟨b'.val, by omega⟩))) ⟨b.val, hb⟩
            have e2 := testBit_decodeNat (fun b' : Fin (n - ℓ) =>
              x (finProdFinEquiv (u₂, ⟨b'.val, by omega⟩))) ⟨b.val, hb⟩
            rw [heq] at e1
            have hbe : (⟨b.val, by omega⟩ : Fin n) = b := Fin.ext rfl
            rw [decodeCircuit_apply, decodeCircuit_apply]
            rw [← hbe]; exact e1.symm.trans e2
          refine ⟨hainj, fun i hi k₁ k₂ hk₁ hk₂ b hbm => ?_⟩
          by_cases hbf : b.val < n - ℓ
          · exact hU_first (a k₁) (haU k₁) (a k₂) (haU k₂) b hbf
          · let r : Fin ℓ := ⟨b.val - (n - ℓ), by omega⟩
            have htri := hatri i hi k₁ k₂ hk₁ hk₂ r (by dsimp [r]; omega)
            have h1 := hvals_eq (a k₁) (haU k₁) r
            have h2 := hvals_eq (a k₂) (haU k₂) r
            have hbe : (⟨n - ℓ + r.val, by omega⟩ : Fin n) = b := Fin.ext (by dsimp [r]; omega)
            rw [← hbe, ← h1, ← h2]
            exact htri }
    have hmax_n1 : max 2 (n + 1) = n + 1 := max_eq_right (by omega)
    let r2 : DTReduction
        (pigeonRel (n + 1) (2 ^ n + 1) (2 ^ (n - ℓ)) (Nat.two_pow_pos (n - ℓ)))
        (pigeonRel (n + 1) ((n + 1 - 1) * 2 ^ (n + 1) + 1) (2 ^ (n + 1))
          (Nat.two_pow_pos (n + 1))) :=
      (pigeonRelCast hM_eq.symm (Nat.two_pow_pos (n - ℓ))).comp
        (pigeonTightCopyReduction (t := n + 1) (by omega) (by omega : n - ℓ ≤ n + 1))
    simp only [tightPigeonFamily_inputLen, tuplcFamily_inputLen]
    refine ⟨n + 1, ?_, ?_⟩
    · have hL_ge : n ≤ logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ) := by
        have h1 : 2 ^ n ≤ (2 ^ n + 1) * n :=
          le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_right _ (by omega))
        calc n = Nat.clog 2 (2 ^ n) := (Nat.clog_pow 2 n (by omega)).symm
          _ ≤ Nat.clog 2 ((2 ^ n + 1) * n + 2) := Nat.clog_mono_right 2 (by omega)
      have hL1 := one_le_logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)
      have hup := logSize_tightPigeon_le (t := fun k => max 2 k) (C := 2) (c := 1)
        (fun k => by simp; omega) (n + 1)
      have hcube : (n + 1 + 1) ^ 2 ≤ 9 * (logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 3 := by
        have hn3L : n + 1 + 1 ≤ 3 * logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ) := by omega
        calc (n + 1 + 1) ^ 2 ≤ (3 * logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 2 :=
              Nat.pow_le_pow_left hn3L 2
          _ = 9 * (logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 2 := by ring
          _ ≤ 9 * (logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 3 := by
              apply Nat.mul_le_mul_left
              exact Nat.pow_le_pow_right hL1 (by omega)
      have hup' : logSize (((max 2 (n + 1) - 1) * 2 ^ (n + 1) + 1) * bitWidth (2 ^ (n + 1))) ≤
          4 * (n + 1 + 1) ^ 2 + 8 := by simpa using hup
      omega
    · have hcast : ∀ {k₁ k₂ : ℕ} (_hk : k₁ = k₂)
          (r : DTReduction (tuplcRel ℓ)
            (pigeonRel k₁ ((k₁ - 1) * 2 ^ (n + 1) + 1) (2 ^ (n + 1)) (Nat.two_pow_pos (n + 1)))),
          r.IsDepthBounded (100 * (logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 3 + 100) →
          ∃ r' : DTReduction (tuplcRel ℓ)
            (pigeonRel k₂ ((k₂ - 1) * 2 ^ (n + 1) + 1) (2 ^ (n + 1)) (Nat.two_pow_pos (n + 1))),
            r'.IsDepthBounded (100 * (logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 3 + 100) := by
        rintro k _ rfl r hr; exact ⟨r, hr⟩
      refine hcast hmax_n1.symm (r1.comp r2) ?_
      have hL_ge : n ≤ logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ) := by
        have h1 : 2 ^ n ≤ (2 ^ n + 1) * n :=
          le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_right _ (by omega))
        calc n = Nat.clog 2 (2 ^ n) := (Nat.clog_pow 2 n (by omega)).symm
          _ ≤ Nat.clog 2 ((2 ^ n + 1) * n + 2) := Nat.clog_mono_right 2 (by omega)
      have hL1 := one_le_logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)
      have hr1 : r1.IsDepthBounded ((n + 1) * ℓ + 1) := by
        refine ⟨fun _ => by change 1 ≤ _; omega, fun U => ?_⟩
        dsimp only [r1]
        by_cases hU : U.card = n + 1
        · simp only [hU, ↓reduceDIte]
          rw [depth_dtQueryList, List.length_flatMap]
          have hsum_le : List.sum (List.map (fun u =>
              ((List.finRange ℓ).map fun r =>
                finProdFinEquiv (u, (⟨n - ℓ + r.val, by omega⟩ : Fin n))).length)
              (U.sort (· ≤ ·))) ≤ (U.sort (· ≤ ·)).length * ℓ := by
            induction (U.sort (· ≤ ·)) with
            | nil => simp
            | cons u us ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have hlen1 : ((List.finRange ℓ).map fun r =>
                  finProdFinEquiv (u, (⟨n - ℓ + r.val, by omega⟩ : Fin n))).length = ℓ := by
                simp
              rw [hlen1]
              have : (us.length + 1) * ℓ = ℓ + us.length * ℓ := by ring
              omega
          rw [Finset.length_sort, hU] at hsum_le
          omega
        · simp only [hU, ↓reduceDIte]; exact Nat.zero_le _
      have hr2 : r2.IsDepthBounded 2 := by
        have h1 := isDepthBounded_pigeonRelCast (t := n + 1) hM_eq.symm (Nat.two_pow_pos (n - ℓ))
        have h2 := isDepthBounded_pigeonTightCopyReduction (t := n + 1) (by omega)
          (by omega : n - ℓ ≤ n + 1)
        simpa using DTReduction.isDepthBounded_comp h1 h2
      have hcomp := DTReduction.isDepthBounded_comp hr1 hr2
      have hcube : (n + 1) * ℓ ≤ 4 * (logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 3 := by
        have h1 : n + 1 ≤ 2 * logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ) := by omega
        have h2 : ℓ ≤ logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ) := le_trans hℓ_le_n hL_ge
        calc (n + 1) * ℓ ≤
          (2 * logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) * logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ) :=
              Nat.mul_le_mul h1 h2
          _ = 2 * ((logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 2 * 1) := by ring
          _ ≤ 2 * ((logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 2 *
                logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hL1)
          _ ≤ 4 * (logSize ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) ^ 3 := by ring_nf; omega
      exact ⟨fun j => (hcomp.1 j).trans (by nlinarith), fun o => (hcomp.2 o).trans (by nlinarith)⟩
  · simp only [tightPigeonFamily_inputLen, tuplcFamily_inputLen]
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [bitWidth_two_pow, logSize_eq_clog]
      have hc : Nat.clog 2 ((max 2 0 - 1) * 2 ^ 0 + 1 * max 1 0 + 2) ≤ 3 := by decide
      have hc' : Nat.clog 2 (((max 2 0 - 1) * 2 ^ 0 + 1) * max 1 0 + 2) ≤ 3 := by decide
      omega
    · exact
      { f := fun _ => .leaf false
        g := fun _ =>
          dtQueryList (fun vals => Classical.choose (isTotal_tuplcRel ℓ vals))
            (List.finRange ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ)) (fun _ => false)
        correct := fun x _ _ => by
          rw [eval_dtQueryList]
          have heq : (fun j : Fin ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ) =>
              if j ∈ List.finRange ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ) then x j else false) = x := by
            funext j; simp [List.mem_finRange]
          rw [heq]
          exact Classical.choose_spec (isTotal_tuplcRel ℓ x) }
    · refine ⟨fun _ => Nat.zero_le _, fun _ => ?_⟩
      rw [depth_dtQueryList, List.length_finRange]
      have hle : (2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ ≤ 10 := by
        rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> decide
      omega

/-- **Lemma `lem: tuplc pap`** (`main.tex:1684`): `T-UPLC` is `PAP^{dt}`-complete
(`TUPLC^{dt} = PAP^{dt}`). -/
theorem TUPLCdt_eq_PAPdt : TUPLCdt = PAPdt :=
  Set.Subset.antisymm (fun _ hR => polyLogRed_trans hR tuplcFamily_mem_PAPdt) PAPdt_subset_TUPLCdt

end Papers.arxiv_2401_12604
