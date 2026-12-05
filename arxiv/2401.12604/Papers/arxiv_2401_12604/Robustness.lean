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

public import Papers.arxiv_2401_12604.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Closeness and Robustness of the Pecking Order

This module formalizes Definition `def:polynomially close` and Theorem
`thm:polynomial-robustness` from *On Pigeonhole Principles and Ramsey in TFNP*
(arXiv:2401.12604, Section 2): if `a(n)` and `b(n)` are monotone, polynomially bounded
parameter functions that are polynomially close, then `a-PPP^{dt} = b-PPP^{dt}`.

## Main definitions

* `PolynomiallyClose`: two parameter functions `a, b : ℕ → ℕ` satisfy `b(n) ≤ a(p(n))` and
  `a(n) ≤ b(p(n))` for some polynomial `p`.
* `pigeonTightCopyReduction`: depth-1 parallel-copying reduction from
  `t-Pigeon^{(t-1)*2^n + 1}_{2^n}` to `t-Pigeon^{(t-1)*2^m + 1}_{2^m}` for `n ≤ m`.

## Main results

* `polynomiallyClose_symm`: symmetry of polynomial closeness.
* `isDepthBounded_pigeonTightCopyReduction`: depth-1 bound for `pigeonTightCopyReduction`.
* `tPPPdt_eq_of_polynomiallyClose`: Theorem `thm:polynomial-robustness`.
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib

/-- Definition `def:polynomially close`: `b` is polynomially close to `a` if there exists a
polynomial `p(n) = C * n^d + C` such that `b(n) ≤ a(p(n))` and `a(n) ≤ b(p(n))` for all `n`. -/
@[expose] def PolynomiallyClose (a b : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ n, b n ≤ a (C * n ^ d + C) ∧ a n ≤ b (C * n ^ d + C)

theorem polynomiallyClose_symm {a b : ℕ → ℕ} (h : PolynomiallyClose a b) :
    PolynomiallyClose b a := by
  obtain ⟨C, d, hCd⟩ := h
  exact ⟨C, d, fun n => ⟨(hCd n).2, (hCd n).1⟩⟩

/-- Tight parallel-copying reduction from `t-Pigeon^{(t-1)*2^n + 1}_{2^n}` to
`t-Pigeon^{(t-1)*2^m + 1}_{2^m}` whenever `n ≤ m` and `2 ≤ t`.
Copy `0` maps all `(t-1)*2^n + 1` pigeons into hole-block `0`; copies `1 .. 2^(m-n) - 1` map the
first `(t-1)*2^n` pigeons into hole-blocks `1 .. 2^(m-n) - 1`. Depth is `≤ 1`. -/
def pigeonTightCopyReduction {t n m : ℕ} (ht : 2 ≤ t) (hnm : n ≤ m) :
    DTReduction
      (pigeonRel t ((t - 1) * 2 ^ n + 1) (2 ^ n) (Nat.two_pow_pos n))
      (pigeonRel t ((t - 1) * 2 ^ m + 1) (2 ^ m) (Nat.two_pow_pos m)) where
  f idx :=
    let M := (t - 1) * 2 ^ n + 1
    let B := (t - 1) * 2 ^ n
    let pair := finProdFinEquiv.symm idx
    let p' : Fin ((t - 1) * 2 ^ m + 1) := pair.1
    let bit : Fin (bitWidth (2 ^ m)) := pair.2
    if hn : n = 0 then
      let blk : ℕ := if p'.val < M then 0 else (p'.val - M) / B + 1
      .leaf (blk.testBit bit.val)
    else
      let blk : ℕ := if p'.val < M then 0 else (p'.val - M) / B + 1
      let src : ℕ := if p'.val < M then p'.val else (p'.val - M) % B
      if hbit : bit.val < n then
        have hsrc : src < M := by
          dsimp only [src, M, B]
          split_ifs with hp
          · exact hp
          · have hBpos : 0 < (t - 1) * 2 ^ n := Nat.mul_pos (by omega) (Nat.two_pow_pos n)
            exact (Nat.mod_lt _ hBpos).trans (Nat.lt_succ_self _)
        have hbitW : bit.val < bitWidth (2 ^ n) := by
          have := bitWidth_two_pow n; omega
        .node (finProdFinEquiv (⟨src, hsrc⟩, ⟨bit.val, hbitW⟩)) (.leaf false) (.leaf true)
      else
        .leaf (blk.testBit (bit.val - n))
  g S' :=
    let M := (t - 1) * 2 ^ n + 1
    let B := (t - 1) * 2 ^ n
    have hBpos : 0 < B := Nat.mul_pos (by omega) (Nat.two_pow_pos n)
    .leaf (S'.image fun p' =>
      if hp : p'.val < M then ⟨p'.val, hp⟩
      else ⟨(p'.val - M) % B, (Nat.mod_lt _ hBpos).trans (Nat.lt_succ_self _)⟩)
  correct x S' hS' := by
    classical
    let M := (t - 1) * 2 ^ n + 1
    let B := (t - 1) * 2 ^ n
    have hBpos : 0 < B := Nat.mul_pos (by omega) (Nat.two_pow_pos n)
    have hKpos : 0 < 2 ^ (m - n) := Nat.two_pow_pos (m - n)
    have hpow_mul : 2 ^ m = 2 ^ n * 2 ^ (m - n) := by
      rw [← pow_add, Nat.add_sub_of_le hnm]
    let blkOf : Fin ((t - 1) * 2 ^ m + 1) → ℕ :=
      fun p' => if p'.val < M then 0 else (p'.val - M) / B + 1
    let srcOf : Fin ((t - 1) * 2 ^ m + 1) → Fin M := fun p' =>
      if hp : p'.val < M then ⟨p'.val, hp⟩
      else ⟨(p'.val - M) % B, (Nat.mod_lt _ hBpos).trans (Nat.lt_succ_self _)⟩
    have hblk_lt : ∀ p', blkOf p' < 2 ^ (m - n) := by
      intro p'
      dsimp only [blkOf]
      split_ifs with hp
      · exact hKpos
      · have hlt : p'.val - M < (2 ^ (m - n) - 1) * B := by
          have hp_lt := p'.isLt
          have h1 : (t - 1) * 2 ^ m + 1 = M + (2 ^ (m - n) - 1) * B := by
            have hK1 : 1 ≤ 2 ^ (m - n) := hKpos
            have h2 : (t - 1) * 2 ^ m = B * 2 ^ (m - n) := by
              dsimp only [B]; rw [hpow_mul]; ring
            have h3 : B + (2 ^ (m - n) - 1) * B = B * 2 ^ (m - n) := by
              calc B + (2 ^ (m - n) - 1) * B = (1 + (2 ^ (m - n) - 1)) * B := by ring
                _ = 2 ^ (m - n) * B := by rw [Nat.add_sub_cancel' hK1]
                _ = B * 2 ^ (m - n) := by ring
            dsimp only [M]; omega
          omega
        have hdiv : (p'.val - M) / B < 2 ^ (m - n) - 1 :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ (m - n) - 1) B ▸ hlt)
        omega
    let h := decodeMap (Nat.two_pow_pos n) x
    have hdecode_eq : ∀ p' : Fin ((t - 1) * 2 ^ m + 1),
        (decodeMap (Nat.two_pow_pos m) (fun idx => (
          let pair := finProdFinEquiv.symm idx
          let p' := pair.1
          let bit := pair.2
          if hn : n = 0 then
            .leaf ((if p'.val < M then 0 else (p'.val - M) / B + 1).testBit bit.val)
          else
            let blk : ℕ := if p'.val < M then 0 else (p'.val - M) / B + 1
            let src : ℕ := if p'.val < M then p'.val else (p'.val - M) % B
            if hbit : bit.val < n then
              have hsrc : src < M := by
                dsimp only [src, M, B]
                split_ifs with hp
                · exact hp
                · exact (Nat.mod_lt _ hBpos).trans (Nat.lt_succ_self _)
              have hbitW : bit.val < bitWidth (2 ^ n) := by have := bitWidth_two_pow n; omega
              DecisionTree.node (finProdFinEquiv (⟨src, hsrc⟩, ⟨bit.val, hbitW⟩))
                (.leaf false) (.leaf true)
            else
              .leaf (blk.testBit (bit.val - n))).eval x) p').val =
          (h (srcOf p')).val + blkOf p' * 2 ^ n := by
      intro p'
      have hval_lt : (h (srcOf p')).val + blkOf p' * 2 ^ n < 2 ^ m := by
        have h1 := (h (srcOf p')).isLt
        have h2 := hblk_lt p'
        have h3 : (blkOf p' + 1) * 2 ^ n ≤ 2 ^ (m - n) * 2 ^ n :=
          Nat.mul_le_mul_right _ h2
        rw [hpow_mul, Nat.mul_comm (2 ^ n)]
        nlinarith
      have hval_lt_bw : (h (srcOf p')).val + blkOf p' * 2 ^ n < 2 ^ bitWidth (2 ^ m) :=
        lt_of_lt_of_le hval_lt (le_two_pow_bitWidth _)
      have hbits : (fun b : Fin (bitWidth (2 ^ m)) => (
          if hn : n = 0 then
            .leaf ((if p'.val < M then 0 else (p'.val - M) / B + 1).testBit b.val)
          else
            let blk : ℕ := if p'.val < M then 0 else (p'.val - M) / B + 1
            let src : ℕ := if p'.val < M then p'.val else (p'.val - M) % B
            if hbit : b.val < n then
              have hsrc : src < M := by
                dsimp only [src, M, B]
                split_ifs with hp
                · exact hp
                · exact (Nat.mod_lt _ hBpos).trans (Nat.lt_succ_self _)
              have hbitW : b.val < bitWidth (2 ^ n) := by have := bitWidth_two_pow n; omega
              DecisionTree.node (finProdFinEquiv (⟨src, hsrc⟩, ⟨b.val, hbitW⟩))
                (.leaf false) (.leaf true)
            else
              .leaf (blk.testBit (b.val - n))).eval x) =
          encodeNat (bitWidth (2 ^ m)) ((h (srcOf p')).val + blkOf p' * 2 ^ n) := by
        funext b
        rw [encodeNat_apply]
        by_cases hn : n = 0
        · subst hn
          have h0 : (h (srcOf p')).val = 0 := by have := (h (srcOf p')).isLt; omega
          simp [blkOf]
        · simp only [hn, ↓reduceDIte]
          have hbw_n : bitWidth (2 ^ n) = n := by have := bitWidth_two_pow n; omega
          have hshift : ((h (srcOf p')).val + blkOf p' * 2 ^ n).testBit b.val =
              if b.val < n then (h (srcOf p')).val.testBit b.val
              else (blkOf p').testBit (b.val - n) :=
            testBit_add_mul_two_pow_of_lt (h (srcOf p')).isLt b.val
          rw [hshift]
          by_cases hbit : b.val < n
          · simp only [hbit, ↓reduceDIte, ↓reduceIte, DecisionTree.eval_node]
            have hdn : (h (srcOf p')).val =
                decodeNat (fun b' : Fin (bitWidth (2 ^ n)) =>
                  x (finProdFinEquiv (srcOf p', b'))) := by
              unfold h
              rw [decodeMap_apply, decodeFin_eq_dite]
              have hlt : decodeNat (fun b' : Fin (bitWidth (2 ^ n)) =>
                  x (finProdFinEquiv (srcOf p', b'))) < 2 ^ n := by
                calc decodeNat (fun b' : Fin (bitWidth (2 ^ n)) =>
                      x (finProdFinEquiv (srcOf p', b')))
                    < 2 ^ bitWidth (2 ^ n) := decodeNat_lt_two_pow _
                  _ = 2 ^ n := by rw [hbw_n]
              simp [hlt]
            rw [hdn]
            have hsrc_eq : (⟨if p'.val < M then p'.val else (p'.val - M) % B, by
                split_ifs with hp
                · exact hp
                · exact (Nat.mod_lt _ hBpos).trans (Nat.lt_succ_self _)⟩ : Fin M) = srcOf p' := by
              dsimp only [srcOf]; split_ifs <;> rfl
            have hres := testBit_decodeNat (fun b' : Fin (bitWidth (2 ^ n)) =>
              x (finProdFinEquiv (srcOf p', b'))) ⟨b.val, by omega⟩
            rw [hres]
            cases hx : x (finProdFinEquiv (srcOf p', ⟨b.val, by omega⟩)) <;>
              simp [hsrc_eq, hx]
          · simp [hbit, blkOf]
      rw [decodeMap_apply, decodeFin_eq_dite]
      dsimp only
      simp only [Equiv.symm_apply_apply]
      have hdn_eq : decodeNat (fun b : Fin (bitWidth (2 ^ m)) => (
          if hn : n = 0 then
            .leaf ((if p'.val < M then 0 else (p'.val - M) / B + 1).testBit b.val)
          else
            let blk : ℕ := if p'.val < M then 0 else (p'.val - M) / B + 1
            let src : ℕ := if p'.val < M then p'.val else (p'.val - M) % B
            if hbit : b.val < n then
              have hsrc : src < M := by
                dsimp only [src, M, B]
                split_ifs with hp
                · exact hp
                · exact (Nat.mod_lt _ hBpos).trans (Nat.lt_succ_self _)
              have hbitW : b.val < bitWidth (2 ^ n) := by have := bitWidth_two_pow n; omega
              DecisionTree.node (finProdFinEquiv (⟨src, hsrc⟩, ⟨b.val, hbitW⟩))
                (.leaf false) (.leaf true)
            else
              .leaf (blk.testBit (b.val - n))).eval x) =
          (h (srcOf p')).val + blkOf p' * 2 ^ n := by
        rw [hbits, decodeNat_encodeNat hval_lt_bw]
      have hdn_lt : decodeNat (fun b : Fin (bitWidth (2 ^ m)) => (
          if hn : n = 0 then
            .leaf ((if p'.val < M then 0 else (p'.val - M) / B + 1).testBit b.val)
          else
            let blk : ℕ := if p'.val < M then 0 else (p'.val - M) / B + 1
            let src : ℕ := if p'.val < M then p'.val else (p'.val - M) % B
            if hbit : b.val < n then
              have hsrc : src < M := by
                dsimp only [src, M, B]
                split_ifs with hp
                · exact hp
                · exact (Nat.mod_lt _ hBpos).trans (Nat.lt_succ_self _)
              have hbitW : b.val < bitWidth (2 ^ n) := by have := bitWidth_two_pow n; omega
              DecisionTree.node (finProdFinEquiv (⟨src, hsrc⟩, ⟨b.val, hbitW⟩))
                (.leaf false) (.leaf true)
            else
              .leaf (blk.testBit (b.val - n))).eval x) < 2 ^ m := by
        rw [hdn_eq]; exact hval_lt
      simp only [hdn_lt, ↓reduceDIte]
      exact hdn_eq
    obtain ⟨hS'card, y', hy'⟩ := hS'
    have hblk_same : ∀ p' ∈ S', blkOf p' = y'.val / 2 ^ n ∧
        (h (srcOf p')).val = y'.val % 2 ^ n := by
      intro p' hp'
      have heq := congrArg Fin.val (hy' p' hp')
      rw [hdecode_eq p'] at heq
      have hlt := (h (srcOf p')).isLt
      have hdiv : ((h (srcOf p')).val + blkOf p' * 2 ^ n) / 2 ^ n = blkOf p' := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt, zero_add]
      have hmod : ((h (srcOf p')).val + blkOf p' * 2 ^ n) % 2 ^ n = (h (srcOf p')).val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      exact ⟨by rw [← heq, hdiv], by rw [← heq, hmod]⟩
    have hinj : Set.InjOn srcOf (S' : Set (Fin ((t - 1) * 2 ^ m + 1))) := by
      intro p₁ hp₁ p₂ hp₂ hsrc_eq
      have hb1 := (hblk_same p₁ hp₁).1
      have hb2 := (hblk_same p₂ hp₂).1
      have hbeq : (if p₁.val < M then 0 else (p₁.val - M) / B + 1) =
          (if p₂.val < M then 0 else (p₂.val - M) / B + 1) := hb1.trans hb2.symm
      dsimp only [srcOf] at hsrc_eq
      by_cases h1 : p₁.val < M <;> by_cases h2 : p₂.val < M
      · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hsrc_eq
        ext; exact hsrc_eq
      · simp only [h1, h2, ↓reduceIte] at hbeq
        exact absurd hbeq.symm (Nat.succ_ne_zero _)
      · simp only [h1, h2, ↓reduceIte] at hbeq
        exact absurd hbeq (Nat.succ_ne_zero _)
      · simp only [h1, h2, ↓reduceIte] at hbeq
        simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hsrc_eq
        have hdiv : (p₁.val - M) / B = (p₂.val - M) / B := by omega
        have e1 := Nat.div_add_mod (p₁.val - M) B
        have e2 := Nat.div_add_mod (p₂.val - M) B
        have hmul : B * ((p₁.val - M) / B) = B * ((p₂.val - M) / B) := congrArg (B * ·) hdiv
        ext; omega
    refine ⟨?_, ⟨y'.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩, ?_⟩
    · simp only [DecisionTree.eval_leaf]
      rw [Finset.card_image_of_injOn hinj, hS'card]
    · intro p hp
      simp only [DecisionTree.eval_leaf, Finset.mem_image] at hp
      obtain ⟨p', hp'S', rfl⟩ := hp
      ext
      exact (hblk_same p' hp'S').2

theorem isDepthBounded_pigeonTightCopyReduction {t n m : ℕ} (ht : 2 ≤ t) (hnm : n ≤ m) :
    (pigeonTightCopyReduction ht hnm).IsDepthBounded 1 := by
  refine ⟨fun idx => ?_, fun _ => by simp [pigeonTightCopyReduction]⟩
  dsimp only [pigeonTightCopyReduction]
  split_ifs <;> simp

/-- **Theorem `thm:polynomial-robustness`** (`t-PPP^{dt}`): if `a` and `b` are monotone,
polynomially bounded functions with `a(n), b(n) ≥ 2` that are polynomially close, then
`a-PPP^{dt} = b-PPP^{dt}`. -/
theorem tPPPdt_eq_of_polynomiallyClose {a b : ℕ → ℕ}
    (ha : ∀ n, 2 ≤ a n) (hb : ∀ n, 2 ≤ b n)
    (ha_mono : Monotone a) (hb_mono : Monotone b)
    (ha_poly : ∃ C c : ℕ, ∀ n, a n ≤ C * n ^ c + C)
    (hb_poly : ∃ C c : ℕ, ∀ n, b n ≤ C * n ^ c + C)
    (hclose : PolynomiallyClose a b) :
    tPPPdt a ha = tPPPdt b hb := by
  suffices hsub : ∀ {u v : ℕ → ℕ} (hu : ∀ n, 2 ≤ u n) (hv : ∀ n, 2 ≤ v n)
      (hu_mono : Monotone u)
      (hu_poly : ∃ C c : ℕ, ∀ n, u n ≤ C * n ^ c + C)
      (huv : ∃ C d : ℕ, ∀ n, v n ≤ u (C * n ^ d + C)),
      tPPPdt v hv ⊆ tPPPdt u hu by
    obtain ⟨C, d, hCd⟩ := hclose
    exact Set.Subset.antisymm
      (hsub hb ha hb_mono hb_poly ⟨C, d, fun n => (hCd n).2⟩)
      (hsub ha hb ha_mono ha_poly ⟨C, d, fun n => (hCd n).1⟩)
  intro u v hu hv hu_mono hu_poly huv R hR
  obtain ⟨C₀, d₀, hle⟩ := huv
  obtain ⟨Cu, cu, hup⟩ := hu_poly
  let q : ℕ → ℕ := fun n => C₀ * n ^ d₀ + C₀ + n
  have hqn : ∀ n, n ≤ q n := fun n => by dsimp [q]; omega
  have hvq : ∀ n, v n ≤ u (q n) := fun n => (hle n).trans (hu_mono (by dsimp [q]; omega))
  have hred : PolyLogRed (tightPigeonFamily v hv) (tightPigeonFamily u hu) := by
    let c : ℕ → ℕ := fun n => u (q n)
    have hc : ∀ n, 2 ≤ c n := fun n => hu (q n)
    have hq_poly : ∃ A a : ℕ, ∀ n, q n ≤ A * n ^ a + A := by
      refine ⟨2 * C₀ + 1, d₀ + 1, fun n => ?_⟩
      dsimp only [q]
      by_cases hn : n = 0
      · subst hn
        have h0 : 0 ^ d₀ ≤ 1 := by cases d₀ <;> simp
        simp only [zero_pow (Nat.succ_ne_zero d₀), mul_zero, zero_add, add_zero]
        nlinarith
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hp1 : n ^ d₀ ≤ n ^ (d₀ + 1) := Nat.pow_le_pow_right hn1 (Nat.le_succ d₀)
        have hp2 : n ≤ n ^ (d₀ + 1) := le_self_pow₀ hn1 (Nat.succ_ne_zero d₀)
        nlinarith
    have hc_poly : ∃ K k : ℕ, ∀ n, c n ≤ K * n ^ k + K := by
      obtain ⟨A, a, hAq⟩ := hq_poly
      obtain ⟨K, k, hK⟩ := poly_comp_bound A a Cu cu
      refine ⟨K * 2 ^ k + K, k, fun n => ?_⟩
      dsimp only [c]
      have h1 : u (q n) ≤ Cu * (q n) ^ cu + Cu := hup (q n)
      have h2 : q n ≤ A * (n + 1) ^ a + A := by
        have := hAq n
        have hp := Nat.pow_le_pow_left (Nat.le_succ n) a
        nlinarith
      have h3 := (hK (n + 1) (Nat.succ_pos n)).1
      have h4 : Cu * (q n) ^ cu + Cu ≤ Cu * (A * (n + 1) ^ a + A) ^ cu + Cu := by
        have := Nat.pow_le_pow_left h2 cu; nlinarith
      have h5 : (n + 1) ^ k ≤ 2 ^ k * n ^ k + 2 ^ k := by
        by_cases hn : n = 0
        · subst hn; have := Nat.one_le_two_pow (n := k); simp; omega
        · have hn2 : n + 1 ≤ 2 * n := by omega
          have hpow := Nat.pow_le_pow_left hn2 k
          rw [Nat.mul_pow] at hpow
          exact hpow.trans (Nat.le_add_right _ _)
      calc u (q n) ≤ Cu * (q n) ^ cu + Cu := h1
        _ ≤ Cu * (A * (n + 1) ^ a + A) ^ cu + Cu := h4
        _ ≤ K * (n + 1) ^ k + K := h3
        _ ≤ K * (2 ^ k * n ^ k + 2 ^ k) + K := by nlinarith
        _ = (K * 2 ^ k) * n ^ k + (K * 2 ^ k + K) := by ring
        _ ≤ (K * 2 ^ k + K) * n ^ k + (K * 2 ^ k + K) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
    have hstep1 : PolyLogRed (tightPigeonFamily v hv) (tightPigeonFamily c hc) :=
      tightPigeonFamily_polyLogRed_of_le hv hc hvq hc_poly
    have hstep2 : PolyLogRed (tightPigeonFamily c hc) (tightPigeonFamily u hu) := by
      obtain ⟨A, a, hAq⟩ := hq_poly
      obtain ⟨K₀, k₀, hK₀⟩ := poly_comp_bound (A + 1) (a + 1) (Cu + 2) (cu + 1)
      let Mbound := (K₀ + Cu + 10) * 2 ^ (k₀ + 1) + (K₀ + Cu + 10)
      refine ⟨Mbound, k₀ + 1, fun n => ⟨q n, ?_, ?_, ?_⟩⟩
      · have hL : n ≤ logSize ((tightPigeonFamily c hc).inputLen n) := le_logSize_tightPigeon hc n
        have hL1 : 1 ≤ logSize ((tightPigeonFamily c hc).inputLen n) := one_le_logSize _
        have hup_q := logSize_tightPigeon_le hup (q n)
        have hqn_le : q n + 1 ≤ (A + 1) * (n + 1) ^ (a + 1) + (A + 1) := by
          have hqnA := hAq n
          have hp : n ^ a ≤ (n + 1) ^ (a + 1) :=
            (Nat.pow_le_pow_left (Nat.le_succ n) a).trans
              (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ a))
          have hmul : A * n ^ a ≤ A * (n + 1) ^ (a + 1) := Nat.mul_le_mul_left A hp
          have h1p : 1 ≤ (n + 1) ^ (a + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
          nlinarith
        have h1 : (Cu + 2) * (q n + 1) ^ (cu + 1) + (Cu + 6) ≤
            (Cu + 2) * ((A + 1) * (n + 1) ^ (a + 1) + (A + 1)) ^ (cu + 1) + (Cu + 2) + 4 := by
          have := Nat.pow_le_pow_left hqn_le (cu + 1); nlinarith
        have h2 := (hK₀ (n + 1) (Nat.succ_pos n)).1
        have hn2L : n + 1 ≤ 2 * logSize ((tightPigeonFamily c hc).inputLen n) := by omega
        have hpow : (n + 1) ^ k₀ ≤
            2 ^ k₀ * (logSize ((tightPigeonFamily c hc).inputLen n)) ^ k₀ := by
          calc (n + 1) ^ k₀ ≤ (2 * logSize ((tightPigeonFamily c hc).inputLen n)) ^ k₀ :=
                Nat.pow_le_pow_left hn2L _
            _ = 2 ^ k₀ * (logSize ((tightPigeonFamily c hc).inputLen n)) ^ k₀ := Nat.mul_pow _ _ _
        have hpow2 : (logSize ((tightPigeonFamily c hc).inputLen n)) ^ k₀ ≤
            (logSize ((tightPigeonFamily c hc).inputLen n)) ^ (k₀ + 1) :=
          Nat.pow_le_pow_right hL1 (Nat.le_succ k₀)
        have h2k : 2 ^ k₀ ≤ 2 ^ (k₀ + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k₀)
        calc logSize ((tightPigeonFamily u hu).inputLen (q n))
            ≤ (Cu + 2) * (q n + 1) ^ (cu + 1) + (Cu + 6) := hup_q
          _ ≤ (Cu + 2) * ((A + 1) * (n + 1) ^ (a + 1) + (A + 1)) ^ (cu + 1) + (Cu + 2) + 4 := h1
          _ ≤ K₀ * (n + 1) ^ k₀ + K₀ + 4 := by omega
          _ ≤ K₀ * (2 ^ k₀ * (logSize ((tightPigeonFamily c hc).inputLen n)) ^ k₀) + K₀ + 4 := by
              nlinarith
          _ ≤ Mbound * (logSize ((tightPigeonFamily c hc).inputLen n)) ^ (k₀ + 1) + Mbound := by
              have hM1 : K₀ * 2 ^ k₀ ≤ Mbound := by
                dsimp only [Mbound]
                have : K₀ * 2 ^ k₀ ≤ (K₀ + Cu + 10) * 2 ^ (k₀ + 1) :=
                  Nat.mul_le_mul (by omega) h2k
                omega
              have hM2 : K₀ + 4 ≤ Mbound := by dsimp only [Mbound]; omega
              have hterm : K₀ * (2 ^ k₀ * (logSize ((tightPigeonFamily c hc).inputLen n)) ^ k₀) ≤
                  Mbound * (logSize ((tightPigeonFamily c hc).inputLen n)) ^ (k₀ + 1) := by
                rw [← mul_assoc]
                exact Nat.mul_le_mul hM1 hpow2
              omega
      · exact pigeonTightCopyReduction (hc n) (hqn n)
      · have hdb := isDepthBounded_pigeonTightCopyReduction (hc n) (hqn n)
        have hM1 : 1 ≤ Mbound := by dsimp only [Mbound]; omega
        exact ⟨fun j => (hdb.1 j).trans (by omega), fun o => (hdb.2 o).trans (by omega)⟩
    exact polyLogRed_trans hstep1 hstep2
  exact polyLogRed_trans hR hred

end Papers.arxiv_2401_12604
