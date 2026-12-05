module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.AvgHardnessPart1
public import Papers.arxiv_2409_12744.IOAmplification
import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Average-Case Hardness of `rK^poly` (Part 2: Polytime Gadgets for `Lemma \ref{l:LP-OWF-cond}`)

This module provides the typo witness for `eq:contradic-cond` and the polynomial-time
computability infrastructure for `Lemma \ref{l:LP-OWF-cond}` (`sec_avghardness.tex:14-112`):

* `lp_typo_witness`: witnesses the literal direction typo `≤ n^b / k` vs `> n^b / k` in
  `eq:contradic-cond` (`sec_avghardness.tex:86-88`).
* `lpF`, `lpF_poly`, `lpSeedLenA`, `lpEvalA`, `lpSeedLenA_poly`, `lpEvalA_take`, `lpEvalA_poly`:
  explicit polytime candidate one-way function `f` and search inverter `A` for
  `Lemma \ref{l:LP-OWF-cond}`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Kolmogorov Cslib.Probability Cslib.BitString
  Turing.MultiTapeTM
open scoped BigOperators

/-- **Typo witness for `eq:contradic-cond` (`sec_avghardness.tex:86-88`)**:
the displayed contradiction assumption `∑ 2^{-rK^t(x)} · 1_{A fails} ≤ n^b / k` cannot be used
as a lower bound `n^b / k ≤ ∑ ...`; its negation `n^b / k < ∑ ...` (which fails on the all-zero
indicator) is what `sec_avghardness.tex:103` applies. -/
theorem lp_typo_witness (n b k : ℕ) (_hb : 0 < b) (_hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ (E : List Bool → Bool) (f : List Bool → ℝ),
      (∀ x, 0 ≤ f x) ∧
      (∑ x : BitString n, (if E (List.ofFn x) then f (List.ofFn x) else 0) ≤
        ((n ^ b : ℕ) : ℝ) / (k : ℝ)) ∧
      ¬ (((n ^ b : ℕ) : ℝ) / (k : ℝ) <
        ∑ x : BitString n, (if E (List.ofFn x) then f (List.ofFn x) else 0)) := by
  refine ⟨fun _ => false, fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, not_lt]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity

theorem lp_left_le_pair (a b : ℕ) : a ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · calc a ≤ b := h.le
      _ ≤ b * b := Nat.le_mul_self b
      _ ≤ b * b + a := Nat.le_add_right _ _
  · calc a ≤ a * a := Nat.le_mul_self a
      _ ≤ a * a + a := Nat.le_add_right _ _
      _ ≤ a * a + a + b := Nat.le_add_right _ _

theorem lp_right_le_pair (a b : ℕ) : b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · calc b ≤ b * b := Nat.le_mul_self b
      _ ≤ b * b + a := Nat.le_add_right _ _
  · exact Nat.le_add_left b (a * a + a)

private lemma poly_pair_unary {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun x => Nat.pair (f x) (g x)) input encUnary := by
  have hraw : ComputableInPolyTime
      (fun x => if f x < g x then g x * g x + f x else f x * f x + f x + g x)
      input encUnary := by
    fun_prop
  convert hraw using 1
  funext x
  simp [Nat.pair]

private lemma binaryValue_cons (b : Bool) (w : List Bool) :
    Cslib.BitString.binaryValue (b :: w) =
      b.toNat * 2 ^ w.length + Cslib.BitString.binaryValue w := by
  induction w using List.reverseRecOn with
  | nil => cases b <;> simp [Cslib.BitString.binaryValue]
  | append_singleton w d ih =>
    rw [← List.cons_append, Cslib.BitString.binaryValue_snoc,
      Cslib.BitString.binaryValue_snoc, ih, List.length_append, List.length_singleton, pow_succ']
    ring

theorem binaryValue_reverse_lowBits (w a : ℕ) :
    Cslib.BitString.binaryValue (Cslib.BitString.lowBits w a).reverse = a % 2 ^ w := by
  induction w with
  | zero =>
    rw [pow_zero, Nat.mod_one]
    simp [Cslib.BitString.lowBits, Cslib.BitString.binaryValue]
  | succ w ih =>
    rw [Cslib.BitString.lowBits, List.range_succ, List.map_append, List.reverse_append,
      List.map_singleton, List.reverse_singleton, List.singleton_append, binaryValue_cons,
      List.length_reverse, ← Cslib.BitString.lowBits, Cslib.BitString.length_lowBits, ih]
    have hbit : a % 2 ^ (w + 1) = (a.testBit w).toNat * 2 ^ w + a % 2 ^ w := by
      have hdiv : (a.testBit w).toNat = a / 2 ^ w % 2 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ w) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hdiv]
      set q := a / 2 ^ w
      set r := a % 2 ^ w
      have hr : r < 2 ^ w := Nat.mod_lt a (by positivity)
      have hq : q % 2 ≤ 1 := by omega
      have ha_eq : a = (q / 2) * 2 ^ (w + 1) + (q % 2 * 2 ^ w + r) := by
        have h1 : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
        have h2 : a = 2 ^ w * q + r := (Nat.div_add_mod a (2 ^ w)).symm
        rw [pow_succ']
        nlinarith
      have hlt : q % 2 * 2 ^ w + r < 2 ^ (w + 1) := by
        rw [pow_succ']
        nlinarith
      have hmod : a % 2 ^ (w + 1) = q % 2 * 2 ^ w + r := by
        calc a % 2 ^ (w + 1)
            = (q % 2 * 2 ^ w + r + 2 ^ (w + 1) * (q / 2)) % 2 ^ (w + 1) := by
              rw [ha_eq, Nat.add_comm, Nat.mul_comm (q / 2)]
          _ = (q % 2 * 2 ^ w + r) % 2 ^ (w + 1) := Nat.add_mul_mod_self_left _ _ _
          _ = q % 2 * 2 ^ w + r := Nat.mod_eq_of_lt hlt
      exact hmod
    exact hbit.symm

/-- Total seed prefix length consumed by the Liu–Pass verifier inside `lpF`. -/
@[expose] def lpUsedLen (cL : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ) (n t ell k' : ℕ) : ℕ :=
  mLen n t ell k' + (Nat.log 2 (n + cL) + 1) + (n + cL) + t

theorem lpUsedLen_eq (cL : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ) (n t ell k' : ℕ) :
    lpUsedLen cL mLen n t ell k' =
      mLen n t ell k' + (Nat.log 2 (n + cL) + 1) + (n + cL) + t := rfl

/-- Cantor-paired encoding of metadata parameters `(n, t, ℓ, k')`. -/
@[expose] def lpMetaCode (n t ell k' : ℕ) : ℕ :=
  Nat.pair (Nat.pair n t) (Nat.pair ell k')

/-- Combined seed-length tag code encoding both `lpUsedLen` and `lpMetaCode`. -/
@[expose] def lpTagCode (cL : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ) (n t ell k' : ℕ) : ℕ :=
  Nat.pair (lpUsedLen cL mLen n t ell k') (lpMetaCode n t ell k')

theorem lpUsedLen_le_lpTagCode (cL : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ) (n t ell k' : ℕ) :
    lpUsedLen cL mLen n t ell k' ≤ lpTagCode cL mLen n t ell k' :=
  lp_left_le_pair _ _

theorem k'_le_lpTagCode (cL : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ) (n t ell k' : ℕ) :
    k' ≤ lpTagCode cL mLen n t ell k' :=
  (lp_right_le_pair ell k').trans ((lp_right_le_pair _ _).trans (lp_right_le_pair _ _))

/-- Canonical output encoding `1 :: enc((r_V, iBits), (x, N))` of `lpF`. -/
@[expose] def lpEncodeY (rV iBits x : List Bool) (N : ℕ) : List Bool :=
  true :: encPair (encPair encBits encBits) (encPair encBits encNat) ((rV, iBits), (x, N))

theorem lpEncodeY_inj {r₁ r₂ i₁ i₂ x₁ x₂ : List Bool} {N₁ N₂ : ℕ}
    (h : lpEncodeY r₁ i₁ x₁ N₁ = lpEncodeY r₂ i₂ x₂ N₂) :
    r₁ = r₂ ∧ i₁ = i₂ ∧ x₁ = x₂ ∧ N₁ = N₂ := by
  unfold lpEncodeY at h
  have h1 := (encPair (encPair encBits encBits) (encPair encBits encNat)).injective
    (List.cons.inj h).2
  exact ⟨(Prod.mk.inj (Prod.mk.inj h1).1).1, (Prod.mk.inj (Prod.mk.inj h1).1).2,
    (Prod.mk.inj (Prod.mk.inj h1).2).1, (Prod.mk.inj (Prod.mk.inj h1).2).2⟩

theorem lpEncodeY_ne_false (rV iBits x : List Bool) (N : ℕ) :
    lpEncodeY rV iBits x N ≠ [false] := by
  intro h
  simp [lpEncodeY] at h

private lemma nat_bits_length_le_self (n : ℕ) : n.bits.length ≤ n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [Nat.bits_append_bit _ _ (fun h => absurd h hn)]
        simp only [List.length_cons, Nat.bit_false]
        omega
    · rw [Nat.bits_append_bit _ _ (by simp)]
      simp only [List.length_cons, Nat.bit_true]
      omega

theorem length_lpEncodeY_le {rV iBits x : List Bool} {N tV width n : ℕ}
    (hrV : rV.length ≤ tV) (hi : iBits.length ≤ width) (hx : x.length ≤ n)
    (hsum : tV + width + n ≤ N) :
    (lpEncodeY rV iBits x N).length ≤ 5 * N + 9 := by
  unfold lpEncodeY
  simp only [List.length_cons, length_encPair, encBits_apply, encNat_apply]
  have hN := nat_bits_length_le_self N
  omega

/-- Candidate polytime one-way function `f` constructed from the Liu–Pass verifier `evalV`. -/
@[expose] def lpF (cL : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
    (evalV : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) → List Bool → Bool)
    (seed : List Bool) : List Bool :=
  let N := seed.length
  let u1 := N.unpair.1
  let mCode := N.unpair.2
  let n := mCode.unpair.1.unpair.1
  let t := mCode.unpair.1.unpair.2
  let ell := mCode.unpair.2.unpair.1
  let k' := mCode.unpair.2.unpair.2
  let tV := mLen n t ell k'
  let width := Nat.log 2 (n + cL) + 1
  let progCap := n + cL
  let usedLen := tV + width + progCap + t
  if u1 == usedLen && usedLen ≤ N then
    let rV := seed.take tV
    let iBits := (seed.drop tV).take width
    let progFull := (seed.drop (tV + width)).take progCap
    let rP := (seed.drop (tV + width + progCap)).take t
    let iVal := Cslib.BitString.boundedBinaryValue progCap iBits.reverse
    let prog := progFull.take iVal
    (condRandRunFor prog [] rP t).elim [false] fun x =>
      if x.length == n && evalV ((x, prog), ((t, ell), k')) rV then
        lpEncodeY rV iBits x N
      else [false]
  else [false]

theorem lpF_eq (cL : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
    (evalV : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) → List Bool → Bool)
    (seed : List Bool) :
    lpF cL mLen evalV seed =
      let N := seed.length
      let u1 := N.unpair.1
      let mCode := N.unpair.2
      let n := mCode.unpair.1.unpair.1
      let t := mCode.unpair.1.unpair.2
      let ell := mCode.unpair.2.unpair.1
      let k' := mCode.unpair.2.unpair.2
      let tV := mLen n t ell k'
      let width := Nat.log 2 (n + cL) + 1
      let progCap := n + cL
      let usedLen := tV + width + progCap + t
      if u1 == usedLen && usedLen ≤ N then
        let rV := seed.take tV
        let iBits := (seed.drop tV).take width
        let progFull := (seed.drop (tV + width)).take progCap
        let rP := (seed.drop (tV + width + progCap)).take t
        let iVal := Cslib.BitString.boundedBinaryValue progCap iBits.reverse
        let prog := progFull.take iVal
        (condRandRunFor prog [] rP t).elim [false] fun x =>
          if x.length == n && evalV ((x, prog), ((t, ell), k')) rV then
            lpEncodeY rV iBits x N
          else [false]
      else [false] := rfl

theorem lpF_poly (cL : ℕ) {mLen : ℕ → ℕ → ℕ → ℕ → ℕ}
    {evalV : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) → List Bool → Bool}
    (hmLen : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => mLen a.1.1 a.1.2 a.2.1 a.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary)
    (hevalV : ComputableInPolyTime (fun qr => evalV qr.1 qr.2)
      (encPair (encPair (encPair encBits encBits) (encPair (encPair encUnary encUnary) encUnary))
        encBits)
      encBool) :
    ComputableInPolyTime (lpF cL mLen evalV) encBits encBits := by
  have hN : ComputableInPolyTime (fun s : List Bool => s.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hu1 : ComputableInPolyTime (fun s : List Bool => s.length.unpair.1) encBits encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.unary_unpair' hN)
  have hmCode : ComputableInPolyTime (fun s : List Bool => s.length.unpair.2) encBits encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.unary_unpair' hN)
  have hn : ComputableInPolyTime (fun s : List Bool => s.length.unpair.2.unpair.1.unpair.1)
      encBits encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.unary_unpair'
        ((ComputableInPolyTime.fst encUnary encUnary).comp
          (ComputableInPolyTime.unary_unpair' hmCode)))
  have ht : ComputableInPolyTime (fun s : List Bool => s.length.unpair.2.unpair.1.unpair.2)
      encBits encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.unary_unpair'
        ((ComputableInPolyTime.fst encUnary encUnary).comp
          (ComputableInPolyTime.unary_unpair' hmCode)))
  have hell : ComputableInPolyTime (fun s : List Bool => s.length.unpair.2.unpair.2.unpair.1)
      encBits encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.unary_unpair'
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.unary_unpair' hmCode)))
  have hk' : ComputableInPolyTime (fun s : List Bool => s.length.unpair.2.unpair.2.unpair.2)
      encBits encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.unary_unpair'
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.unary_unpair' hmCode)))
  have htV : ComputableInPolyTime (fun s : List Bool =>
      mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
        s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2)
      encBits encUnary :=
    hmLen.comp ((hn.prod ht).prod (hell.prod hk'))
  have hwidth : ComputableInPolyTime
      (fun s : List Bool => Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1)
      encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const cL)))
      (ComputableInPolyTime.const 1)
  have hprogCap : ComputableInPolyTime
      (fun s : List Bool => s.length.unpair.2.unpair.1.unpair.1 + cL) encBits encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const cL)
  have hused : ComputableInPolyTime (fun s : List Bool =>
      mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
        s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2 +
      (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1) +
      (s.length.unpair.2.unpair.1.unpair.1 + cL) +
      s.length.unpair.2.unpair.1.unpair.2) encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' htV hwidth) hprogCap) ht
  have hrV : ComputableInPolyTime (fun s : List Bool =>
      s.take (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
        s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2))
      encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.id' (encIn := encBits)) htV
  have hiBits : ComputableInPolyTime (fun s : List Bool =>
      (s.drop (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
        s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2)).take
        (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1)) encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.id' (encIn := encBits)) htV)
      hwidth
  have hprogFull : ComputableInPolyTime (fun s : List Bool =>
      (s.drop (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
        s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2 +
        (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1))).take
        (s.length.unpair.2.unpair.1.unpair.1 + cL)) encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.id' (encIn := encBits))
        (ComputableInPolyTime.unary_add' htV hwidth))
      hprogCap
  have hrP : ComputableInPolyTime (fun s : List Bool =>
      (s.drop (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
        s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2 +
        (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1) +
        (s.length.unpair.2.unpair.1.unpair.1 + cL))).take
        s.length.unpair.2.unpair.1.unpair.2) encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.id' (encIn := encBits))
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' htV hwidth) hprogCap))
      ht
  have hiVal : ComputableInPolyTime (fun s : List Bool =>
      Cslib.BitString.boundedBinaryValue (s.length.unpair.2.unpair.1.unpair.1 + cL)
        ((s.drop (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
          s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2)).take
          (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1)).reverse) encBits encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput hprogCap
      (ComputableInPolyTime.bitsReverse.comp hiBits)
  have hprog : ComputableInPolyTime (fun s : List Bool =>
      ((s.drop (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
        s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2 +
        (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1))).take
        (s.length.unpair.2.unpair.1.unpair.1 + cL)).take
        (Cslib.BitString.boundedBinaryValue (s.length.unpair.2.unpair.1.unpair.1 + cL)
          ((s.drop (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
            s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2)).take
            (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1)).reverse)) encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput hprogFull hiVal
  have hrun : ComputableInPolyTime (fun s : List Bool =>
      condRandRunFor
        (((s.drop (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
          s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2 +
          (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1))).take
          (s.length.unpair.2.unpair.1.unpair.1 + cL)).take
          (Cslib.BitString.boundedBinaryValue (s.length.unpair.2.unpair.1.unpair.1 + cL)
            ((s.drop (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
              s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2)).take
              (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1)).reverse))
        []
        ((s.drop (mLen s.length.unpair.2.unpair.1.unpair.1 s.length.unpair.2.unpair.1.unpair.2
          s.length.unpair.2.unpair.2.unpair.1 s.length.unpair.2.unpair.2.unpair.2 +
          (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1) +
          (s.length.unpair.2.unpair.1.unpair.1 + cL))).take
          s.length.unpair.2.unpair.1.unpair.2)
        s.length.unpair.2.unpair.1.unpair.2)
      encBits (encOption encBits) :=
    ComputableInPolyTime.of_enc_eq
      (computableInPolyTime_condRandRunFor.comp
        (((hprog.prod (ComputableInPolyTime.const [])).prod hrP).prod ht))
      (fun _ => rfl)
  have hbranch : ComputableInPolyTime (fun sx : List Bool × List Bool =>
      if sx.2.length == sx.1.length.unpair.2.unpair.1.unpair.1 &&
        evalV ((sx.2,
          ((sx.1.drop (mLen sx.1.length.unpair.2.unpair.1.unpair.1
            sx.1.length.unpair.2.unpair.1.unpair.2 sx.1.length.unpair.2.unpair.2.unpair.1
            sx.1.length.unpair.2.unpair.2.unpair.2 +
            (Nat.log 2 (sx.1.length.unpair.2.unpair.1.unpair.1 + cL) + 1))).take
            (sx.1.length.unpair.2.unpair.1.unpair.1 + cL)).take
            (Cslib.BitString.boundedBinaryValue (sx.1.length.unpair.2.unpair.1.unpair.1 + cL)
              ((sx.1.drop (mLen sx.1.length.unpair.2.unpair.1.unpair.1
                sx.1.length.unpair.2.unpair.1.unpair.2 sx.1.length.unpair.2.unpair.2.unpair.1
                sx.1.length.unpair.2.unpair.2.unpair.2)).take
                (Nat.log 2 (sx.1.length.unpair.2.unpair.1.unpair.1 + cL) + 1)).reverse)),
          ((sx.1.length.unpair.2.unpair.1.unpair.2,
            sx.1.length.unpair.2.unpair.2.unpair.1),
            sx.1.length.unpair.2.unpair.2.unpair.2))
          (sx.1.take (mLen sx.1.length.unpair.2.unpair.1.unpair.1
            sx.1.length.unpair.2.unpair.1.unpair.2 sx.1.length.unpair.2.unpair.2.unpair.1
            sx.1.length.unpair.2.unpair.2.unpair.2))
      then lpEncodeY
        (sx.1.take (mLen sx.1.length.unpair.2.unpair.1.unpair.1
          sx.1.length.unpair.2.unpair.1.unpair.2 sx.1.length.unpair.2.unpair.2.unpair.1
          sx.1.length.unpair.2.unpair.2.unpair.2))
        ((sx.1.drop (mLen sx.1.length.unpair.2.unpair.1.unpair.1
          sx.1.length.unpair.2.unpair.1.unpair.2 sx.1.length.unpair.2.unpair.2.unpair.1
          sx.1.length.unpair.2.unpair.2.unpair.2)).take
          (Nat.log 2 (sx.1.length.unpair.2.unpair.1.unpair.1 + cL) + 1))
        sx.2 sx.1.length
      else [false]) (encPair encBits encBits) encBits := by
    let encSX := encPair encBits encBits
    have h1 := ComputableInPolyTime.fst encBits encBits
    have h2 := ComputableInPolyTime.snd encBits encBits
    have hV : ComputableInPolyTime (fun sx : List Bool × List Bool =>
        evalV ((sx.2, _), _) _) encSX encBool :=
      hevalV.comp
        ((((h2.prod (hprog.comp h1)).prod
          (((ht.comp h1).prod (hell.comp h1)).prod (hk'.comp h1))).prod (hrV.comp h1)))
    have hlen_x : ComputableInPolyTime (fun sx : List Bool × List Bool =>
        sx.2.length == sx.1.length.unpair.2.unpair.1.unpair.1) encSX encBool :=
      ComputableInPolyTime.unary_eq' (ComputableInPolyTime.length_bits.comp h2) (hn.comp h1)
    have hcondB : ComputableInPolyTime (fun sx : List Bool × List Bool =>
        (sx.2.length == sx.1.length.unpair.2.unpair.1.unpair.1) && evalV ((sx.2, _), _) _)
        encSX encBool :=
      ComputableInPolyTime.bool_and' hlen_x hV
    have hN_bin :
        ComputableInPolyTime (fun sx : List Bool × List Bool => sx.1.length) encSX encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hN.comp h1)
    have hpair_raw : ComputableInPolyTime (fun sx : List Bool × List Bool =>
        lpEncodeY
          (sx.1.take (mLen sx.1.length.unpair.2.unpair.1.unpair.1
            sx.1.length.unpair.2.unpair.1.unpair.2 sx.1.length.unpair.2.unpair.2.unpair.1
            sx.1.length.unpair.2.unpair.2.unpair.2))
          ((sx.1.drop (mLen sx.1.length.unpair.2.unpair.1.unpair.1
            sx.1.length.unpair.2.unpair.1.unpair.2 sx.1.length.unpair.2.unpair.2.unpair.1
            sx.1.length.unpair.2.unpair.2.unpair.2)).take
            (Nat.log 2 (sx.1.length.unpair.2.unpair.1.unpair.1 + cL) + 1))
          sx.2 sx.1.length) encSX encBits := by
      unfold lpEncodeY
      have hp := (((hrV.comp h1).prod (hiBits.comp h1)).prod (h2.prod hN_bin)).encoding_comp
      exact ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
        (hp.of_enc_eq fun _ => rfl)
    exact hcondB.ite' hpair_raw (ComputableInPolyTime.const [false])
  have hmatch := ComputableInPolyTime.optionElimWithInput
    (body := fun (s x : List Bool) =>
      if x.length == s.length.unpair.2.unpair.1.unpair.1 &&
        evalV ((x,
          ((s.drop (mLen s.length.unpair.2.unpair.1.unpair.1
            s.length.unpair.2.unpair.1.unpair.2 s.length.unpair.2.unpair.2.unpair.1
            s.length.unpair.2.unpair.2.unpair.2 +
            (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1))).take
            (s.length.unpair.2.unpair.1.unpair.1 + cL)).take
            (Cslib.BitString.boundedBinaryValue (s.length.unpair.2.unpair.1.unpair.1 + cL)
              ((s.drop (mLen s.length.unpair.2.unpair.1.unpair.1
                s.length.unpair.2.unpair.1.unpair.2 s.length.unpair.2.unpair.2.unpair.1
                s.length.unpair.2.unpair.2.unpair.2)).take
                (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1)).reverse)),
          ((s.length.unpair.2.unpair.1.unpair.2,
            s.length.unpair.2.unpair.2.unpair.1),
            s.length.unpair.2.unpair.2.unpair.2))
          (s.take (mLen s.length.unpair.2.unpair.1.unpair.1
            s.length.unpair.2.unpair.1.unpair.2 s.length.unpair.2.unpair.2.unpair.1
            s.length.unpair.2.unpair.2.unpair.2))
      then lpEncodeY
        (s.take (mLen s.length.unpair.2.unpair.1.unpair.1
          s.length.unpair.2.unpair.1.unpair.2 s.length.unpair.2.unpair.2.unpair.1
          s.length.unpair.2.unpair.2.unpair.2))
        ((s.drop (mLen s.length.unpair.2.unpair.1.unpair.1
          s.length.unpair.2.unpair.1.unpair.2 s.length.unpair.2.unpair.2.unpair.1
          s.length.unpair.2.unpair.2.unpair.2)).take
          (Nat.log 2 (s.length.unpair.2.unpair.1.unpair.1 + cL) + 1))
        x s.length
      else [false])
    hrun (ComputableInPolyTime.const [false]) hbranch
  have hcond_top : ComputableInPolyTime (fun s : List Bool =>
      (s.length.unpair.1 == _) && (_ ≤ s.length)) encBits encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_eq' hu1 hused)
      (ComputableInPolyTime.unary_le' hused hN)
  have hres := hcond_top.ite' hmatch (ComputableInPolyTime.const [false])
  convert hres using 1
  rfl

/-- Coin-tape length `c_I * (7N + 12)^{d_I}` needed by the OWF inverter on tag length `N`. -/
@[expose] def lpInvLen (cI dI N : ℕ) : ℕ :=
  cI * (7 * N + 12) ^ dI

theorem lpInvLen_eq (cI dI N : ℕ) : lpInvLen cI dI N = cI * (7 * N + 12) ^ dI := rfl

/-- Total random-coin budget for the Liu–Pass search algorithm `A` on parameters `(n, t, ℓ, k)`. -/
@[expose] def lpSeedLenA (cL N₀ cI dI : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
    (n t ell k : ℕ) : ℕ :=
  let k' := max k (N₀ + 5)
  let tV := mLen n t ell k'
  let N := lpTagCode cL mLen n t ell k'
  tV + lpInvLen cI dI N

theorem lpSeedLenA_eq (cL N₀ cI dI : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ) (n t ell k : ℕ) :
    lpSeedLenA cL N₀ cI dI mLen n t ell k =
      let k' := max k (N₀ + 5)
      mLen n t ell k' + lpInvLen cI dI (lpTagCode cL mLen n t ell k') := rfl

/-- Deterministic evaluation of the Liu–Pass `Search-MINrKT` algorithm `A` on coins `rA`. -/
@[expose] def lpEvalA (cL N₀ cI dI : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
    (evalInv : ℕ × List Bool → List Bool → List Bool) (f : List Bool → List Bool)
    (a : ((List Bool × ℕ) × ℕ) × ℕ) (rA : List Bool) : List Bool :=
  let x := a.1.1.1
  let t := a.1.1.2
  let ell := a.1.2
  let k := a.2
  let n := x.length
  let k' := max k (N₀ + 5)
  let tV := mLen n t ell k'
  let width := Nat.log 2 (n + cL) + 1
  let progCap := n + cL
  let N := lpTagCode cL mLen n t ell k'
  let rV := rA.take tV
  let rInv := (rA.drop tV).take (lpInvLen cI dI N)
  let pred := fun i : ℕ =>
    let yCand := lpEncodeY rV (Cslib.BitString.lowBits width i) x N
    let z := evalInv (N, yCand) rInv
    decide (f z == yCand)
  ((List.range (progCap + 1)).find? pred).elim [] fun i =>
    let yCand := lpEncodeY rV (Cslib.BitString.lowBits width i) x N
    let z := evalInv (N, yCand) rInv
    ((z.drop (tV + width)).take progCap).take i

theorem lpEvalA_eq (cL N₀ cI dI : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
    (evalInv : ℕ × List Bool → List Bool → List Bool) (f : List Bool → List Bool)
    (a : ((List Bool × ℕ) × ℕ) × ℕ) (rA : List Bool) :
    lpEvalA cL N₀ cI dI mLen evalInv f a rA =
      let x := a.1.1.1
      let t := a.1.1.2
      let ell := a.1.2
      let k := a.2
      let n := x.length
      let k' := max k (N₀ + 5)
      let tV := mLen n t ell k'
      let width := Nat.log 2 (n + cL) + 1
      let progCap := n + cL
      let N := lpTagCode cL mLen n t ell k'
      let rV := rA.take tV
      let rInv := (rA.drop tV).take (lpInvLen cI dI N)
      let pred := fun i : ℕ =>
        let yCand := lpEncodeY rV (Cslib.BitString.lowBits width i) x N
        let z := evalInv (N, yCand) rInv
        decide (f z == yCand)
      ((List.range (progCap + 1)).find? pred).elim [] fun i =>
        let yCand := lpEncodeY rV (Cslib.BitString.lowBits width i) x N
        let z := evalInv (N, yCand) rInv
        ((z.drop (tV + width)).take progCap).take i := rfl

theorem lpSeedLenA_poly (cL N₀ cI dI : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hmLen : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => mLen a.1.1 a.1.2 a.2.1 a.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary) :
    ComputableInPolyTime
      (fun a : (ℕ × ℕ) × (ℕ × ℕ) => lpSeedLenA cL N₀ cI dI mLen a.1.1 a.1.2 a.2.1 a.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary := by
  let encA := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hn : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.1.1) encA encUnary := by
    fun_prop
  have ht : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.1.2) encA encUnary := by
    fun_prop
  have hell : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.2.1) encA encUnary := by
    fun_prop
  have hk : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.2.2) encA encUnary := by
    fun_prop
  have hk' : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => max a.2.2 (N₀ + 5))
      encA encUnary := by
    have hadd : ComputableInPolyTime
        (fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.2.2 + ((N₀ + 5) - a.2.2)) encA encUnary :=
      ComputableInPolyTime.unary_add' hk
        (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const (N₀ + 5)) hk)
    convert hadd using 1
    funext a
    omega
  have htV : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) =>
      mLen a.1.1 a.1.2 a.2.1 (max a.2.2 (N₀ + 5))) encA encUnary :=
    hmLen.comp ((hn.prod ht).prod (hell.prod hk'))
  have hwidth : ComputableInPolyTime
      (fun a : (ℕ × ℕ) × (ℕ × ℕ) => Nat.log 2 (a.1.1 + cL) + 1) encA encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const cL)))
      (ComputableInPolyTime.const 1)
  have hused : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) =>
      lpUsedLen cL mLen a.1.1 a.1.2 a.2.1 (max a.2.2 (N₀ + 5))) encA encUnary := by
    unfold lpUsedLen
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' htV hwidth)
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const cL)))
      ht
  have hmeta : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) =>
      lpMetaCode a.1.1 a.1.2 a.2.1 (max a.2.2 (N₀ + 5))) encA encUnary := by
    unfold lpMetaCode
    exact poly_pair_unary (poly_pair_unary hn ht) (poly_pair_unary hell hk')
  have hN : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) =>
      lpTagCode cL mLen a.1.1 a.1.2 a.2.1 (max a.2.2 (N₀ + 5))) encA encUnary := by
    unfold lpTagCode
    exact poly_pair_unary hused hmeta
  have hinvLen : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) =>
      lpInvLen cI dI (lpTagCode cL mLen a.1.1 a.1.2 a.2.1 (max a.2.2 (N₀ + 5)))) encA encUnary := by
    unfold lpInvLen
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cI)
      ((ComputableInPolyTime.unary_pow dI).comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 7) hN)
          (ComputableInPolyTime.const 12)))
  unfold lpSeedLenA
  exact ComputableInPolyTime.unary_add' htV hinvLen

theorem lpEvalA_take (cL N₀ cI dI : ℕ) (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
    (evalInv : ℕ × List Bool → List Bool → List Bool) (f : List Bool → List Bool)
    (x : List Bool) (t ell k : ℕ) (r : List Bool) :
    lpEvalA cL N₀ cI dI mLen evalInv f (((x, t), ell), k) r =
      lpEvalA cL N₀ cI dI mLen evalInv f (((x, t), ell), k)
        (r.take (lpSeedLenA cL N₀ cI dI mLen x.length t ell k)) := by
  dsimp only [lpEvalA, lpSeedLenA]
  set k' := max k (N₀ + 5)
  set tV := mLen x.length t ell k'
  set N := lpTagCode cL mLen x.length t ell k'
  set invL := lpInvLen cI dI N
  have h1 : (r.take (tV + invL)).take tV = r.take tV := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
  have h2 : ((r.take (tV + invL)).drop tV).take invL = (r.drop tV).take invL := by
    rw [List.drop_take, Nat.add_sub_cancel_left, List.take_take, Nat.min_self]
  simp only [h1, h2]

theorem lpEvalA_poly (cL N₀ cI dI : ℕ) {mLen : ℕ → ℕ → ℕ → ℕ → ℕ}
    {evalInv : ℕ × List Bool → List Bool → List Bool} {f : List Bool → List Bool}
    (hmLen : ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => mLen a.1.1 a.1.2 a.2.1 a.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary)
    (hevalInv : ComputableInPolyTime (fun qr => evalInv qr.1 qr.2)
      (encPair (encPair encUnary encBits) encBits) encBits)
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (fun ar => lpEvalA cL N₀ cI dI mLen evalInv f ar.1 ar.2)
      (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encBits)
      encBits := by
  let encA := encPair (encPair (encPair encBits encUnary) encUnary) encUnary
  let encIn := encPair encA encBits
  have hx : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool => ar.1.1.1.1)
      encIn encBits := by fun_prop
  have hn : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      ar.1.1.1.1.length) encIn encUnary := ComputableInPolyTime.length_bits.comp hx
  have ht : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool => ar.1.1.1.2)
      encIn encUnary := by fun_prop
  have hell : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool => ar.1.1.2)
      encIn encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool => ar.1.2)
      encIn encUnary := by fun_prop
  have hrA : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool => ar.2)
      encIn encBits := by fun_prop
  have hk' : ComputableInPolyTime
      (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool => max ar.1.2 (N₀ + 5)) encIn encUnary := by
    have hadd : ComputableInPolyTime
        (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool => ar.1.2 + ((N₀ + 5) - ar.1.2))
        encIn encUnary :=
      ComputableInPolyTime.unary_add' hk
        (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const (N₀ + 5)) hk)
    convert hadd using 1
    funext ar
    omega
  have htV : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      mLen ar.1.1.1.1.length ar.1.1.1.2 ar.1.1.2 (max ar.1.2 (N₀ + 5))) encIn encUnary :=
    hmLen.comp ((hn.prod ht).prod (hell.prod hk'))
  have hwidth : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      Nat.log 2 (ar.1.1.1.1.length + cL) + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const cL)))
      (ComputableInPolyTime.const 1)
  have hprogCap : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      ar.1.1.1.1.length + cL) encIn encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const cL)
  have hused : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      lpUsedLen cL mLen ar.1.1.1.1.length ar.1.1.1.2 ar.1.1.2 (max ar.1.2 (N₀ + 5)))
      encIn encUnary := by
    unfold lpUsedLen
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' htV hwidth) hprogCap) ht
  have hmeta : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      lpMetaCode ar.1.1.1.1.length ar.1.1.1.2 ar.1.1.2 (max ar.1.2 (N₀ + 5))) encIn encUnary := by
    unfold lpMetaCode
    exact poly_pair_unary (poly_pair_unary hn ht) (poly_pair_unary hell hk')
  have hN : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      lpTagCode cL mLen ar.1.1.1.1.length ar.1.1.1.2 ar.1.1.2 (max ar.1.2 (N₀ + 5)))
      encIn encUnary := by
    unfold lpTagCode
    exact poly_pair_unary hused hmeta
  have hinvLen : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      lpInvLen cI dI (lpTagCode cL mLen ar.1.1.1.1.length ar.1.1.1.2 ar.1.1.2
        (max ar.1.2 (N₀ + 5)))) encIn encUnary := by
    unfold lpInvLen
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cI)
      ((ComputableInPolyTime.unary_pow dI).comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 7) hN)
          (ComputableInPolyTime.const 12)))
  have hrV : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      ar.2.take (mLen ar.1.1.1.1.length ar.1.1.1.2 ar.1.1.2 (max ar.1.2 (N₀ + 5))))
      encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hrA htV
  have hrInv : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      (ar.2.drop (mLen ar.1.1.1.1.length ar.1.1.1.2 ar.1.1.2 (max ar.1.2 (N₀ + 5)))).take
        (lpInvLen cI dI (lpTagCode cL mLen ar.1.1.1.1.length ar.1.1.1.2 ar.1.1.2
          (max ar.1.2 (N₀ + 5))))) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hrA htV) hinvLen
  let encStep := encPair encIn encUnary
  have har := ComputableInPolyTime.fst encIn encUnary
  have hi := ComputableInPolyTime.snd encIn encUnary
  have hyCand : ComputableInPolyTime (fun step : ((((List Bool × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
      lpEncodeY
        (step.1.2.take (mLen step.1.1.1.1.1.length step.1.1.1.1.2 step.1.1.1.2
          (max step.1.1.2 (N₀ + 5))))
        (Cslib.BitString.lowBits (Nat.log 2 (step.1.1.1.1.1.length + cL) + 1) step.2)
        step.1.1.1.1.1
        (lpTagCode cL mLen step.1.1.1.1.1.length step.1.1.1.1.2 step.1.1.1.2
          (max step.1.1.2 (N₀ + 5))))
      encStep encBits := by
    unfold lpEncodeY
    have hlow : ComputableInPolyTime
        (fun step : ((((List Bool × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
          Cslib.BitString.lowBits (Nat.log 2 (step.1.1.1.1.1.length + cL) + 1) step.2)
        encStep encBits :=
      ComputableInPolyTime.bitsLow (hwidth.comp har) (ComputableInPolyTime.unary_to_binary.comp hi)
    have hNb : ComputableInPolyTime
        (fun step : ((((List Bool × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
          lpTagCode cL mLen step.1.1.1.1.1.length step.1.1.1.1.2 step.1.1.1.2
            (max step.1.1.2 (N₀ + 5)))
        encStep encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hN.comp har)
    have hp := (((hrV.comp har).prod hlow).prod ((hx.comp har).prod hNb)).encoding_comp
    exact ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
      (hp.of_enc_eq fun _ => rfl)
  have hz : ComputableInPolyTime (fun step : ((((List Bool × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
      evalInv
        (lpTagCode cL mLen step.1.1.1.1.1.length step.1.1.1.1.2 step.1.1.1.2
          (max step.1.1.2 (N₀ + 5)),
          lpEncodeY
            (step.1.2.take (mLen step.1.1.1.1.1.length step.1.1.1.1.2 step.1.1.1.2
              (max step.1.1.2 (N₀ + 5))))
            (Cslib.BitString.lowBits (Nat.log 2 (step.1.1.1.1.1.length + cL) + 1) step.2)
            step.1.1.1.1.1
            (lpTagCode cL mLen step.1.1.1.1.1.length step.1.1.1.1.2 step.1.1.1.2
              (max step.1.1.2 (N₀ + 5))))
        ((step.1.2.drop (mLen step.1.1.1.1.1.length step.1.1.1.1.2 step.1.1.1.2
          (max step.1.1.2 (N₀ + 5)))).take
          (lpInvLen cI dI (lpTagCode cL mLen step.1.1.1.1.1.length step.1.1.1.1.2
            step.1.1.1.2 (max step.1.1.2 (N₀ + 5))))))
      encStep encBits :=
    hevalInv.comp (((hN.comp har).prod hyCand).prod (hrInv.comp har))
  have hpred : ComputableInPolyTime (fun step : ((((List Bool × ℕ) × ℕ) × ℕ) × List Bool) × ℕ =>
      decide (f (evalInv _ _) == lpEncodeY _ _ _ _)) encStep encBool :=
    ComputableInPolyTime.beq (hf.comp hz) hyCand
  have hrange : ComputableInPolyTime (fun ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool =>
      List.range (ar.1.1.1.1.length + cL + 1)) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' hprogCap (ComputableInPolyTime.const 1))
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool) (i : ℕ) =>
      let n := ar.1.1.1.1.length
      let k' := max ar.1.2 (N₀ + 5)
      let tV := mLen n ar.1.1.1.2 ar.1.1.2 k'
      let width := Nat.log 2 (n + cL) + 1
      let N := lpTagCode cL mLen n ar.1.1.1.2 ar.1.1.2 k'
      let yCand := lpEncodeY (ar.2.take tV) (Cslib.BitString.lowBits width i) ar.1.1.1.1 N
      let z := evalInv (N, yCand) ((ar.2.drop tV).take (lpInvLen cI dI N))
      decide (f z == yCand))
    hrange hpred
  have hdrop1 := ComputableInPolyTime.bitsDropWithInput hz
    (ComputableInPolyTime.unary_add' (htV.comp har) (hwidth.comp har))
  have htake1 := ComputableInPolyTime.bitsTakeWithInput hdrop1 (hprogCap.comp har)
  have hsome := ComputableInPolyTime.bitsTakeWithInput htake1 hi
  unfold lpEvalA
  convert ComputableInPolyTime.optionElimWithInput
    (body := fun (ar : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool) (i : ℕ) =>
      let n := ar.1.1.1.1.length
      let k' := max ar.1.2 (N₀ + 5)
      let tV := mLen n ar.1.1.1.2 ar.1.1.2 k'
      let width := Nat.log 2 (n + cL) + 1
      let progCap := n + cL
      let N := lpTagCode cL mLen n ar.1.1.1.2 ar.1.1.2 k'
      let yCand := lpEncodeY (ar.2.take tV) (Cslib.BitString.lowBits width i) ar.1.1.1.1 N
      let z := evalInv (N, yCand) ((ar.2.drop tV).take (lpInvLen cI dI N))
      ((z.drop (tV + width)).take progCap).take i)
    hfind (ComputableInPolyTime.const []) hsome using 1

end Papers.arxiv_2409_12744
