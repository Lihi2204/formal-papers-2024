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

public import Papers.arxiv_2409_12744.Definitions
public import Papers.arxiv_2409_12744.IOCondEPPRGPart2
import Papers.arxiv_2409_12744.ChernoffHash
import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.Entropy.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PPT

/-!
# Average-Case Hardness of `rK^poly` (Part 1: Valid Verifier & Liu–Pass Direction)

This module proves the first two technical lemmas of Section 5 (`sec_avghardness.tex`):

* `valid_typo_witness`: witnesses the literal typo `1 - 2^k ≤ 0` in
  `Proposition \ref{l:valid}` (`sec_avghardness.tex:24`), where `1 - 1 / 2^k` was intended.
* `lemma_validVerifier` (`Proposition \ref{l:valid}`, `sec_avghardness.tex:23-32`):
  empirical Chernoff verifier `V(x, Π, 1^t, 1^ℓ, 1^k)` for rational threshold `λ ∈ [0, 1) ∩ ℚ`,
  with an explicit seeded evaluator `evalV` and seed length `mLen`.
* `lemma_liuPassMinRKT` (`Lemma \ref{l:liu-pass}`, `sec_avghardness.tex:9-11`):
  if `(2/3)-MINrKT` is easy on average over the uniform distribution (M2a polynomial-threshold
  form), then infinitely-often one-way functions do not exist (`¬ ∃ F, IOOneWay F`).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Kolmogorov Cslib.Probability Cslib.Probability.PMF Cslib.BitString
  Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Valid randomized-program verifier (`Proposition \ref{l:valid}`) -/

/-- **Typo witness for `Proposition \ref{l:valid}` (`sec_avghardness.tex:24`)**:
the literal paper probability bound `1 - 2^k` is `≤ 0` for every `k : ℕ`, whereas the
intended high-probability threshold is `1 - 1 / 2^k`. -/
theorem valid_typo_witness (k : ℕ) : (1 : ℝ) - (2 : ℝ) ^ k ≤ 0 := by
  have h : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith

private lemma two_mul_exp_neg_le_inv_two_pow (m : ℕ) :
    2 * Real.exp (-((m + 1 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h2_le_e
  have hexp_pow : Real.exp (-((m + 1 : ℕ) : ℝ)) = Real.exp (-1) ^ (m + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp_pow, pow_succ']
  have hpow_le : Real.exp (-1) ^ m ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_left₀ (Real.exp_pos (-1)).le hexp_neg1 m
  calc 2 * (Real.exp (-1) * Real.exp (-1) ^ m)
      ≤ 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by gcongr
    _ = (1 / 2 : ℝ) ^ m := by ring

private lemma two_mul_n_add_one_le_pow (n : ℕ) : 2 * n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    omega

private lemma list_take_of_len_le {n : ℕ} {p : List Bool} (hp : p.length ≤ n) :
    ∃ (j : Fin (n + 1)) (u : BitString n), (List.ofFn u).take j.1 = p := by
  refine ⟨⟨p.length, Nat.lt_succ_of_le hp⟩,
    BitString.ofList n (p ++ List.replicate (n - p.length) false), ?_⟩
  have hlen : (p ++ List.replicate (n - p.length) false).length = n := by
    simp [List.length_append, List.length_replicate]; omega
  rw [BitString.ofFn_ofList hlen, List.take_left' (by simp)]

private lemma replicate_false_cons_true_inj :
    ∀ {k₁ k₂ : ℕ} {p₁ p₂ : List Bool},
      List.replicate k₁ false ++ true :: p₁ = List.replicate k₂ false ++ true :: p₂ →
      p₁ = p₂
  | 0, 0, _, _, h => by simpa using h
  | 0, _ + 1, _, _, h => by rw [List.replicate_succ, List.cons_append] at h; cases h
  | _ + 1, 0, _, _, h => by rw [List.replicate_succ, List.cons_append] at h; cases h
  | k₁ + 1, k₂ + 1, p₁, p₂, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    exact replicate_false_cons_true_inj h

private def encodeShortBitString (s : ℕ) (p : List Bool) : BitString (s + 1) :=
  BitString.ofList (s + 1) (List.replicate (s - p.length) false ++ true :: p)

private lemma ofFn_encodeShortBitString {s : ℕ} {p : List Bool} (hp : p.length ≤ s) :
    List.ofFn (encodeShortBitString s p) = List.replicate (s - p.length) false ++ true :: p := by
  refine BitString.ofFn_ofList ?_
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

private lemma encodeShortBitString_inj {s : ℕ} {p₁ p₂ : List Bool}
    (h₁ : p₁.length ≤ s) (h₂ : p₂.length ≤ s)
    (heq : encodeShortBitString s p₁ = encodeShortBitString s p₂) : p₁ = p₂ := by
  have hList := congrArg List.ofFn heq
  rw [ofFn_encodeShortBitString h₁, ofFn_encodeShortBitString h₂] at hList
  exact replicate_false_cons_true_inj hList

private def validTfn (pad n ell k : ℕ) : ℕ :=
  32 * (ell + 1) ^ 2 * (4 * n + 2 * pad + k + 5)

private def validMLen (pad n t ell k : ℕ) : ℕ :=
  validTfn pad n ell k * t

private def validEvalV (pad aNum bDen : ℕ) (arg : (List Bool × List Bool) × ((ℕ × ℕ) × ℕ))
    (r : List Bool) : Bool :=
  let x := arg.1.1
  let p := arg.1.2
  let t := arg.2.1.1
  let ell := arg.2.1.2
  let k := arg.2.2
  let T := validTfn pad x.length ell k
  let w := r.take (T * t)
  let cnt := (BitString.listRows T t w).countP fun ri =>
    (condRandRunFor p [] ri t).elim false (fun out => out == x)
  decide (2 * (ell + 1) * aNum * T ≤ 2 * bDen * (ell + 1) * cnt + bDen * T)

/-- Padded form of `Proposition \ref{l:valid}` supporting programs of length `≤ 2 * n + pad`. -/
theorem lemma_validVerifier_pad (pad : ℕ) (lam : ℚ) (hlam0 : 0 ≤ lam) (_hlam1 : lam < 1) :
    ∃ (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
      (evalV : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) → List Bool → Bool),
      ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => mLen a.1.1 a.1.2 a.2.1 a.2.2)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary ∧
      ComputableInPolyTime (fun qr => evalV qr.1 qr.2)
        (encPair
          (encPair (encPair encBits encBits) (encPair (encPair encUnary encUnary) encUnary))
          encBits)
        encBool ∧
      (∀ x p t ell k r,
        evalV ((x, p), ((t, ell), k)) r =
          evalV ((x, p), ((t, ell), k)) (r.take (mLen x.length t ell k))) ∧
      IsPPTOn (encPair (encPair encBits encBits) (encPair (encPair encUnary encUnary) encUnary))
        encBool
        (fun a => (evalV a ·) <$> BitString.sampleList (mLen a.1.1.length a.2.1.1 a.2.1.2 a.2.2)) ∧
      ∀ n t ell k : ℕ,
        1 - 1 / (2 : ℝ) ^ k ≤
          (((BitString.uniformList (mLen n t ell k)).map fun rV =>
            @decide (∀ x : List Bool, x.length = n → ∀ p : List Bool, p.length ≤ 2 * n + pad →
              ((lam : ℝ) ≤ randProb p [] t x → evalV ((x, p), ((t, ell), k)) rV = true) ∧
              (randProb p [] t x < (lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ) →
                evalV ((x, p), ((t, ell), k)) rV = false))
              (Classical.propDecidable _)) true).toReal := by
  classical
  let aNum : ℕ := lam.num.natAbs
  let bDen : ℕ := lam.den
  have hb_pos : 0 < bDen := lam.pos
  have ha_eq : (lam : ℝ) = (aNum : ℝ) / (bDen : ℝ) := by
    have hnn : 0 ≤ lam.num := Rat.num_nonneg.mpr hlam0
    have hnum : (aNum : ℤ) = lam.num := Int.natAbs_of_nonneg hnn
    rw [Rat.cast_def, ← hnum]
    rfl
  let Tfn : ℕ → ℕ → ℕ → ℕ := validTfn pad
  let mLen : ℕ → ℕ → ℕ → ℕ → ℕ := validMLen pad
  let encArg := encPair (encPair encBits encBits) (encPair (encPair encUnary encUnary) encUnary)
  let evalV : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) → List Bool → Bool :=
    validEvalV pad aNum bDen
  have hmLen_poly :
      ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => mLen a.1.1 a.1.2 a.2.1 a.2.2)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary := by
    dsimp only [mLen, validMLen, validTfn]
    fun_prop
  have hevalV_poly : ComputableInPolyTime (fun qr => evalV qr.1 qr.2)
      (encPair encArg encBits) encBool := by
    let encIn := encPair encArg encBits
    have harg : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool => qr.1)
        encIn encArg := ComputableInPolyTime.fst encArg encBits
    have hr : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool => qr.2)
        encIn encBits := ComputableInPolyTime.snd encArg encBits
    have hx : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool => qr.1.1.1)
        encIn encBits := by fun_prop
    have hp : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool => qr.1.1.2)
        encIn encBits := by fun_prop
    have ht : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool => qr.1.2.1.1)
        encIn encUnary := by fun_prop
    have hell : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool => qr.1.2.1.2)
        encIn encUnary := by fun_prop
    have hT : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool =>
          validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2) encIn encUnary := by
      dsimp only [validTfn]
      fun_prop
    have hseed : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool =>
          validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2 * qr.1.2.1.1) encIn encUnary :=
      ComputableInPolyTime.unary_mul.comp (hT.prod ht)
    have hw : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool =>
          qr.2.take (validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2 * qr.1.2.1.1))
        encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput hr hseed
    have hrows : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool =>
          BitString.listRows (validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2) qr.1.2.1.1
            (qr.2.take (validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2 * qr.1.2.1.1)))
        encIn (encList encBits) :=
      ComputableInPolyTime.bitsRowsWithInput hT ht hw
    let testFn :
        (((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) → List Bool → Bool :=
      fun qr ri =>
        (condRandRunFor qr.1.1.2 [] ri qr.1.2.1.1).elim false (fun out => out == qr.1.1.1)
    have htest : ComputableInPolyTime
        (fun pri : ((((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × List Bool) =>
          testFn pri.1 pri.2)
        (encPair encIn encBits) encBool := by
      let encR := encPair encIn encBits
      have r_qr := ComputableInPolyTime.fst encIn encBits
      have r_ri := ComputableInPolyTime.snd encIn encBits
      have r_p := hp.comp r_qr
      have r_t := ht.comp r_qr
      have r_x := hx.comp r_qr
      have r_nil : ComputableInPolyTime
          (fun _ : ((((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × List Bool) =>
            ([] : List Bool)) encR encBits := ComputableInPolyTime.const []
      have hrun : ComputableInPolyTime
          (fun pri : ((((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × List Bool) =>
            condRandRunFor pri.1.1.1.2 [] pri.2 pri.1.1.2.1.1)
          encR (encOption encBits) :=
        ComputableInPolyTime.of_enc_eq
          (computableInPolyTime_condRandRunFor.comp
            (((r_p.prod r_nil).prod r_ri).prod r_t))
          (fun _ => rfl)
      have hsome : ComputableInPolyTime
          (fun qout : ((((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × List Bool) ×
              List Bool =>
            qout.2 == qout.1.1.1.1.1)
          (encPair encR encBits) encBool :=
        ComputableInPolyTime.beq (ComputableInPolyTime.snd encR encBits)
          (r_x.comp (ComputableInPolyTime.fst encR encBits))
      exact ComputableInPolyTime.optionElimWithInput hrun (ComputableInPolyTime.const false) hsome
    have hcnt : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool =>
          (BitString.listRows (validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2) qr.1.2.1.1
            (qr.2.take (validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2 * qr.1.2.1.1))).countP
            (fun ri =>
              (condRandRunFor qr.1.1.2 [] ri qr.1.2.1.1).elim false (fun out => out == qr.1.1.1)))
        encIn encUnary :=
      ComputableInPolyTime.countPWithInput (test := testFn) hrows htest
    have hlhs : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool =>
          2 * (qr.1.2.1.2 + 1) * aNum * validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2)
        encIn encUnary := by
      have h2l := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' hell (ComputableInPolyTime.const 1))
      exact ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' h2l (ComputableInPolyTime.const aNum)) hT
    have hrhs : ComputableInPolyTime
        (fun qr : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool =>
          2 * bDen * (qr.1.2.1.2 + 1) *
            ((BitString.listRows (validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2) qr.1.2.1.1
              (qr.2.take (validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2 * qr.1.2.1.1))).countP
              (fun ri =>
                (condRandRunFor qr.1.1.2 [] ri qr.1.2.1.1).elim false
                  (fun out => out == qr.1.1.1))) +
          bDen * validTfn pad qr.1.1.1.length qr.1.2.1.2 qr.1.2.2)
        encIn encUnary := by
      have h1 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 * bDen))
        (ComputableInPolyTime.unary_add' hell (ComputableInPolyTime.const 1))
      exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' h1 hcnt)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const bDen) hT)
    exact ComputableInPolyTime.unary_le' hlhs hrhs
  have htake : ∀ x p t ell k r,
      evalV ((x, p), ((t, ell), k)) r =
        evalV ((x, p), ((t, ell), k)) (r.take (mLen x.length t ell k)) := by
    intro x p t ell k r
    dsimp only [evalV, validEvalV, mLen, validMLen]
    rw [List.take_take, Nat.min_self]
  have hcount_in : ComputableInPolyTime
      (fun a : (List Bool × List Bool) × ((ℕ × ℕ) × ℕ) =>
        mLen a.1.1.length a.2.1.1 a.2.1.2 a.2.2) encArg encUnary := by
    have hT_arg : ComputableInPolyTime
        (fun a : (List Bool × List Bool) × ((ℕ × ℕ) × ℕ) =>
          validTfn pad a.1.1.length a.2.1.2 a.2.2) encArg encUnary := by
      dsimp only [validTfn]
      fun_prop
    have ht_arg : ComputableInPolyTime
        (fun a : (List Bool × List Bool) × ((ℕ × ℕ) × ℕ) => a.2.1.1) encArg encUnary := by
      fun_prop
    exact ComputableInPolyTime.unary_mul' hT_arg ht_arg
  have hPPT : IsPPTOn encArg encBool
      (fun a => (evalV a ·) <$> BitString.sampleList (mLen a.1.1.length a.2.1.1 a.2.1.2 a.2.2)) :=
    IsPPTOn.of_seeded hcount_in hevalV_poly
  refine ⟨mLen, evalV, hmLen_poly, hevalV_poly, htake, hPPT, fun n t ell k => ?_⟩
  classical
  let T : ℕ := Tfn n ell k
  let ε : ℝ := 1 / (2 * ((ell + 1 : ℕ) : ℝ))
  have hT_pos : 0 < T := by dsimp only [T, Tfn, validTfn]; positivity
  have hT_rpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ 2 * (ell + 1))
  let goodXP (x p : List Bool) (rV : List Bool) : Bool :=
    decide (((lam : ℝ) ≤ randProb p [] t x → evalV ((x, p), ((t, ell), k)) rV = true) ∧
      (randProb p [] t x < (lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ) →
        evalV ((x, p), ((t, ell), k)) rV = false))
  let badCode : Type := BitString n × Fin (2 * n + pad + 1) × BitString (2 * n + pad)
  let decodeX (c : badCode) : List Bool := List.ofFn c.1
  let decodeP (c : badCode) : List Bool := (List.ofFn c.2.2).take c.2.1.1
  let predOf (p x : List Bool) (r : List Bool) : Bool :=
    (condRandRunFor p [] r t).elim false (fun out => out == x)
  let tailBad (c : badCode) (rV : List Bool) : Bool :=
    decide (ε * (T : ℝ) ≤
      |(((BitString.listRows T t rV).countP (predOf (decodeP c) (decodeX c)) : ℕ) : ℝ) -
        randProb (decodeP c) [] t (decodeX c) * (T : ℝ)|)
  have htail_le : ∀ c : badCode,
      (((BitString.uniformList (T * t)).map (tailBad c)) true).toReal ≤
        (1 / 2 : ℝ) ^ (4 * n + 2 * pad + k + 4) := by
    intro c
    have hprob_eq :
        (((BitString.uniformList t).map (predOf (decodeP c) (decodeX c))) true).toReal =
          randProb (decodeP c) [] t (decodeX c) := by
      rw [randProb_eq]
      congr 1
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ri => ?_
      have hiff :
          (true = predOf (decodeP c) (decodeX c) ri) ↔
            (true = decide (condRandRunFor (decodeP c) [] ri t = some (decodeX c))) := by
        dsimp only [predOf]
        cases condRandRunFor (decodeP c) [] ri t with
        | none => simp
        | some out => by_cases h : out = decodeX c <;> simp [h]
      by_cases h1 : true = predOf (decodeP c) (decodeX c) ri
      · have h2 := hiff.mp h1
        simp only [h1.symm, h2.symm, ↓reduceIte]
      · have h2 : ¬ (true = decide (condRandRunFor (decodeP c) [] ri t = some (decodeX c))) :=
          fun hc => h1 (hiff.mpr hc)
        simp only [h1, h2, ↓reduceIte]
    have hch := listRows_additive_tail T t (predOf (decodeP c) (decodeX c)) hε0 hε1
    simp only [hprob_eq] at hch
    have hpow_arg : (T : ℝ) * ε ^ 2 / 8 = ((4 * n + 2 * pad + k + 5 : ℕ) : ℝ) := by
      have hT_r : (T : ℝ) =
          32 * ((ell + 1 : ℕ) : ℝ) ^ 2 * ((4 * n + 2 * pad + k + 5 : ℕ) : ℝ) := by
        dsimp only [T, Tfn, validTfn]; push_cast; ring
      have hl1 : ((ell + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [ε]
      rw [hT_r]
      field_simp [hl1]
      ring
    have hexp_le := two_mul_exp_neg_le_inv_two_pow (4 * n + 2 * pad + k + 4)
    rw [hpow_arg] at hch
    exact hch.trans (by simpa only [Nat.add_assoc] using hexp_le)
  have hgood_of_not_tail : ∀ rV : List Bool, rV.length = T * t →
      (∀ c : badCode, tailBad c rV = false) →
      ∀ x : List Bool, x.length = n → ∀ p : List Bool, p.length ≤ 2 * n + pad →
        goodXP x p rV = true := by
    intro rV hrV hnt x hx p hp
    obtain ⟨j, u, hpu⟩ := list_take_of_len_le hp
    let c : badCode := (BitString.ofList n x, j, u)
    have hcx : decodeX c = x := BitString.ofFn_ofList hx
    have hcp : decodeP c = p := hpu
    have hc_ok := hnt c
    simp only [tailBad, decide_eq_false_iff_not, not_le, hcx, hcp] at hc_ok
    have hdiff := abs_lt.mp hc_ok
    have hb_rpos : (0 : ℝ) < (bDen : ℝ) := Nat.cast_pos.mpr hb_pos
    have hl_rpos : (0 : ℝ) < ((ell + 1 : ℕ) : ℝ) := by positivity
    let cnt := (BitString.listRows T t rV).countP (predOf p x)
    have hevalV_iff : evalV ((x, p), ((t, ell), k)) rV = true ↔
        2 * (ell + 1) * aNum * T ≤ 2 * bDen * (ell + 1) * cnt + bDen * T := by
      dsimp only [evalV, validEvalV]
      rw [hx, show List.take (validTfn pad n ell k * t) rV = rV from List.take_of_length_le hrV.le]
      exact decide_eq_true_iff
    have hevalV_false_iff : evalV ((x, p), ((t, ell), k)) rV = false ↔
        ¬ (2 * (ell + 1) * aNum * T ≤ 2 * bDen * (ell + 1) * cnt + bDen * T) := by
      rw [← Bool.not_eq_true, hevalV_iff]
    simp only [goodXP, decide_eq_true_eq]
    constructor
    · intro hlam_le
      rw [hevalV_iff]
      have hreal_lo : (lam : ℝ) * (T : ℝ) - ε * (T : ℝ) < (cnt : ℝ) := by
        have := hdiff.1
        nlinarith [mul_le_mul_of_nonneg_right hlam_le hT_rpos.le]
      have hscale : (2 * ((ell + 1 : ℕ) : ℝ) * (aNum : ℝ) * (T : ℝ)) ≤
          2 * (bDen : ℝ) * ((ell + 1 : ℕ) : ℝ) * (cnt : ℝ) + (bDen : ℝ) * (T : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hreal_lo
          (show (0 : ℝ) < 2 * (bDen : ℝ) * ((ell + 1 : ℕ) : ℝ) by positivity)
        have hlhs_eq : 2 * (bDen : ℝ) * ((ell + 1 : ℕ) : ℝ) *
            ((lam : ℝ) * (T : ℝ) - ε * (T : ℝ)) =
            2 * ((ell + 1 : ℕ) : ℝ) * (aNum : ℝ) * (T : ℝ) - (bDen : ℝ) * (T : ℝ) := by
          dsimp only [ε]
          rw [ha_eq]
          field_simp [hb_rpos.ne', hl_rpos.ne']
        linarith
      exact_mod_cast hscale
    · intro hlam_lt
      rw [hevalV_false_iff]
      have hreal_hi : (cnt : ℝ) <
          ((lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ)) * (T : ℝ) + ε * (T : ℝ) := by
        have := hdiff.2
        have hm := mul_lt_mul_of_pos_right hlam_lt hT_rpos
        linarith
      have hscale : 2 * (bDen : ℝ) * ((ell + 1 : ℕ) : ℝ) * (cnt : ℝ) + (bDen : ℝ) * (T : ℝ) <
          2 * ((ell + 1 : ℕ) : ℝ) * (aNum : ℝ) * (T : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hreal_hi
          (show (0 : ℝ) < 2 * (bDen : ℝ) * ((ell + 1 : ℕ) : ℝ) by positivity)
        have hlhs_eq : 2 * (bDen : ℝ) * ((ell + 1 : ℕ) : ℝ) *
            (((lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ)) * (T : ℝ) + ε * (T : ℝ)) =
            2 * ((ell + 1 : ℕ) : ℝ) * (aNum : ℝ) * (T : ℝ) - (bDen : ℝ) * (T : ℝ) := by
          dsimp only [ε]
          rw [ha_eq]
          field_simp [hb_rpos.ne', hl_rpos.ne']
          ring
        linarith
      intro hle_nat
      have hle_real : 2 * ((ell + 1 : ℕ) : ℝ) * (aNum : ℝ) * (T : ℝ) ≤
          2 * (bDen : ℝ) * ((ell + 1 : ℕ) : ℝ) * (cnt : ℝ) + (bDen : ℝ) * (T : ℝ) := by
        exact_mod_cast hle_nat
      linarith
  let allGood (rV : List Bool) : Bool :=
    decide (∀ x : List Bool, x.length = n → ∀ p : List Bool, p.length ≤ 2 * n + pad →
      goodXP x p rV = true)
  have hallGood_compl :
      (((BitString.uniformList (T * t)).map fun rV => !allGood rV) true).toReal =
        1 - (((BitString.uniformList (T * t)).map allGood) true).toReal := by
    rw [Probability.PMF.map_not_true,
      ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hbad_union :
      ((BitString.uniformList (T * t)).map fun rV => !allGood rV) true ≤
        ∑ c : badCode, ((BitString.uniformList (T * t)).map (tailBad c)) true := by
    rw [PMF.map_apply]
    simp_rw [PMF.map_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun rV => ?_
    by_cases hrV : rV ∈ (BitString.uniformList (T * t)).support
    · have hrV_len : rV.length = T * t := BitString.length_of_mem_support_uniformList hrV
      by_cases hg : allGood rV = true
      · simp [hg]
      · have hex : ∃ c : badCode, tailBad c rV = true := by
          by_contra hnone
          push Not at hnone
          have hall : ∀ c, tailBad c rV = false := fun c =>
            Bool.eq_false_iff.mpr (hnone c)
          exact hg (decide_eq_true (hgood_of_not_tail rV hrV_len hall))
        rcases hex with ⟨c0, hc0⟩
        have hg_f : (!allGood rV) = true := by simp [hg]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ c0))
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd hc0.symm h2
        · exact absurd hg_f.symm h1
        · exact absurd hg_f.symm h1
    · have h0 : BitString.uniformList (T * t) rV = 0 := (PMF.apply_eq_zero_iff _ _).mpr hrV
      simp [h0]
  have hbad_real :
      (((BitString.uniformList (T * t)).map fun rV => !allGood rV) true).toReal ≤
        1 / (2 : ℝ) ^ k := by
    have hsum_top : (∑ c : badCode, ((BitString.uniformList (T * t)).map (tailBad c)) true) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun c _ => PMF.apply_ne_top _ _
    have hto := (ENNReal.toReal_mono hsum_top hbad_union).trans_eq
      (ENNReal.toReal_sum fun c _ => PMF.apply_ne_top _ _)
    have hsum_le :
        (∑ c : badCode, (((BitString.uniformList (T * t)).map (tailBad c)) true).toReal) ≤
          (Fintype.card badCode : ℝ) * (1 / 2 : ℝ) ^ (4 * n + 2 * pad + k + 4) := by
      calc (∑ c : badCode, (((BitString.uniformList (T * t)).map (tailBad c)) true).toReal)
          ≤ ∑ _c : badCode, (1 / 2 : ℝ) ^ (4 * n + 2 * pad + k + 4) :=
            Finset.sum_le_sum fun c _ => htail_le c
        _ = (Fintype.card badCode : ℝ) * (1 / 2 : ℝ) ^ (4 * n + 2 * pad + k + 4) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_le : Fintype.card badCode ≤ 2 ^ (4 * n + 2 * pad + 2) := by
      have hcard_eq : Fintype.card badCode = 2 ^ n * ((2 * n + pad + 1) * 2 ^ (2 * n + pad)) := by
        simp [badCode, Fintype.card_prod, BitString]
      have h2n : 2 * n + pad + 1 ≤ 2 ^ (n + pad + 1) :=
        (by omega : 2 * n + pad + 1 ≤ 2 * (n + pad) + 1).trans (two_mul_n_add_one_le_pow (n + pad))
      rw [hcard_eq]
      calc 2 ^ n * ((2 * n + pad + 1) * 2 ^ (2 * n + pad))
          ≤ 2 ^ n * (2 ^ (n + pad + 1) * 2 ^ (2 * n + pad)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2n)
        _ = 2 ^ (4 * n + 2 * pad + 1) := by rw [← pow_add, ← pow_add]; ring_nf
        _ ≤ 2 ^ (4 * n + 2 * pad + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hcard_r : (Fintype.card badCode : ℝ) ≤ (2 : ℝ) ^ (4 * n + 2 * pad + 2) := by
      exact_mod_cast hcard_le
    have hprod_le : (2 : ℝ) ^ (4 * n + 2 * pad + 2) *
        (1 / 2 : ℝ) ^ (4 * n + 2 * pad + k + 4) ≤ 1 / (2 : ℝ) ^ k := by
      have hexp : 4 * n + 2 * pad + k + 4 = (4 * n + 2 * pad + 2) + (k + 2) := by omega
      rw [hexp, show (1 / 2 : ℝ) ^ (4 * n + 2 * pad + 2 + (k + 2)) =
          (1 / 2 : ℝ) ^ (4 * n + 2 * pad + 2) * (1 / 2 : ℝ) ^ (k + 2) from pow_add _ _ _]
      have hmul : (2 : ℝ) ^ (4 * n + 2 * pad + 2) *
          ((1 / 2 : ℝ) ^ (4 * n + 2 * pad + 2) * (1 / 2 : ℝ) ^ (k + 2)) =
          1 / (2 : ℝ) ^ k / (2 : ℝ) ^ 2 := by
        rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
          one_pow, one_mul, one_div_pow, pow_add, div_div, mul_comm ((2 : ℝ) ^ k)]
      rw [hmul, div_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega : k ≤ k + 2))
    exact hto.trans
      (hsum_le.trans ((mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans hprod_le))
  have hgoal_eq :
      ((BitString.uniformList (T * t)).map allGood) true =
        ((BitString.uniformList (mLen n t ell k)).map fun rV =>
          decide (∀ x : List Bool, x.length = n → ∀ p : List Bool, p.length ≤ 2 * n + pad →
            ((lam : ℝ) ≤ randProb p [] t x → evalV ((x, p), ((t, ell), k)) rV = true) ∧
            (randProb p [] t x < (lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ) →
              evalV ((x, p), ((t, ell), k)) rV = false))) true := by
    change ((BitString.uniformList (T * t)).map allGood) true =
      ((BitString.uniformList (T * t)).map fun rV => _) true
    congr 2
    ext rV
    dsimp only [allGood, goodXP]
    simp only [decide_eq_true_eq]
  rw [← hgoal_eq]
  linarith

/-- **Proposition (`l:valid`, `sec_avghardness.tex:23-32`)**:
for every rational `lam ∈ [0, 1) ∩ ℚ`, there exists a uniform strict PPT algorithm `V` (with
explicit polytime seed-length function `mLen` and deterministic polytime evaluator `evalV`) such
that for all `n, t, ell, k : ℕ`, with probability at least `1 - 1 / 2^k` over `r_V`, for EVERY
`x ∈ {0, 1}^n` and EVERY randomized program `Π ∈ {0, 1}^{≤ 2n}`:
1. `lam ≤ randProb Π [] t x → V(x, Π, 1^t, 1^ℓ, 1^k; r_V) = true`, and
2. `randProb Π [] t x < lam - 1 / (ell + 1) → V(x, Π, 1^t, 1^ℓ, 1^k; r_V) = false`. -/
theorem lemma_validVerifier (lam : ℚ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ (mLen : ℕ → ℕ → ℕ → ℕ → ℕ)
      (evalV : ((List Bool × List Bool) × ((ℕ × ℕ) × ℕ)) → List Bool → Bool),
      ComputableInPolyTime (fun a : (ℕ × ℕ) × (ℕ × ℕ) => mLen a.1.1 a.1.2 a.2.1 a.2.2)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary ∧
      ComputableInPolyTime (fun qr => evalV qr.1 qr.2)
        (encPair
          (encPair (encPair encBits encBits) (encPair (encPair encUnary encUnary) encUnary))
          encBits)
        encBool ∧
      (∀ x p t ell k r,
        evalV ((x, p), ((t, ell), k)) r =
          evalV ((x, p), ((t, ell), k)) (r.take (mLen x.length t ell k))) ∧
      IsPPTOn (encPair (encPair encBits encBits) (encPair (encPair encUnary encUnary) encUnary))
        encBool
        (fun a => (evalV a ·) <$> BitString.sampleList (mLen a.1.1.length a.2.1.1 a.2.1.2 a.2.2)) ∧
      ∀ n t ell k : ℕ,
        1 - 1 / (2 : ℝ) ^ k ≤
          (((BitString.uniformList (mLen n t ell k)).map fun rV =>
            @decide (∀ x : List Bool, x.length = n → ∀ p : List Bool, p.length ≤ 2 * n →
              ((lam : ℝ) ≤ randProb p [] t x → evalV ((x, p), ((t, ell), k)) rV = true) ∧
              (randProb p [] t x < (lam : ℝ) - 1 / ((ell + 1 : ℕ) : ℝ) →
                evalV ((x, p), ((t, ell), k)) rV = false))
              (Classical.propDecidable _)) true).toReal := by
  simpa using lemma_validVerifier_pad 0 lam hlam0 hlam1

/-! ### Section 2: Liu–Pass direction (`Lemma \ref{l:liu-pass}`, `sec_avghardness.tex:9-11`) -/

theorem card_filter_rkAt_le {m s t : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ((Finset.univ : Finset (BitString m)).filter fun u =>
      rkAt lam t (List.ofFn u) ≤ s).card ≤
      Nat.floor (1 / lam) * 2 ^ (s + 1) := by
  classical
  let A : Finset (BitString m) :=
    Finset.univ.filter fun u => rkAt lam t (List.ofFn u) ≤ s
  have hcover : ∀ u ∈ A, ∃ p : List Bool,
      p.length ≤ s ∧ lam ≤ randProb p [] t (List.ofFn u) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hrk : rkAt lam t (List.ofFn u) ≤ s := hu.2
    rw [rkAt_eq] at hrk
    exact condRKAt_le_natCast_iff.mp hrk
  let fMap : BitString m → BitString (s + 1) := fun u =>
    if hu : u ∈ A then encodeShortBitString s (hcover u hu).choose else fun _ => false
  have hfiber : ∀ w : BitString (s + 1),
      (A.filter fun u => fMap u = w).card ≤ Nat.floor (1 / lam) := by
    intro w
    let F := A.filter fun u => fMap u = w
    by_cases hF_ne : F.Nonempty
    · obtain ⟨u0, hu0⟩ := hF_ne
      rw [Finset.mem_filter] at hu0
      let prog := (hcover u0 hu0.1).choose
      have hprog_len : prog.length ≤ s := (hcover u0 hu0.1).choose_spec.1
      have hsum_le1 : ∑ u ∈ F, randProb prog [] t (List.ofFn u) ≤ 1 := by
        have hunif_sum : ∀ x : BitString m,
            randProb prog [] t (List.ofFn x) =
              (∑ r : BitString t,
                if condRandRunFor prog [] (List.ofFn r) t = some (List.ofFn x)
                then (1 : ℝ) else 0) / (2 : ℝ) ^ t := by
          intro x
          rw [randProb_eq]
          unfold BitString.uniformList
          rw [PMF.map_comp, PMF.map_apply,
            ENNReal.tsum_toReal_eq (fun _ => by split_ifs <;> simp),
            tsum_fintype]
          simp only [Function.comp_apply]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hc : condRandRunFor prog [] (List.ofFn r) t = some (List.ofFn x)
          · simp [hc, PMF.uniformOfFintype_apply]
          · simp [hc]
        have hdouble :
            ∑ u ∈ F, ∑ r : BitString t,
              (if condRandRunFor prog [] (List.ofFn r) t = some (List.ofFn u)
               then (1 : ℝ) else 0) ≤
              (2 : ℝ) ^ t := by
          rw [Finset.sum_comm]
          calc ∑ r : BitString t, ∑ u ∈ F,
                (if condRandRunFor prog [] (List.ofFn r) t = some (List.ofFn u)
                 then (1 : ℝ) else 0)
              ≤ ∑ _r : BitString t, (1 : ℝ) := by
                refine Finset.sum_le_sum fun r _ => ?_
                rcases hrun : condRandRunFor prog [] (List.ofFn r) t with _ | out
                · simp
                · by_cases hx : out.length = m
                  · let uStar : BitString m := BitString.ofList m out
                    have huStar : List.ofFn uStar = out := BitString.ofFn_ofList hx
                    by_cases hu_mem : uStar ∈ F
                    · rw [Finset.sum_eq_single_of_mem uStar hu_mem]
                      · split_ifs <;> norm_num
                      · intro u _ hne
                        have hne_out : some out ≠ some (List.ofFn u) := fun heq =>
                          hne (List.ofFn_injective (huStar.trans (Option.some.inj heq)).symm)
                        simp [hne_out]
                    · rw [Finset.sum_eq_zero]
                      · norm_num
                      · intro u hu
                        have hne : u ≠ uStar := fun h => hu_mem (h ▸ hu)
                        have hne_out : some out ≠ some (List.ofFn u) := fun heq =>
                          hne (List.ofFn_injective (huStar.trans (Option.some.inj heq)).symm)
                        simp [hne_out]
                  · rw [Finset.sum_eq_zero]
                    · norm_num
                    · intro u _
                      have hne_out : some out ≠ some (List.ofFn u) := fun heq =>
                        hx (by have := Option.some.inj heq; rw [this, List.length_ofFn])
                      simp [hne_out]
            _ = (2 : ℝ) ^ t := by simp [BitString]
        simp_rw [hunif_sum, ← Finset.sum_div]
        rw [div_le_one (by positivity)]
        exact hdouble
      have hmul_le : (F.card : ℝ) * lam ≤ ∑ u ∈ F, randProb prog [] t (List.ofFn u) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.mem_filter] at hu
        have hu_len := (hcover u hu.1).choose_spec.1
        have henc : encodeShortBitString s (hcover u hu.1).choose =
            encodeShortBitString s prog := by
          have h1 : fMap u = w := hu.2
          have h2 : fMap u0 = w := hu0.2
          have hf1 : fMap u = encodeShortBitString s (hcover u hu.1).choose := by
            dsimp only [fMap]
            simp only [hu.1, ↓reduceDIte]
          have hf2 : fMap u0 = encodeShortBitString s prog := by
            dsimp only [fMap, prog]
            simp only [hu0.1, ↓reduceDIte]
          exact hf1.symm.trans (h1.trans (h2.symm.trans hf2))
        have hpeq : (hcover u hu.1).choose = prog :=
          encodeShortBitString_inj hu_len hprog_len henc
        have hspec := (hcover u hu.1).choose_spec.2
        rwa [hpeq] at hspec
      have hdiv : (F.card : ℝ) ≤ 1 / lam := (le_div_iff₀ hlam).mpr (hmul_le.trans hsum_le1)
      exact Nat.le_floor hdiv
    · have hF_eq : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF_ne
      change F.card ≤ Nat.floor (1 / lam)
      rw [hF_eq]
      simp
  have hcardA : A.card = ∑ w : BitString (s + 1), (A.filter fun u => fMap u = w).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fMap) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  rw [hcardA]
  calc ∑ w : BitString (s + 1), (A.filter fun u => fMap u = w).card
      ≤ ∑ _w : BitString (s + 1), Nat.floor (1 / lam) := Finset.sum_le_sum fun w _ => hfiber w
    _ = Nat.floor (1 / lam) * 2 ^ (s + 1) := by
        simp [Finset.sum_const, BitString, mul_comm]

theorem prob_uniformList_rkAt_le {m s t : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    (((BitString.uniformList m).map fun x =>
      decide (rkAt lam t x ≤ s)) true).toReal ≤
      (Nat.floor (1 / lam) : ℝ) * (2 : ℝ) ^ ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  unfold BitString.uniformList
  rw [PMF.map_comp, PMF.map_apply,
    ENNReal.tsum_toReal_eq (fun _ => by split_ifs <;> simp), tsum_fintype]
  simp only [Function.comp_apply]
  have hsum :
      ∑ x : BitString m,
        (if true = decide (rkAt lam t (List.ofFn x) ≤ s) then
          PMF.uniformOfFintype (Fin m → Bool) x else 0).toReal =
      (((Finset.univ : Finset (BitString m)).filter fun u =>
        rkAt lam t (List.ofFn u) ≤ s).card : ℝ) / (2 : ℝ) ^ m := by
    calc ∑ x : BitString m,
          (if true = decide (rkAt lam t (List.ofFn x) ≤ s) then
            PMF.uniformOfFintype (Fin m → Bool) x else 0).toReal
        = ∑ u : BitString m,
            if rkAt lam t (List.ofFn u) ≤ s then ((2 : ℝ) ^ m)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : rkAt lam t (List.ofFn u) ≤ s
          · simp [hu, PMF.uniformOfFintype_apply]
          · simp [hu]
      _ = (((Finset.univ : Finset (BitString m)).filter fun u =>
            rkAt lam t (List.ofFn u) ≤ s).card : ℝ) / (2 : ℝ) ^ m := by
          simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hdiv :
      (((Finset.univ : Finset (BitString m)).filter fun u =>
        rkAt lam t (List.ofFn u) ≤ s).card : ℝ) / (2 : ℝ) ^ m ≤
      (Nat.floor (1 / lam) : ℝ) * (2 : ℝ) ^ ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Real.rpow_natCast]
    exact_mod_cast card_filter_rkAt_le (m := m) (s := s) (t := t) hlam
  convert hsum.le.trans hdiv

/-- **Lemma (`l:liu-pass`, `sec_avghardness.tex:9-11`)**:
if `(2/3)-MINrKT` is easy on average over the uniform distribution (M2a polynomial-threshold form),
then infinitely-often one-way functions do not exist (`¬ ∃ F, IOOneWay F`). -/
theorem lemma_liuPassMinRKT
    (hAvg : ∃ (c d : ℕ)
      (A : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ → ProbComp Bool),
      IsPPTOn
        (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encUnary)
        encBool A ∧
      ∀ n s ell k t : ℕ, c * (n + k + 2) ^ d ≤ t →
        1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
          (((BitString.uniformList n).bind fun x =>
            (ProbComp.eval (A ((((x, s), t), ell), k))).map fun ans =>
              @decide (DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t ell ans)
                (Classical.propDecidable _)) true).toReal) :
    ¬ ∃ F : List Bool → List Bool, IOOneWay F := by
  classical
  rintro ⟨F, hF⟩
  obtain ⟨G, I, α, hI_inf, hG_poly, hG_len, E, hE, hG_sec, hG_ent⟩ := hF.exists_ioCondEPPRG 2 3
  obtain ⟨cA, dA, A, hA_ppt, hA_acc⟩ := hAvg
  let truncG : List Bool × List Bool → List Bool := fun wy =>
    (G wy.1).take ((G wy.1).length - 1)
  have htruncG_poly : ComputableInPolyTime truncG (encPair encBits encBits) encBits := by
    have hw : ComputableInPolyTime (fun wy : List Bool × List Bool => wy.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst encBits encBits
    have hGw := hG_poly.comp hw
    exact ComputableInPolyTime.bitsTakeWithInput hGw
      (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.length_bits.comp hGw)
        (ComputableInPolyTime.const 1))
  obtain ⟨pG, hdr, hpG_ge, hpG_mono, hpG_run⟩ := exists_condRandRunFor_of_boundedPrefix
    (F := fun wyr => truncG wyr.1) (cap := fun _ => 0)
    (ComputableInPolyTime.const 0)
    (htruncG_poly.comp (ComputableInPolyTime.fst (encPair encBits encBits) encBits))
    (fun _ _ => rfl)
  let mLen : ℕ → ℕ := fun n => n + 3 * Nat.log 2 n - 1
  let sThr : ℕ → ℕ := fun n => mLen n - (2 * Nat.log 2 n + 5)
  let kErr : ℕ → ℕ := fun n => 16 * (mLen n + 1) ^ (α + 5)
  let tBound : ℕ → ℕ := fun n => cA * (mLen n + kErr n + 2) ^ dA + pG.eval n
  let dist : Distinguisher := fun n y =>
    A ((((y.take (mLen n), sThr n), tBound n), 3), kErr n)
  have hdist_ppt : IsPPT encBool dist := by
    have hn : ComputableInPolyTime (fun ny : ℕ × List Bool => ny.1)
        (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
    have hy : ComputableInPolyTime (fun ny : ℕ × List Bool => ny.2)
        (encPair encUnary encBits) encBits := ComputableInPolyTime.snd encUnary encBits
    have hm : ComputableInPolyTime (fun ny : ℕ × List Bool => mLen ny.1)
        (encPair encUnary encBits) encUnary := by
      dsimp only [mLen]
      fun_prop
    have hs : ComputableInPolyTime (fun ny : ℕ × List Bool => sThr ny.1)
        (encPair encUnary encBits) encUnary := by
      dsimp only [sThr]
      fun_prop
    have hk : ComputableInPolyTime (fun ny : ℕ × List Bool => kErr ny.1)
        (encPair encUnary encBits) encUnary := by
      dsimp only [kErr]
      fun_prop
    have ht : ComputableInPolyTime (fun ny : ℕ × List Bool => tBound ny.1)
        (encPair encUnary encBits) encUnary := by
      dsimp only [tBound]
      have h1 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const cA)
        ((ComputableInPolyTime.unary_pow dA).comp
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hm hk)
            (ComputableInPolyTime.const 2)))
      exact ComputableInPolyTime.unary_add' h1 ((ComputableInPolyTime.unary_eval pG).comp hn)
    have htake := ComputableInPolyTime.bitsTakeWithInput hy hm
    exact hA_ppt.preprocess
      ((((htake.prod hs).prod ht).prod (ComputableInPolyTime.const 3)).prod hk)
  have hsec := hG_sec dist hdist_ppt
  have hev : ∀ᶠ n : ℕ in atTop, n ∈ I →
      1 / (mLen n : ℝ) - 1 / ((mLen n + 1 : ℕ) : ℝ) ^ 2 - 3 / (2 * (n : ℝ) ^ 2) ≤ 0 := by
    filter_upwards [hsec, hG_ent, eventually_ge_atTop 12,
      Nat.eventually_le_log (hdr.length + 7) Nat.one_lt_two,
      Nat.eventually_add_mul_log_le 4 α Nat.one_lt_two,
      Nat.eventually_add_mul_log_le 0 3 Nat.one_lt_two] with
      n hn_sec hn_ent hn12 hlog_hdr hlog_α hlog_3 hnI
    have hn_pos : 0 < n := by omega
    have hm_ge_n : n ≤ mLen n := by
      have : 1 ≤ Nat.log 2 n := by omega
      dsimp only [mLen]; omega
    have hm_pos : 1 ≤ mLen n := by omega
    have hs_ge_seed : n + hdr.length ≤ sThr n := by
      dsimp only [sThr, mLen]; omega
    have hm_sub_s : sThr n + 2 + (2 * Nat.log 2 n + 3) = mLen n := by
      dsimp only [sThr, mLen]; omega
    have hm_le_full : mLen n ≤ n + 3 * Nat.log 2 n := by dsimp only [mLen]; omega
    let m : ℕ := mLen n
    let s : ℕ := sThr n
    let k : ℕ := kErr n
    let t : ℕ := tBound n
    have ht_ge_A : cA * (m + k + 2) ^ dA ≤ t := Nat.le_add_right _ _
    have ht_ge_G : pG.eval n ≤ t := Nat.le_add_left _ _
    let runA (x : List Bool) : PMF Bool :=
      ProbComp.eval (A ((((x, s), t), 3), k))
    have hA_correct := hA_acc m s 3 k t ht_ge_A
    have hA_err_unif :
        (((BitString.uniformList m).bind fun x =>
          (runA x).map fun ans =>
            decide (¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) true).toReal ≤
          1 / ((k + 1 : ℕ) : ℝ) := by
      have hcomp :
          ((BitString.uniformList m).bind fun x =>
            (runA x).map fun ans =>
              decide (¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) =
          ((BitString.uniformList m).bind fun x =>
            (runA x).map fun ans =>
              !decide (DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) := by
        refine congrArg (PMF.bind _) (funext fun x => ?_)
        refine congrArg (fun f => (runA x).map f) (funext fun ans => ?_)
        simp
      have hnot :
          ((BitString.uniformList m).bind fun x =>
            (runA x).map fun ans =>
              !decide (DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) =
          (((BitString.uniformList m).bind fun x =>
            (runA x).map fun ans =>
              decide (DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)).map (!·)) := by
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun x => ?_)
        rw [PMF.map_comp]
        rfl
      have hmap_not : ∀ q : PMF Bool, (q.map (!·)) true = 1 - q true := fun q => by
        simpa [PMF.map_id] using Cslib.Probability.PMF.map_not_true q id
      rw [hcomp, hnot, hmap_not,
        ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith
    have hUnif_dist :
        ((BitString.uniformList (n + 3 * Nat.log 2 n)).bind fun y =>
          ProbComp.eval (dist n y)) =
        (BitString.uniformList m).bind runA := by
      have htake_unif :
          (BitString.uniformList (n + 3 * Nat.log 2 n)).map (List.take m) =
            BitString.uniformList m := BitString.uniformList_take hm_le_full
      rw [← htake_unif, PMF.bind_map]
      rfl
    have hUnif_true_le :
        (((BitString.uniformList (n + 3 * Nat.log 2 n)).bind fun y =>
          ProbComp.eval (dist n y)) true).toReal ≤
          1 / (2 * (n : ℝ) ^ 2) + 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [hUnif_dist]
      have hno_count :
          (((BitString.uniformList m).map fun x =>
            decide (rkAt (5 / 12 : ℝ) t x ≤ s)) true).toReal ≤
            1 / (2 * (n : ℝ) ^ 2) := by
        have hcnt := prob_uniformList_rkAt_le (m := m) (s := s) (t := t)
          (lam := (5 / 12 : ℝ)) (by norm_num)
        have hfl : Nat.floor (1 / (5 / 12 : ℝ)) = 2 := by
          rw [Nat.floor_eq_iff (by norm_num)]
          norm_num
        rw [hfl] at hcnt
        have hpow_le : (2 : ℝ) * (2 : ℝ) ^ ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤
            1 / (2 * (n : ℝ) ^ 2) := by
          have hexp : (2 : ℝ) * (2 : ℝ) ^ ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m =
              1 / (2 : ℝ) ^ (2 * Nat.log 2 n + 3) := by
            have h2s : (2 : ℝ) * (2 : ℝ) ^ ((s + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (s + 2) := by
              rw [Real.rpow_natCast, pow_succ']
              ring
            dsimp only [m]
            rw [h2s, ← hm_sub_s, pow_add (2 : ℝ) (sThr n + 2), div_mul_eq_div_div,
              div_self (by positivity : (2 : ℝ) ^ (s + 2) ≠ 0)]
          rw [hexp]
          have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
          have hsq : 2 * n ^ 2 ≤ 2 ^ (2 * Nat.log 2 n + 3) := by
            calc 2 * n ^ 2 = 2 * (n * n) := by ring
              _ ≤ 2 * (2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn_lt.le hn_lt.le)
              _ = 2 ^ (2 * Nat.log 2 n + 3) := by rw [← pow_add, ← pow_succ']; congr 1; omega
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hsq)
        exact hcnt.trans (by simpa using hpow_le)
      have hbind_le :
          ((BitString.uniformList m).bind runA) true ≤
            ((BitString.uniformList m).map fun x => decide (rkAt (5 / 12 : ℝ) t x ≤ s)) true +
            ((BitString.uniformList m).bind fun x =>
              (runA x).map fun ans =>
                decide (¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) true := by
        rw [PMF.bind_apply, PMF.map_apply, PMF.bind_apply, ← tsum_add]
        refine tsum_le_tsum fun x => ?_
        by_cases hrk : rkAt (5 / 12 : ℝ) t x ≤ s
        · split_ifs
          · calc BitString.uniformList m x * runA x true
                ≤ BitString.uniformList m x * 1 := by gcongr; exact PMF.coe_le_one _ _
              _ = BitString.uniformList m x := mul_one _
              _ ≤ BitString.uniformList m x + _ := le_self_add
          · rename_i hne
            exact absurd (decide_eq_true hrk).symm hne
        · split_ifs
          · rename_i hbad
            exact absurd (of_decide_eq_true hbad.symm) hrk
          · rw [zero_add]
            have hno : MinRKTNo ((2 : ℚ) / 3 : ℝ) x s t 3 := by
              rw [MinRKTNo_iff]
              push Not at hrk
              convert hrk using 2
              norm_num
            have hmap_le : runA x true ≤
                ((runA x).map fun ans =>
                  decide (¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) true := by
              rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
              have hfalse_dec : ¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 true := fun h => by
                have := h.2 hno
                cases this
              refine le_trans ?_ le_self_add
              rw [decide_eq_true hfalse_dec]
              split_ifs
              · exact le_rfl
              · contradiction
            gcongr
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hbind_le
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hto
      linarith
    let pFull : PMF (BitString (n + 3 * Nat.log 2 n)) :=
      (PMF.uniformOfFinset (E n) (hE n)).map fun x =>
        BitString.ofList (n + 3 * Nat.log 2 n) (G (List.ofFn x))
    let pGDist : PMF (BitString m) :=
      pFull.map fun y => BitString.ofList m ((List.ofFn y).take m)
    have hpG_map :
        pGDist.map List.ofFn =
          (((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).map (List.take m) := by
      simp only [pGDist, pFull, PMF.map_comp, Function.comp_def]
      congr 1 with x : 1
      have hlen_Gx : (G (List.ofFn x)).length = n + 3 * Nat.log 2 n := by
        simpa using hG_len (List.ofFn x)
      rw [BitString.ofFn_ofList hlen_Gx,
        BitString.ofFn_ofList (by rw [List.length_take, hlen_Gx]; exact Nat.min_eq_left hm_le_full)]
    have hReal_dist :
        ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).bind fun y =>
          ProbComp.eval (dist n y)) =
        pGDist.bind fun u => runA (List.ofFn u) := by
      have hcomp :
          ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).bind fun y =>
            ProbComp.eval (dist n y)) =
          ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).map (List.take m)).bind
            runA := by
        conv_rhs => rw [PMF.bind_map]
        rfl
      rw [hcomp, ← hpG_map, PMF.bind_map]
      rfl
    set B : ℝ := (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) - 1 with hB_def
    have hB3 : 3 ≤ B := by
      have hlog_real : 4 + (α : ℝ) * (Nat.log 2 n : ℝ) ≤ n := by exact_mod_cast hlog_α
      linarith
    have hent_pG : B ≤ PMF.entropy pGDist := by
      have htake := entropy_ofList_take_ge hm_le_full pFull
      have hsub : (((n + 3 * Nat.log 2 n) - m : ℕ) : ℝ) = 1 := by
        exact_mod_cast (by dsimp only [m, mLen]; omega : n + 3 * Nat.log 2 n - m = 1)
      have hn_ent' : (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) ≤ PMF.entropy pFull := hn_ent hnI
      linarith
    let S : Finset (BitString m) :=
      Finset.univ.filter fun u => (pGDist u).toReal ≤ (2 : ℝ) ^ (-(B - 3))
    have hS_mass : 1 / (m : ℝ) ≤ ∑ u ∈ S, (pGDist u).toReal :=
      sum_filter_mass_le_ge_of_entropy_ge hm_pos pGDist hB3 hent_pG
    have hpG_yes : ∀ u ∈ pGDist.support,
        MinRKTYes ((2 : ℚ) / 3 : ℝ) (List.ofFn u) s t 3 := by
      intro u hu
      have hu' : List.ofFn u ∈ (pGDist.map List.ofFn).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨u, hu, rfl⟩
      rw [hpG_map] at hu'
      rw [PMF.mem_support_map_iff] at hu'
      rcases hu' with ⟨yfull, hyfull, hwu⟩
      rw [PMF.mem_support_map_iff] at hyfull
      rcases hyfull with ⟨seedL, hseedL, rfl⟩
      rw [PMF.mem_support_map_iff] at hseedL
      rcases hseedL with ⟨seed, -, rfl⟩
      have hlen_seed : (G (List.ofFn seed)).length = n + 3 * Nat.log 2 n := by
        simpa using hG_len (List.ofFn seed)
      have htake_eq : truncG (List.ofFn seed, []) = List.ofFn u := by
        dsimp only [truncG]
        rw [hlen_seed]
        exact hwu
      have hrand1 : randProb (hdr ++ List.ofFn seed) [] t (List.ofFn u) = 1 := by
        rw [randProb_eq]
        have hrun_all : ∀ r : List Bool,
            condRandRunFor (hdr ++ List.ofFn seed) [] r t = some (List.ofFn u) := fun r => by
          rw [hpG_run (List.ofFn seed) [] r t (by simpa using ht_ge_G), htake_eq]
        simp [hrun_all]
      have hrk_le : rkAt ((2 : ℚ) / 3 : ℝ) t (List.ofFn u) ≤ (hdr ++ List.ofFn seed).length :=
        condRKAt_le_length (by rw [hrand1]; norm_num)
      have hlen_le : (hdr ++ List.ofFn seed).length ≤ s := by
        simp only [List.length_append, List.length_ofFn]; omega
      exact hrk_le.trans (Nat.cast_le.mpr hlen_le)
    let errOf (x : List Bool) : ℝ :=
      (((runA x).map fun ans =>
        decide (¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) true).toReal
    have herr_sum :
        ∑ u ∈ S, (pGDist u).toReal * (1 - ((runA (List.ofFn u)) true).toReal) ≤
          1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      have hpoint : ∀ u ∈ S,
          (pGDist u).toReal * (1 - ((runA (List.ofFn u)) true).toReal) ≤
            (2 : ℝ) ^ (-(B - 3)) * errOf (List.ofFn u) := by
        intro u hu
        by_cases hu_supp : u ∈ pGDist.support
        · have hyes := hpG_yes u hu_supp
          have h1sub : 1 - ((runA (List.ofFn u)) true).toReal =
              ((runA (List.ofFn u)) false).toReal := by
            have hsum := PMF.sum_toReal (runA (List.ofFn u))
            rw [Fintype.sum_bool] at hsum
            linarith
          have hfalse_le : ((runA (List.ofFn u)) false).toReal ≤ errOf (List.ofFn u) := by
            refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
            rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
            have hnot_dec : ¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) (List.ofFn u) s t 3 false :=
              fun h => by have := h.1 hyes; cases this
            simp only [hnot_dec, not_false_eq_true]
            exact le_add_self
          have hle_mass : (pGDist u).toReal ≤ (2 : ℝ) ^ (-(B - 3)) := (Finset.mem_filter.mp hu).2
          exact mul_le_mul hle_mass (h1sub ▸ hfalse_le)
            (sub_nonneg.mpr (PMF.toReal_apply_le_one _ _)) (by positivity)
        · have h0 : pGDist u = 0 := (PMF.apply_eq_zero_iff _ _).mpr hu_supp
          simp only [h0, ENNReal.toReal_zero, zero_mul]
          exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
      have hsum_univ :
          ∑ u : BitString m, errOf (List.ofFn u) =
            (2 : ℝ) ^ m * (((BitString.uniformList m).bind fun x =>
              (runA x).map fun ans =>
                decide (¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) true).toReal := by
        have hbind :
            (((BitString.uniformList m).bind fun x =>
              (runA x).map fun ans =>
                decide (¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) true).toReal =
            ((2 : ℝ) ^ m)⁻¹ * ∑ u : BitString m, errOf (List.ofFn u) := by
          simp only [BitString.uniformList, PMF.bind_map, bind_apply_toReal, Function.comp_apply,
            PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ← Finset.mul_sum]
          have hcard : ((Fintype.card (BitString m) : ℝ≥0∞)).toReal = (2 : ℝ) ^ m := by
            simp [BitString]
          rw [hcard]
        rw [hbind]
        field_simp
      have hexp_eq : (m : ℝ) - (B - 3) = (((3 + α) * Nat.log 2 n + 3 : ℕ) : ℝ) := by
        have hm_r : (m : ℝ) = (n : ℝ) + 3 * (Nat.log 2 n : ℝ) - 1 := by
          have : m + 1 = n + 3 * Nat.log 2 n := by dsimp only [m, mLen]; omega
          have h1 : (m : ℝ) + 1 = (n : ℝ) + 3 * (Nat.log 2 n : ℝ) := by exact_mod_cast this
          linarith
        dsimp only [B]
        push_cast
        linarith
      have hexp_le : (2 : ℝ) ^ ((m : ℝ) - (B - 3)) ≤ 8 * ((m + 1 : ℕ) : ℝ) ^ (3 + α) := by
        rw [hexp_eq, Real.rpow_natCast]
        have hpow_nat : 2 ^ ((3 + α) * Nat.log 2 n + 3) ≤ 8 * (m + 1) ^ (3 + α) := by
          have hlog_pow : 2 ^ Nat.log 2 n ≤ m + 1 :=
            (Nat.pow_log_le_self 2 hn_pos.ne').trans (by omega)
          calc 2 ^ ((3 + α) * Nat.log 2 n + 3)
              = 8 * (2 ^ Nat.log 2 n) ^ (3 + α) := by
                rw [pow_add, mul_comm (3 + α), pow_mul, mul_comm]; rfl
            _ ≤ 8 * (m + 1) ^ (3 + α) :=
                Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hlog_pow _)
        exact_mod_cast hpow_nat
      have hk_den : 16 * ((m + 1 : ℕ) : ℝ) ^ (3 + α + 2) ≤ ((k + 1 : ℕ) : ℝ) := by
        have hk_eq : k = 16 * (m + 1) ^ (α + 5) := rfl
        have hex : 3 + α + 2 = α + 5 := by omega
        rw [hex]
        exact_mod_cast (Nat.le_succ k)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      calc ∑ u ∈ S, (pGDist u).toReal * (1 - ((runA (List.ofFn u)) true).toReal)
          ≤ ∑ u ∈ S, (2 : ℝ) ^ (-(B - 3)) * errOf (List.ofFn u) := Finset.sum_le_sum hpoint
        _ ≤ (2 : ℝ) ^ (-(B - 3)) * ∑ u : BitString m, errOf (List.ofFn u) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ =>
              ENNReal.toReal_nonneg) (by positivity)
        _ = (2 : ℝ) ^ ((m : ℝ) - (B - 3)) *
              (((BitString.uniformList m).bind fun x =>
                (runA x).map fun ans =>
                  decide (¬ DecidesMinRKT ((2 : ℚ) / 3 : ℝ) x s t 3 ans)) true).toReal := by
            rw [hsum_univ, ← mul_assoc, ← Real.rpow_natCast 2 m, ← Real.rpow_add (by norm_num)]
            ring_nf
        _ ≤ (8 * ((m + 1 : ℕ) : ℝ) ^ (3 + α)) * (1 / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul hexp_le hA_err_unif ENNReal.toReal_nonneg (by positivity)
        _ ≤ (8 * ((m + 1 : ℕ) : ℝ) ^ (3 + α)) * (1 / (16 * ((m + 1 : ℕ) : ℝ) ^ (3 + α + 2))) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hk_den)
              (by positivity)
        _ = 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
            rw [pow_add ((m + 1 : ℕ) : ℝ) (3 + α) 2]
            field_simp [hm1_pos.ne']
            ring
    have hReal_true_ge :
        1 / (m : ℝ) - 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
          ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).bind (fun y =>
            ProbComp.eval (dist n y)) true).toReal := by
      rw [hReal_dist, bind_apply_toReal]
      have hsplit :
          (∑ u ∈ S, (pGDist u).toReal * ((runA (List.ofFn u)) true).toReal) ≤
            ∑ u : BitString m, (pGDist u).toReal * ((runA (List.ofFn u)) true).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ =>
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have hS_sub :
          (∑ u ∈ S, (pGDist u).toReal) -
              ∑ u ∈ S, (pGDist u).toReal * (1 - ((runA (List.ofFn u)) true).toReal) =
            ∑ u ∈ S, (pGDist u).toReal * ((runA (List.ofFn u)) true).toReal := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      linarith
    have hk_le_unif : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hk_eq : k = 16 * (m + 1) ^ (α + 5) := rfl
      have hpow : (m + 1) ^ 2 ≤ (m + 1) ^ (α + 5) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast (by nlinarith : 2 * (m + 1) ^ 2 ≤ k + 1)
    have hadv_r :
        ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).bind (fun y =>
          ProbComp.eval (dist n y)) true).toReal -
        (((BitString.uniformList (n + 3 * Nat.log 2 n)).bind fun y =>
          ProbComp.eval (dist n y)) true).toReal ≤ 1 / (n : ℝ) ^ 2 := by
      have hadv := hn_sec hnI
      rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hadv
      exact (le_abs_self _).trans hadv
    have hhalf_m : 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) + 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) =
        1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hhalf_n : 1 / (2 * (n : ℝ) ^ 2) + 1 / (n : ℝ) ^ 2 = 3 / (2 * (n : ℝ) ^ 2) := by ring
    change 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) ^ 2 - 3 / (2 * (n : ℝ) ^ 2) ≤ 0
    linarith
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨n, hnI, hn_ge⟩ := hI_inf.exists_gt (max N0 12)
  have hn12 : 12 ≤ n := by omega
  have hbad := hN0 n (by omega) hnI
  have hm_ge_n : n ≤ mLen n := by
    have : 3 ≤ Nat.log 2 n := by
      rw [Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)]
      omega
    dsimp only [mLen]; omega
  have hm_le_2n : mLen n ≤ 2 * n := by
    have h3 : 3 * Nat.log 2 n ≤ n := by
      have h2pow : ∀ j : ℕ, 4 ≤ j → 3 * j ≤ 2 ^ j := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => norm_num
        | succ j hj ih => rw [pow_succ']; omega
      rcases le_or_gt (Nat.log 2 n) 3 with hlt | hge
      · omega
      · exact (h2pow _ hge).trans (Nat.pow_log_le_self 2 (by omega))
    dsimp only [mLen]; omega
  have hn_r : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
  have hm_r : (n : ℝ) ≤ (mLen n : ℝ) := by exact_mod_cast hm_ge_n
  have hm2_r : (mLen n : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm_le_2n
  have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / (mLen n : ℝ) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / ((mLen n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    nlinarith
  have h3 : 5 / (2 * (n : ℝ) ^ 2) < 1 / (2 * (n : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2_5 : 1 / (n : ℝ) ^ 2 + 3 / (2 * (n : ℝ) ^ 2) = 5 / (2 * (n : ℝ) ^ 2) := by ring
  linarith

end Papers.arxiv_2409_12744
