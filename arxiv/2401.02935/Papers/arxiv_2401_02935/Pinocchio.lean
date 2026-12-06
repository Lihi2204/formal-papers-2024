module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Cruz, "Towards a zk-SNARK compiler
   for Wolfram language", arXiv:2401.02935, https://arxiv.org/abs/2401.02935. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2401_02935.QAP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QAP Soundness and Pinocchio Bilinear-Pairing Verification Protocol

This module formalizes Section 3.4 (`main.tex:227-286`) of Armando Cruz,
*Towards a zk-SNARK compiler for Wolfram language* (`arXiv:2401.02935`).

## Main definitions

* `Papers.arxiv_2401_02935.BilinearGroup`: prime-order cyclic group `G` with generator `g`
  and non-trivial bilinear pairing `E : G × G → GT` (`main.tex:230`), instantiated concretely by
  `Papers.arxiv_2401_02935.zmodBilinearGroup`.
* `Papers.arxiv_2401_02935.PinocchioTrapdoor`, `Papers.arxiv_2401_02935.PinocchioEvalKey`,
  `Papers.arxiv_2401_02935.PinocchioVerifKey`, and `Papers.arxiv_2401_02935.PinocchioProof`:
  the trapdoor parameters, public evaluation key (`main.tex:235-247`), public verification key
  (`main.tex:248-255`), and witness key (`main.tex:258-266`).
* `Papers.arxiv_2401_02935.pinocchioProve` and `Papers.arxiv_2401_02935.PinocchioVerify`:
  trapdoor-free prover algorithm (`main.tex:257-266`) and the three bilinear-pairing verification
  checks (`main.tex:267-283`).

## Main results

* `Papers.arxiv_2401_02935.qap_card_false_acceptance_le` and
  `Papers.arxiv_2401_02935.qap_prob_false_acceptance_le`: Schwartz–Zippel soundness bound
  (`main.tex:228`) showing that any invalid assignment `t'` and bounded-degree `H` (`deg H ≤ N`)
  satisfy `F(s) = H(s) T(s)` on at most `2N` field points (probability `≤ 2N / |F|`).
* `Papers.arxiv_2401_02935.unbounded_quotient_exceeds_two_N_points`: formalization-note
  counterexample proving the degree bound `deg H ≤ N` is necessary for the `2N` root bound.
* `Papers.arxiv_2401_02935.pinocchioProve_eq_trapdoor_eval`: homomorphic evaluation correctness.
* `Papers.arxiv_2401_02935.pinocchio_complete`: completeness of the Pinocchio verifier for all
  valid QAP solutions with `deg H ≤ N`.
* `Papers.arxiv_2401_02935.checkDivisibility_iff_eval_eq`,
  `Papers.arxiv_2401_02935.checkAlphaV_iff`,
  `Papers.arxiv_2401_02935.checkConsistency_iff_eval_eq`, and
  `Papers.arxiv_2401_02935.pinocchio_polynomial_soundness_prob_le`: exact algebraic
  characterizations of all three checks and soundness probability `≤ 2N / p`.
* `Papers.arxiv_2401_02935.pinocchio_end_to_end_circuit_complete` and
  `Papers.arxiv_2401_02935.pinocchio_wheelGraph5_witness`: end-to-end Circuit-to-QAP-to-Pinocchio
  completeness and concrete 3-coloring witness over `ZMod 101`.
* `Papers.arxiv_2401_02935.literal_generator_typo_breaks_checkDivisibility` and
  `Papers.arxiv_2401_02935.mult_group_order_mismatch_counterexample`: formalization-note
  counterexamples for `main.tex:234` and `main.tex:224`.
-/

public section

namespace Papers.arxiv_2401_02935

open Cslib.Circuits
open Polynomial

/-! ### Part 1: QAP Polynomial Soundness Bound (`main.tex:228`) -/

section PolynomialSoundness

/-- Non-divisibility of a cheating assignment (`main.tex:228`): if `t'` is not a QAP solution,
then `Q.polyF t' ≠ H * Q.target` for every polynomial `H`. -/
theorem qap_polyF_ne_mul_target_of_not_solution {F : Type*} [CommRing F] {I : Type*} [Fintype I]
    {N : ℕ} {Q : QAP F I N} {t' : I → F} (hnot : ¬ Q.IsSolution t') (H : Polynomial F) :
    Q.polyF t' ≠ H * Q.target := by
  intro hEq
  exact hnot ((Q.isSolution_iff_exists_quotient t').mpr ⟨H, hEq⟩)

/-- Root-count bound (`main.tex:228`): over a finite field `F`, if `Q` has degree bound `N`,
`Q.target` has degree `N`, `t'` is not a QAP solution, and `H` has degree at most `N` (as
representable from the evaluation key `{g^{s^d}}_{d ≤ N}`), then `F(s) = H(s) T(s)` holds at
most `2N` points `s ∈ F`. -/
theorem qap_card_false_acceptance_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {I : Type*} [Fintype I] {N : ℕ} {Q : QAP F I N} (hdeg : Q.HasDegreeBound)
    (htdeg : Q.target.natDegree = N) {t' : I → F} (hnot : ¬ Q.IsSolution t')
    {H : Polynomial F} (hHdeg : H.natDegree ≤ N) :
    (Finset.univ.filter fun s : F ↦
      (Q.polyF t').eval s = H.eval s * Q.target.eval s).card ≤ 2 * N := by
  let P : Polynomial F := Q.polyF t' - H * Q.target
  have hPne : P ≠ 0 := sub_ne_zero.mpr (qap_polyF_ne_mul_target_of_not_solution hnot H)
  have hPdeg : P.natDegree ≤ 2 * N := by
    have hF := Q.natDegree_polyF_le hdeg t'
    have hHT : (H * Q.target).natDegree ≤ 2 * N := by
      calc
        (H * Q.target).natDegree ≤ H.natDegree + Q.target.natDegree := Polynomial.natDegree_mul_le
        _ ≤ N + N := Nat.add_le_add hHdeg (le_of_eq htdeg)
        _ = 2 * N := by omega
    simpa [P] using Polynomial.natDegree_sub_le_of_le hF hHT
  have hsub : (Finset.univ.filter fun s : F ↦
      (Q.polyF t').eval s = H.eval s * Q.target.eval s) ⊆ P.roots.toFinset := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp [P, hs]
  calc
    (Finset.univ.filter fun s : F ↦
        (Q.polyF t').eval s = H.eval s * Q.target.eval s).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 * N := hPdeg

/-- Probabilistic soundness bound (`main.tex:228`): for a uniformly random evaluation point
`s ∈ F`, an invalid QAP assignment `t'` paired with any `H` of degree `≤ N` satisfies
`F(s) = H(s) T(s)` on at most a `2N / |F|` fraction of field points. -/
theorem qap_prob_false_acceptance_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {I : Type*} [Fintype I] {N : ℕ} {Q : QAP F I N} (hdeg : Q.HasDegreeBound)
    (htdeg : Q.target.natDegree = N) {t' : I → F} (hnot : ¬ Q.IsSolution t')
    {H : Polynomial F} (hHdeg : H.natDegree ≤ N) :
    ((Finset.univ.filter fun s : F ↦
        (Q.polyF t').eval s = H.eval s * Q.target.eval s).card : ℚ) / Fintype.card F ≤
      (2 * N : ℚ) / Fintype.card F := by
  have hcard := qap_card_false_acceptance_le hdeg htdeg hnot hHdeg
  have hle : (((Finset.univ.filter fun s : F ↦
      (Q.polyF t').eval s = H.eval s * Q.target.eval s).card : ℕ) : ℚ) ≤ (2 * N : ℚ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- Formalization-note counterexample (`main.tex:228`): without the evaluation-key degree bound
`deg H ≤ N`, if `|F| > 3N` and `Q.target = targetPoly r`, then for ANY non-solution `t'` there
exists an unbounded-degree polynomial `H` with `Q.polyF t' ≠ H * Q.target` that agrees on all
`|F| - N > 2N` non-roots of `Q.target`. -/
theorem unbounded_quotient_exceeds_two_N_points {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {I : Type*} [Fintype I] {N : ℕ} {r : Fin N ↪ F} {Q : QAP F I N}
    (htarget : Q.target = targetPoly r) (hcard : 3 * N < Fintype.card F)
    {t' : I → F} (hnot : ¬ Q.IsSolution t') :
    ∃ H : Polynomial F,
      Q.polyF t' ≠ H * Q.target ∧
        2 * N < (Finset.univ.filter fun s : F ↦
          (Q.polyF t').eval s = H.eval s * Q.target.eval s).card := by
  let S : Finset F := Finset.univ \ Finset.univ.image r
  let H : Polynomial F :=
    lagrangeInterpolate S id fun s ↦ (Q.polyF t').eval s * (Q.target.eval s)⁻¹
  refine ⟨H, qap_polyF_ne_mul_target_of_not_solution hnot H, ?_⟩
  have hSsub : S ⊆ Finset.univ.filter fun s : F ↦
      (Q.polyF t').eval s = H.eval s * Q.target.eval s := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hTs : Q.target.eval s ≠ 0 := by
      rw [htarget, eval_targetPoly, Finset.prod_ne_zero_iff]
      intro d _
      rw [sub_ne_zero]
      intro hEq
      have hmem : s ∈ Finset.univ.image r := Finset.mem_image.mpr ⟨d, Finset.mem_univ d, hEq.symm⟩
      exact (Finset.mem_sdiff.mp hs).2 hmem
    have hHeval : H.eval s = (Q.polyF t').eval s * (Q.target.eval s)⁻¹ := by
      simpa [H] using eval_lagrangeInterpolate (Function.injective_id.injOn)
        (fun s ↦ (Q.polyF t').eval s * (Q.target.eval s)⁻¹) hs
    rw [hHeval, mul_assoc, inv_mul_cancel₀ hTs, mul_one]
  have hScard : 2 * N < S.card := by
    have himg : (Finset.univ.image r).card = N := by
      rw [Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
    have hsdiff : S.card = Fintype.card F - N := by
      rw [show S = Finset.univ \ Finset.univ.image r from rfl,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, himg]
    omega
  exact lt_of_lt_of_le hScard (Finset.card_le_card hSsub)

end PolynomialSoundness

/-! ### Part 2: Prime-Order Bilinear Pairing Group (`main.tex:230`) -/

/-- A cyclic group `G` of prime order `p` with generator `gen` and a non-trivial bilinear pairing
`pairing : G → G → GT` into a target group `GT` of exponent `p` (`main.tex:230`). -/
@[ext] structure BilinearGroup (p : ℕ) [Fact p.Prime] (G GT : Type*)
    [CommGroup G] [CommGroup GT] where
  /-- Generator `g` of the prime-order cyclic group `G`. -/
  gen : G
  /-- Every element of `G` has exponent dividing `p`. -/
  pow_prime : ∀ x : G, x ^ p = 1
  /-- Every element of `GT` has exponent dividing `p`. -/
  pow_prime_target : ∀ y : GT, y ^ p = 1
  /-- Every element of `G` is a power of `gen`. -/
  gen_surj : ∀ x : G, ∃ a : ZMod p, gen ^ a.val = x
  /-- The bilinear map `E : G × G → GT`. -/
  pairing : G → G → GT
  /-- Multiplicative linearity in the first argument. -/
  pairing_mul_left : ∀ x₁ x₂ y, pairing (x₁ * x₂) y = pairing x₁ y * pairing x₂ y
  /-- Multiplicative linearity in the second argument. -/
  pairing_mul_right : ∀ x y₁ y₂, pairing x (y₁ * y₂) = pairing x y₁ * pairing x y₂
  /-- Non-degeneracy: `E(g, g) ≠ 1`. -/
  pairing_gen_ne_one : pairing gen gen ≠ 1

namespace BilinearGroup

section GroupLaws

variable {p : ℕ} [Fact p.Prime] {G GT : Type*} [CommGroup G] [CommGroup GT]

/-- Scalar exponentiation `x ^ a` in `G` for `a : ZMod p`. -/
def gpow (_ : BilinearGroup p G GT) (x : G) (a : ZMod p) : G :=
  x ^ a.val

/-- Scalar exponentiation `y ^ a` in `GT` for `a : ZMod p`. -/
def gtpow (_ : BilinearGroup p G GT) (y : GT) (a : ZMod p) : GT :=
  y ^ a.val

omit [Fact p.Prime] in
private theorem pow_mod_eq {H : Type*} [CommGroup H] (hp : ∀ x : H, x ^ p = 1)
    (x : H) (k : ℕ) : x ^ (k % p) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k p]
  rw [pow_add, pow_mul, hp x, one_pow, one_mul]

private theorem zmod_pow_add {H : Type*} [CommGroup H] (hp : ∀ x : H, x ^ p = 1)
    (x : H) (a b : ZMod p) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq hp, pow_add]

private theorem zmod_pow_mul {H : Type*} [CommGroup H] (hp : ∀ x : H, x ^ p = 1)
    (x : H) (a b : ZMod p) : x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, pow_mod_eq hp, pow_mul]

/-- `gpow x 0 = 1`. -/
@[simp] theorem gpow_zero (B : BilinearGroup p G GT) (x : G) : B.gpow x 0 = 1 := by
  rw [show B.gpow x 0 = x ^ (0 : ZMod p).val from rfl]
  simp

/-- `gpow x 1 = x`. -/
@[simp] theorem gpow_one (B : BilinearGroup p G GT) (x : G) : B.gpow x 1 = x := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [gpow, ZMod.val_one, pow_one]

/-- `gpow 1 a = 1`. -/
@[simp] theorem one_gpow (B : BilinearGroup p G GT) (a : ZMod p) : B.gpow 1 a = 1 := by
  rw [show B.gpow 1 a = (1 : G) ^ a.val from rfl]
  simp

/-- Exponent addition law: `gpow x (a + b) = gpow x a * gpow x b`. -/
theorem gpow_add (B : BilinearGroup p G GT) (x : G) (a b : ZMod p) :
    B.gpow x (a + b) = B.gpow x a * B.gpow x b :=
  zmod_pow_add B.pow_prime x a b

/-- Exponent multiplication law: `gpow (gpow x a) b = gpow x (a * b)`. -/
theorem gpow_mul (B : BilinearGroup p G GT) (x : G) (a b : ZMod p) :
    B.gpow (B.gpow x a) b = B.gpow x (a * b) :=
  (zmod_pow_mul B.pow_prime x a b).symm

/-- Base multiplication law: `gpow (x * y) a = gpow x a * gpow y a`. -/
theorem mul_gpow (B : BilinearGroup p G GT) (x y : G) (a : ZMod p) :
    B.gpow (x * y) a = B.gpow x a * B.gpow y a := by
  rw [show B.gpow (x * y) a = (x * y) ^ a.val from rfl,
    show B.gpow x a = x ^ a.val from rfl, show B.gpow y a = y ^ a.val from rfl, mul_pow]

/-- Finite product of powers of the same base equals a single power by the sum of exponents. -/
theorem prod_gpow {ι : Type*} (B : BilinearGroup p G GT) (s : Finset ι) (x : G)
    (f : ι → ZMod p) :
    ∏ i ∈ s, B.gpow x (f i) = B.gpow x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, B.gpow_add]

/-- Target exponent addition law. -/
theorem gtpow_add (B : BilinearGroup p G GT) (y : GT) (a b : ZMod p) :
    B.gtpow y (a + b) = B.gtpow y a * B.gtpow y b :=
  zmod_pow_add B.pow_prime_target y a b

/-- Target exponent multiplication law. -/
theorem gtpow_mul (B : BilinearGroup p G GT) (y : GT) (a b : ZMod p) :
    B.gtpow (B.gtpow y a) b = B.gtpow y (a * b) :=
  (zmod_pow_mul B.pow_prime_target y a b).symm

/-- `B.pairing 1 y = 1`. -/
@[simp] theorem pairing_one_left (B : BilinearGroup p G GT) (y : G) : B.pairing 1 y = 1 := by
  have h : B.pairing (1 * 1) y = B.pairing 1 y * B.pairing 1 y := B.pairing_mul_left 1 1 y
  simpa using h.symm

/-- `B.pairing x 1 = 1`. -/
@[simp] theorem pairing_one_right (B : BilinearGroup p G GT) (x : G) : B.pairing x 1 = 1 := by
  have h : B.pairing x (1 * 1) = B.pairing x 1 * B.pairing x 1 := B.pairing_mul_right x 1 1
  simpa using h.symm

private theorem pairing_pow_left (B : BilinearGroup p G GT) (x y : G) (k : ℕ) :
    B.pairing (x ^ k) y = (B.pairing x y) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, B.pairing_mul_left, ih, pow_succ]

private theorem pairing_pow_right (B : BilinearGroup p G GT) (x y : G) (k : ℕ) :
    B.pairing x (y ^ k) = (B.pairing x y) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, B.pairing_mul_right, ih, pow_succ]

/-- Core bilinearity law: `E(x^a, y^b) = E(x, y)^(a * b)`. -/
theorem pairing_gpow (B : BilinearGroup p G GT) (x y : G) (a b : ZMod p) :
    B.pairing (B.gpow x a) (B.gpow y b) = B.gtpow (B.pairing x y) (a * b) := by
  rw [gpow, gpow, pairing_pow_left, pairing_pow_right, ← pow_mul, Nat.mul_comm,
    ← pow_mod_eq B.pow_prime_target, ← ZMod.val_mul]
  rfl

/-- Bilinearity with bare right argument: `E(x^a, y) = E(x, y)^a`. -/
theorem pairing_gpow_left (B : BilinearGroup p G GT) (x y : G) (a : ZMod p) :
    B.pairing (B.gpow x a) y = B.gtpow (B.pairing x y) a := by
  have h := B.pairing_gpow x y a 1
  simpa [mul_one] using h

/-- Non-degeneracy injectivity in `GT`: `E(g, g)^a = E(g, g)^b ↔ a = b`. -/
theorem pairing_gen_gtpow_inj (B : BilinearGroup p G GT) {a b : ZMod p} :
    B.gtpow (B.pairing B.gen B.gen) a = B.gtpow (B.pairing B.gen B.gen) b ↔ a = b := by
  constructor
  · intro hEq
    have hprime : p.Prime := Fact.out
    have hdvd : orderOf (B.pairing B.gen B.gen) ∣ p :=
      orderOf_dvd_of_pow_eq_one (B.pow_prime_target _)
    have hord : orderOf (B.pairing B.gen B.gen) = p := by
      rcases (Nat.dvd_prime hprime).mp hdvd with h1 | hp
      · exact absurd (orderOf_eq_one_iff.mp h1) B.pairing_gen_ne_one
      · exact hp
    have hmod : a.val ≡ b.val [MOD orderOf (B.pairing B.gen B.gen)] :=
      pow_eq_pow_iff_modEq.mp hEq
    rw [hord] at hmod
    have : NeZero p := ⟨hprime.ne_zero⟩
    have ha : a.val < p := ZMod.val_lt a
    have hb : b.val < p := ZMod.val_lt b
    have hval : a.val = b.val := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod
    exact ZMod.val_injective p hval
  · intro h
    rw [h]

end GroupLaws

end BilinearGroup

/-- Concrete non-degenerate intended-domain bilinear group over `Multiplicative (ZMod p)` for
any prime `p`, with `gen = ofAdd 1` and `pairing (ofAdd a) (ofAdd b) = ofAdd (a * b)`. -/
def zmodBilinearGroup (p : ℕ) [Fact p.Prime] :
    BilinearGroup p (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) where
  gen := Multiplicative.ofAdd 1
  pow_prime x := by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd x) = Multiplicative.ofAdd 0
    simp
  pow_prime_target y := by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd y) = Multiplicative.ofAdd 0
    simp
  gen_surj x := by
    refine ⟨Multiplicative.toAdd x, ?_⟩
    change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod p)) = x
    simp
  pairing x y := Multiplicative.ofAdd (Multiplicative.toAdd x * Multiplicative.toAdd y)
  pairing_mul_left x₁ x₂ y := by
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂) * Multiplicative.toAdd y) =
      Multiplicative.ofAdd
        (Multiplicative.toAdd x₁ * Multiplicative.toAdd y +
          Multiplicative.toAdd x₂ * Multiplicative.toAdd y)
    rw [add_mul]
  pairing_mul_right x y₁ y₂ := by
    change Multiplicative.ofAdd
      (Multiplicative.toAdd x * (Multiplicative.toAdd y₁ + Multiplicative.toAdd y₂)) =
      Multiplicative.ofAdd
        (Multiplicative.toAdd x * Multiplicative.toAdd y₁ +
          Multiplicative.toAdd x * Multiplicative.toAdd y₂)
    rw [mul_add]
  pairing_gen_ne_one := by
    change Multiplicative.ofAdd ((1 : ZMod p) * 1) ≠ Multiplicative.ofAdd 0
    rw [mul_one]
    intro h
    have h10 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective h
    exact one_ne_zero h10

/-! ### Part 3: Pinocchio Protocol (`main.tex:231-285`) -/

/-- Secret setup trapdoor `(r_v, r_w, s, α_v, α_w, α_k, β, γ)` (`main.tex:233-234`). -/
@[ext] structure PinocchioTrapdoor (p : ℕ) where
  /-- Random generator exponent `r_v`. -/
  rV : ZMod p
  /-- Random generator exponent `r_w`. -/
  rW : ZMod p
  /-- Secret polynomial evaluation point `s`. -/
  s : ZMod p
  /-- Knowledge-of-exponent shift `α_v`. -/
  alphaV : ZMod p
  /-- Knowledge-of-exponent shift `α_w`. -/
  alphaW : ZMod p
  /-- Knowledge-of-exponent shift `α_k`. -/
  alphaK : ZMod p
  /-- Consistency check shift `β`. -/
  beta : ZMod p
  /-- Consistency check shift `γ`. -/
  gamma : ZMod p

/-- Derived exponent `r_k = r_v · r_w` (`main.tex:234`). -/
def PinocchioTrapdoor.rK {p : ℕ} (td : PinocchioTrapdoor p) : ZMod p :=
  td.rV * td.rW

/-- Replace the secret evaluation point `s` of a Pinocchio trapdoor while keeping all other
parameters fixed. -/
def PinocchioTrapdoor.withS {p : ℕ} (td : PinocchioTrapdoor p) (s' : ZMod p) :
    PinocchioTrapdoor p :=
  { td with s := s' }

/-- Public Pinocchio evaluation key (`main.tex:235-247`). -/
@[ext] structure PinocchioEvalKey (I : Type*) (N : ℕ) (G : Type*) where
  /-- Powers `{g^{s^d}}_{d ≤ N}` for evaluating the quotient polynomial `H(s)`. -/
  sPow : Fin (N + 1) → G
  /-- Base elements `{g_v^{vᵢ(s)}}_{i ∈ I}`. -/
  vKey : I → G
  /-- Base elements `{g_w^{wᵢ(s)}}_{i ∈ I}`. -/
  wKey : I → G
  /-- Base elements `{g_k^{kᵢ(s)}}_{i ∈ I}`. -/
  kKey : I → G
  /-- Shifted elements `{g_v^{α_v vᵢ(s)}}_{i ∈ I}`. -/
  alphaVKey : I → G
  /-- Shifted elements `{g_w^{α_w wᵢ(s)}}_{i ∈ I}`. -/
  alphaWKey : I → G
  /-- Shifted elements `{g_k^{α_k kᵢ(s)}}_{i ∈ I}`. -/
  alphaKKey : I → G
  /-- Combined elements `{g_v^{β vᵢ(s)} g_w^{β wᵢ(s)} g_k^{β kᵢ(s)}}_{i ∈ I}`. -/
  betaKey : I → G

/-- Public Pinocchio verification key (`main.tex:248-255`). -/
@[ext] structure PinocchioVerifKey (I : Type*) (G : Type*) where
  /-- Base generator `g`. -/
  g : G
  /-- Shifted generator `g^{α_v}`. -/
  gAlphaV : G
  /-- Shifted generator `g^{α_w}`. -/
  gAlphaW : G
  /-- Shifted generator `g^{α_k}`. -/
  gAlphaK : G
  /-- Shifted generator `g^γ`. -/
  gGamma : G
  /-- Shifted generator `g^{βγ}`. -/
  gBetaGamma : G
  /-- Target evaluation element `g_k^{T(s)}`. -/
  gkTarget : G
  /-- Per-symbol verification elements `{g_v^{vᵢ(s)}}_{i ∈ I}`. -/
  vKey : I → G
  /-- Per-symbol verification elements `{g_w^{wᵢ(s)}}_{i ∈ I}`. -/
  wKey : I → G
  /-- Per-symbol verification elements `{g_k^{kᵢ(s)}}_{i ∈ I}`. -/
  kKey : I → G

/-- Pinocchio witness key / proof published by prover `P` (`main.tex:258-266`). -/
@[ext] structure PinocchioProof (G : Type*) where
  /-- `g_v^{v(s)}`. -/
  gV : G
  /-- `g_w^{w(s)}`. -/
  gW : G
  /-- `g_k^{k(s)}`. -/
  gK : G
  /-- `g^{H(s)}`. -/
  gH : G
  /-- `g_v^{α_v v(s)}`. -/
  gAlphaV : G
  /-- `g_w^{α_w w(s)}`. -/
  gAlphaW : G
  /-- `g_k^{α_k k(s)}`. -/
  gAlphaK : G
  /-- `g^Z = g_v^{β v(s)} g_w^{β w(s)} g_k^{β k(s)}`. -/
  gZ : G

section PinocchioProtocol

variable {p : ℕ} [Fact p.Prime] {G GT : Type*} [CommGroup G] [CommGroup GT]
variable {I : Type*} [Fintype I] {N : ℕ}

/-- Derived generator `g_v = g^{r_v}`. -/
def genV (B : BilinearGroup p G GT) (td : PinocchioTrapdoor p) : G :=
  B.gpow B.gen td.rV

/-- Derived generator `g_w = g^{r_w}`. -/
def genW (B : BilinearGroup p G GT) (td : PinocchioTrapdoor p) : G :=
  B.gpow B.gen td.rW

/-- Derived generator `g_k = g^{r_k} = g^{r_v r_w}`. -/
def genK (B : BilinearGroup p G GT) (td : PinocchioTrapdoor p) : G :=
  B.gpow B.gen td.rK

/-- Setup Step 1 (`main.tex:231-247`): construct the public evaluation key from QAP `Q` and
secret trapdoor `td`. -/
def pinocchioEvalKey (B : BilinearGroup p G GT) (Q : QAP (ZMod p) I N)
    (td : PinocchioTrapdoor p) : PinocchioEvalKey I N G where
  sPow d := B.gpow B.gen (td.s ^ d.1)
  vKey i := B.gpow (genV B td) ((Q.v i).eval td.s)
  wKey i := B.gpow (genW B td) ((Q.w i).eval td.s)
  kKey i := B.gpow (genK B td) ((Q.k i).eval td.s)
  alphaVKey i := B.gpow (genV B td) (td.alphaV * (Q.v i).eval td.s)
  alphaWKey i := B.gpow (genW B td) (td.alphaW * (Q.w i).eval td.s)
  alphaKKey i := B.gpow (genK B td) (td.alphaK * (Q.k i).eval td.s)
  betaKey i :=
    B.gpow (genV B td) (td.beta * (Q.v i).eval td.s) *
      B.gpow (genW B td) (td.beta * (Q.w i).eval td.s) *
      B.gpow (genK B td) (td.beta * (Q.k i).eval td.s)

/-- Setup Step 1 (`main.tex:248-255`): construct the public verification key from QAP `Q` and
secret trapdoor `td`. -/
def pinocchioVerifKey (B : BilinearGroup p G GT) (Q : QAP (ZMod p) I N)
    (td : PinocchioTrapdoor p) : PinocchioVerifKey I G where
  g := B.gen
  gAlphaV := B.gpow B.gen td.alphaV
  gAlphaW := B.gpow B.gen td.alphaW
  gAlphaK := B.gpow B.gen td.alphaK
  gGamma := B.gpow B.gen td.gamma
  gBetaGamma := B.gpow B.gen (td.beta * td.gamma)
  gkTarget := B.gpow (genK B td) (Q.target.eval td.s)
  vKey i := B.gpow (genV B td) ((Q.v i).eval td.s)
  wKey i := B.gpow (genW B td) ((Q.w i).eval td.s)
  kKey i := B.gpow (genK B td) ((Q.k i).eval td.s)

/-- Prover Step 2 (`main.tex:257-266`): compute the witness key homomorphically from the public
evaluation key `ek`, wire assignment `t`, and quotient polynomial `H` (without access to the
secret trapdoor `td`). -/
def pinocchioProve (B : BilinearGroup p G GT) (ek : PinocchioEvalKey I N G)
    (t : I → ZMod p) (H : Polynomial (ZMod p)) : PinocchioProof G where
  gV := ∏ i : I, B.gpow (ek.vKey i) (t i)
  gW := ∏ i : I, B.gpow (ek.wKey i) (t i)
  gK := ∏ i : I, B.gpow (ek.kKey i) (t i)
  gH := ∏ d : Fin (N + 1), B.gpow (ek.sPow d) (H.coeff d.1)
  gAlphaV := ∏ i : I, B.gpow (ek.alphaVKey i) (t i)
  gAlphaW := ∏ i : I, B.gpow (ek.alphaWKey i) (t i)
  gAlphaK := ∏ i : I, B.gpow (ek.alphaKKey i) (t i)
  gZ := ∏ i : I, B.gpow (ek.betaKey i) (t i)

/-- Verification Check 1 (`main.tex:269-273`): `E(g_v^{v(s)}, g_w^{w(s)}) =
E(g_k^{T(s)}, g^{H(s)}) · E(g_k^{k(s)}, g)`. -/
def checkDivisibility (B : BilinearGroup p G GT) (vk : PinocchioVerifKey I G)
    (π : PinocchioProof G) : Prop :=
  B.pairing π.gV π.gW = B.pairing vk.gkTarget π.gH * B.pairing π.gK vk.g

/-- Verification Check 2a (`main.tex:274-278`): `E(g_v^{α_v v(s)}, g) = E(g_v^{v(s)}, g^{α_v})`. -/
def checkAlphaV (B : BilinearGroup p G GT) (vk : PinocchioVerifKey I G)
    (π : PinocchioProof G) : Prop :=
  B.pairing π.gAlphaV vk.g = B.pairing π.gV vk.gAlphaV

/-- Verification Check 2b (`main.tex:278`): `E(g_w^{α_w w(s)}, g) = E(g_w^{w(s)}, g^{α_w})`. -/
def checkAlphaW (B : BilinearGroup p G GT) (vk : PinocchioVerifKey I G)
    (π : PinocchioProof G) : Prop :=
  B.pairing π.gAlphaW vk.g = B.pairing π.gW vk.gAlphaW

/-- Verification Check 2c (`main.tex:278`): `E(g_k^{α_k k(s)}, g) = E(g_k^{k(s)}, g^{α_k})`. -/
def checkAlphaK (B : BilinearGroup p G GT) (vk : PinocchioVerifKey I G)
    (π : PinocchioProof G) : Prop :=
  B.pairing π.gAlphaK vk.g = B.pairing π.gK vk.gAlphaK

/-- Verification Check 3 (`main.tex:279-283`): `E(g^Z, g^γ) =
E(g_v^{v(s)} g_w^{w(s)} g_k^{k(s)}, g^{βγ})`. -/
def checkConsistency (B : BilinearGroup p G GT) (vk : PinocchioVerifKey I G)
    (π : PinocchioProof G) : Prop :=
  B.pairing π.gZ vk.gGamma = B.pairing (π.gV * π.gW * π.gK) vk.gBetaGamma

/-- Full Pinocchio verification predicate combining all three bilinear-pairing checks
(`main.tex:267-284`). -/
def PinocchioVerify (B : BilinearGroup p G GT) (vk : PinocchioVerifKey I G)
    (π : PinocchioProof G) : Prop :=
  checkDivisibility B vk π ∧
    checkAlphaV B vk π ∧ checkAlphaW B vk π ∧ checkAlphaK B vk π ∧
    checkConsistency B vk π

/-- Decidability of `PinocchioVerify` whenever equality in `GT` is decidable. -/
instance instDecidablePinocchioVerify [DecidableEq GT] (B : BilinearGroup p G GT)
    (vk : PinocchioVerifKey I G) (π : PinocchioProof G) :
    Decidable (PinocchioVerify B vk π) :=
  inferInstanceAs (Decidable ((B.pairing π.gV π.gW =
      B.pairing vk.gkTarget π.gH * B.pairing π.gK vk.g) ∧
    (B.pairing π.gAlphaV vk.g = B.pairing π.gV vk.gAlphaV) ∧
    (B.pairing π.gAlphaW vk.g = B.pairing π.gW vk.gAlphaW) ∧
    (B.pairing π.gAlphaK vk.g = B.pairing π.gK vk.gAlphaK) ∧
    (B.pairing π.gZ vk.gGamma = B.pairing (π.gV * π.gW * π.gK) vk.gBetaGamma)))

/-- Homomorphic evaluation correctness (`main.tex:257-266`): executing the trapdoor-free prover
`pinocchioProve` on `pinocchioEvalKey B Q td` with `H.natDegree ≤ N` produces the exact target
group elements at `td.s`. -/
theorem pinocchioProve_eq_trapdoor_eval (B : BilinearGroup p G GT) (Q : QAP (ZMod p) I N)
    (td : PinocchioTrapdoor p) (t : I → ZMod p) {H : Polynomial (ZMod p)}
    (hHdeg : H.natDegree ≤ N) :
    pinocchioProve B (pinocchioEvalKey B Q td) t H =
      { gV := B.gpow (genV B td) ((Q.evalV t).eval td.s)
        gW := B.gpow (genW B td) ((Q.evalW t).eval td.s)
        gK := B.gpow (genK B td) ((Q.evalK t).eval td.s)
        gH := B.gpow B.gen (H.eval td.s)
        gAlphaV := B.gpow (genV B td) (td.alphaV * (Q.evalV t).eval td.s)
        gAlphaW := B.gpow (genW B td) (td.alphaW * (Q.evalW t).eval td.s)
        gAlphaK := B.gpow (genK B td) (td.alphaK * (Q.evalK t).eval td.s)
        gZ :=
          B.gpow (genV B td) (td.beta * (Q.evalV t).eval td.s) *
            B.gpow (genW B td) (td.beta * (Q.evalW t).eval td.s) *
            B.gpow (genK B td) (td.beta * (Q.evalK t).eval td.s) } := by
  let π := pinocchioProve B (pinocchioEvalKey B Q td) t H
  have hlin (x : G) (f : I → ZMod p) :
      ∏ i : I, B.gpow (B.gpow x (f i)) (t i) = B.gpow x (∑ i : I, t i * f i) := by
    have h1 : ∀ i : I, B.gpow (B.gpow x (f i)) (t i) = B.gpow x (t i * f i) := fun i ↦ by
      rw [B.gpow_mul, mul_comm]
    simp_rw [h1]
    exact B.prod_gpow Finset.univ x (fun i ↦ t i * f i)
  have hV : π.gV = B.gpow (genV B td) ((Q.evalV t).eval td.s) := by
    simpa [π, pinocchioProve, pinocchioEvalKey, QAP.eval_evalV] using
      hlin (genV B td) (fun i ↦ (Q.v i).eval td.s)
  have hW : π.gW = B.gpow (genW B td) ((Q.evalW t).eval td.s) := by
    simpa [π, pinocchioProve, pinocchioEvalKey, QAP.eval_evalW] using
      hlin (genW B td) (fun i ↦ (Q.w i).eval td.s)
  have hK : π.gK = B.gpow (genK B td) ((Q.evalK t).eval td.s) := by
    simpa [π, pinocchioProve, pinocchioEvalKey, QAP.eval_evalK] using
      hlin (genK B td) (fun i ↦ (Q.k i).eval td.s)
  have hH : π.gH = B.gpow B.gen (H.eval td.s) := by
    have h1 : ∀ d : Fin (N + 1),
        B.gpow (B.gpow B.gen (td.s ^ d.1)) (H.coeff d.1) =
          B.gpow B.gen (H.coeff d.1 * td.s ^ d.1) := fun d ↦ by
      rw [B.gpow_mul, mul_comm]
    change ∏ d : Fin (N + 1), B.gpow (B.gpow B.gen (td.s ^ d.1)) (H.coeff d.1) = _
    simp_rw [h1]
    rw [B.prod_gpow, Fin.sum_univ_eq_sum_range (fun d ↦ H.coeff d * td.s ^ d) (N + 1),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hHdeg)]
  have hAV : π.gAlphaV = B.gpow (genV B td) (td.alphaV * (Q.evalV t).eval td.s) := by
    have hsum : ∑ i : I, t i * (td.alphaV * (Q.v i).eval td.s) =
        td.alphaV * ∑ i : I, t i * (Q.v i).eval td.s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simpa [π, pinocchioProve, pinocchioEvalKey, QAP.eval_evalV, hsum] using
      hlin (genV B td) (fun i ↦ td.alphaV * (Q.v i).eval td.s)
  have hAW : π.gAlphaW = B.gpow (genW B td) (td.alphaW * (Q.evalW t).eval td.s) := by
    have hsum : ∑ i : I, t i * (td.alphaW * (Q.w i).eval td.s) =
        td.alphaW * ∑ i : I, t i * (Q.w i).eval td.s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simpa [π, pinocchioProve, pinocchioEvalKey, QAP.eval_evalW, hsum] using
      hlin (genW B td) (fun i ↦ td.alphaW * (Q.w i).eval td.s)
  have hAK : π.gAlphaK = B.gpow (genK B td) (td.alphaK * (Q.evalK t).eval td.s) := by
    have hsum : ∑ i : I, t i * (td.alphaK * (Q.k i).eval td.s) =
        td.alphaK * ∑ i : I, t i * (Q.k i).eval td.s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simpa [π, pinocchioProve, pinocchioEvalKey, QAP.eval_evalK, hsum] using
      hlin (genK B td) (fun i ↦ td.alphaK * (Q.k i).eval td.s)
  have hZ : π.gZ =
      B.gpow (genV B td) (td.beta * (Q.evalV t).eval td.s) *
        B.gpow (genW B td) (td.beta * (Q.evalW t).eval td.s) *
        B.gpow (genK B td) (td.beta * (Q.evalK t).eval td.s) := by
    change ∏ i : I, B.gpow
        (B.gpow (genV B td) (td.beta * (Q.v i).eval td.s) *
          B.gpow (genW B td) (td.beta * (Q.w i).eval td.s) *
          B.gpow (genK B td) (td.beta * (Q.k i).eval td.s)) (t i) = _
    simp_rw [B.mul_gpow, Finset.prod_mul_distrib]
    have hbv : ∑ i : I, t i * (td.beta * (Q.v i).eval td.s) =
        td.beta * (Q.evalV t).eval td.s := by
      rw [QAP.eval_evalV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hbw : ∑ i : I, t i * (td.beta * (Q.w i).eval td.s) =
        td.beta * (Q.evalW t).eval td.s := by
      rw [QAP.eval_evalW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hbk : ∑ i : I, t i * (td.beta * (Q.k i).eval td.s) =
        td.beta * (Q.evalK t).eval td.s := by
      rw [QAP.eval_evalK, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin (genV B td), hlin (genW B td), hlin (genK B td), hbv, hbw, hbk]
  ext <;> assumption

/-- Algebraic equivalence of Verification Check 1 (`main.tex:269-273`): whenever `r_v ≠ 0` and
`r_w ≠ 0`, a proof with exponents `(V, W, K, Hval)` passes Check 1 if and only if
`V * W - K = T(s) * Hval`. -/
theorem checkDivisibility_iff_eval_eq (B : BilinearGroup p G GT) (Q : QAP (ZMod p) I N)
    (td : PinocchioTrapdoor p) (hrV : td.rV ≠ 0) (hrW : td.rW ≠ 0)
    (π : PinocchioProof G) (V W K Hval : ZMod p)
    (hV : π.gV = B.gpow (genV B td) V) (hW : π.gW = B.gpow (genW B td) W)
    (hK : π.gK = B.gpow (genK B td) K) (hH : π.gH = B.gpow B.gen Hval) :
    checkDivisibility B (pinocchioVerifKey B Q td) π ↔
      V * W - K = Q.target.eval td.s * Hval := by
  have hrK : td.rK ≠ 0 := mul_ne_zero hrV hrW
  simp only [checkDivisibility, pinocchioVerifKey, hV, hW, hK, hH, genV, genW, genK,
    B.gpow_mul, B.pairing_gpow, B.pairing_gpow_left, ← B.gtpow_add, B.pairing_gen_gtpow_inj]
  have hAlg : td.rV * V * (td.rW * W) = td.rK * (V * W) := by
    rw [PinocchioTrapdoor.rK]; ring
  have hAlgR : td.rK * Q.target.eval td.s * Hval + td.rK * K =
      td.rK * (Q.target.eval td.s * Hval + K) := by ring
  rw [hAlg, hAlgR, mul_right_inj' hrK, sub_eq_iff_eq_add]

/-- Algebraic equivalence of Verification Check 2a (`main.tex:274-278`). -/
theorem checkAlphaV_iff (B : BilinearGroup p G GT) (Q : QAP (ZMod p) I N)
    (td : PinocchioTrapdoor p) (π : PinocchioProof G) (a b : ZMod p)
    (ha : π.gV = B.gpow B.gen a) (hb : π.gAlphaV = B.gpow B.gen b) :
    checkAlphaV B (pinocchioVerifKey B Q td) π ↔ b = td.alphaV * a := by
  dsimp only [checkAlphaV, pinocchioVerifKey]
  rw [ha, hb, B.pairing_gpow, B.pairing_gpow_left, B.pairing_gen_gtpow_inj, mul_comm]

/-- Algebraic equivalence of Verification Check 2b (`main.tex:278`). -/
theorem checkAlphaW_iff (B : BilinearGroup p G GT) (Q : QAP (ZMod p) I N)
    (td : PinocchioTrapdoor p) (π : PinocchioProof G) (a b : ZMod p)
    (ha : π.gW = B.gpow B.gen a) (hb : π.gAlphaW = B.gpow B.gen b) :
    checkAlphaW B (pinocchioVerifKey B Q td) π ↔ b = td.alphaW * a := by
  dsimp only [checkAlphaW, pinocchioVerifKey]
  rw [ha, hb, B.pairing_gpow, B.pairing_gpow_left, B.pairing_gen_gtpow_inj, mul_comm]

/-- Algebraic equivalence of Verification Check 2c (`main.tex:278`). -/
theorem checkAlphaK_iff (B : BilinearGroup p G GT) (Q : QAP (ZMod p) I N)
    (td : PinocchioTrapdoor p) (π : PinocchioProof G) (a b : ZMod p)
    (ha : π.gK = B.gpow B.gen a) (hb : π.gAlphaK = B.gpow B.gen b) :
    checkAlphaK B (pinocchioVerifKey B Q td) π ↔ b = td.alphaK * a := by
  dsimp only [checkAlphaK, pinocchioVerifKey]
  rw [ha, hb, B.pairing_gpow, B.pairing_gpow_left, B.pairing_gen_gtpow_inj, mul_comm]

/-- Algebraic equivalence of Verification Check 3 (`main.tex:279-283`): whenever `γ ≠ 0`, a
proof passes Check 3 if and only if `Z = β (r_v V + r_w W + r_k K)`. -/
theorem checkConsistency_iff_eval_eq (B : BilinearGroup p G GT) (Q : QAP (ZMod p) I N)
    (td : PinocchioTrapdoor p) (hgamma : td.gamma ≠ 0)
    (π : PinocchioProof G) (V W K Z : ZMod p)
    (hV : π.gV = B.gpow (genV B td) V) (hW : π.gW = B.gpow (genW B td) W)
    (hK : π.gK = B.gpow (genK B td) K) (hZ : π.gZ = B.gpow B.gen Z) :
    checkConsistency B (pinocchioVerifKey B Q td) π ↔
      Z = td.beta * (td.rV * V + td.rW * W + td.rK * K) := by
  simp only [checkConsistency, pinocchioVerifKey, hV, hW, hK, hZ, genV, genW, genK,
    B.gpow_mul, ← B.gpow_add]
  rw [B.pairing_gpow, B.pairing_gpow, B.pairing_gen_gtpow_inj]
  have hR : (td.rV * V + td.rW * W + td.rK * K) * (td.beta * td.gamma) =
      td.beta * (td.rV * V + td.rW * W + td.rK * K) * td.gamma := by ring
  rw [hR, mul_left_inj' hgamma]

/-- Completeness of the Pinocchio protocol (`main.tex:231-285`): for every QAP `Q`, every valid
solution `t` with quotient `Q.polyF t = H * Q.target` and `H.natDegree ≤ N`, and every trapdoor
`td`, the proof generated by `pinocchioProve` passes all three verification checks. -/
theorem pinocchio_complete (B : BilinearGroup p G GT) (Q : QAP (ZMod p) I N)
    (td : PinocchioTrapdoor p) {t : I → ZMod p} {H : Polynomial (ZMod p)}
    (hHT : Q.polyF t = H * Q.target) (hHdeg : H.natDegree ≤ N) :
    PinocchioVerify B (pinocchioVerifKey B Q td)
      (pinocchioProve B (pinocchioEvalKey B Q td) t H) := by
  have hev := pinocchioProve_eq_trapdoor_eval B Q td t hHdeg
  have hV := congrArg PinocchioProof.gV hev
  have hW := congrArg PinocchioProof.gW hev
  have hK := congrArg PinocchioProof.gK hev
  have hH := congrArg PinocchioProof.gH hev
  have hAV := congrArg PinocchioProof.gAlphaV hev
  have hAW := congrArg PinocchioProof.gAlphaW hev
  have hAK := congrArg PinocchioProof.gAlphaK hev
  have hZ := congrArg PinocchioProof.gZ hev
  dsimp only at hV hW hK hH hAV hAW hAK hZ
  have hpoly :
      (Q.evalV t).eval td.s * (Q.evalW t).eval td.s =
        Q.target.eval td.s * H.eval td.s + (Q.evalK t).eval td.s := by
    have h0 := congrArg (Polynomial.eval td.s) hHT
    rw [Q.eval_polyF_eq, Polynomial.eval_mul] at h0
    linear_combination h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Check 1: divisibility
    simp only [checkDivisibility, pinocchioVerifKey, hV, hW, hK, hH, genV, genW, genK,
      B.gpow_mul, B.pairing_gpow, B.pairing_gpow_left, ← B.gtpow_add]
    congr 1
    rw [PinocchioTrapdoor.rK]
    linear_combination td.rV * td.rW * hpoly
  · -- Check 2a: α_v
    rw [checkAlphaV_iff B Q td _ (td.rV * (Q.evalV t).eval td.s)
        (td.rV * (td.alphaV * (Q.evalV t).eval td.s))
        (by rw [hV, genV, B.gpow_mul]) (by rw [hAV, genV, B.gpow_mul])]
    ring
  · -- Check 2b: α_w
    rw [checkAlphaW_iff B Q td _ (td.rW * (Q.evalW t).eval td.s)
        (td.rW * (td.alphaW * (Q.evalW t).eval td.s))
        (by rw [hW, genW, B.gpow_mul]) (by rw [hAW, genW, B.gpow_mul])]
    ring
  · -- Check 2c: α_k
    rw [checkAlphaK_iff B Q td _ (td.rK * (Q.evalK t).eval td.s)
        (td.rK * (td.alphaK * (Q.evalK t).eval td.s))
        (by rw [hK, genK, B.gpow_mul]) (by rw [hAK, genK, B.gpow_mul])]
    ring
  · -- Check 3: same linear combination coefficients
    simp only [checkConsistency, pinocchioVerifKey, hV, hW, hK, hZ, genV, genW, genK,
      B.gpow_mul, ← B.gpow_add]
    rw [B.pairing_gpow, B.pairing_gpow]
    congr 1
    ring

/-- Algebraic soundness of Pinocchio against cheating polynomial proofs (`main.tex:228,269-273`):
if `t'` is not a valid QAP solution and `H.natDegree ≤ N`, then for any fixed trapdoor `td₀` with
`r_v ≠ 0` and `r_w ≠ 0`, the fraction of secret evaluation points `s ∈ ZMod p` for which the
prover's witness passes `PinocchioVerify` is at most `2N / p`. -/
theorem pinocchio_polynomial_soundness_prob_le [DecidableEq GT] (B : BilinearGroup p G GT)
    (Q : QAP (ZMod p) I N) (hdeg : Q.HasDegreeBound) (htdeg : Q.target.natDegree = N)
    (td₀ : PinocchioTrapdoor p) (hrV : td₀.rV ≠ 0) (hrW : td₀.rW ≠ 0)
    {t' : I → ZMod p} (hnot : ¬ Q.IsSolution t') {H : Polynomial (ZMod p)}
    (hHdeg : H.natDegree ≤ N) :
    ((Finset.univ.filter fun s : ZMod p ↦
        PinocchioVerify B (pinocchioVerifKey B Q (td₀.withS s))
          (pinocchioProve B (pinocchioEvalKey B Q (td₀.withS s)) t' H)).card : ℚ) / p ≤
      (2 * N : ℚ) / p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsub :
      (Finset.univ.filter fun s : ZMod p ↦
        PinocchioVerify B (pinocchioVerifKey B Q (td₀.withS s))
          (pinocchioProve B (pinocchioEvalKey B Q (td₀.withS s)) t' H)) ⊆
      (Finset.univ.filter fun s : ZMod p ↦
        (Q.polyF t').eval s = H.eval s * Q.target.eval s) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    let td : PinocchioTrapdoor p := td₀.withS s
    have hev := pinocchioProve_eq_trapdoor_eval B Q td t' hHdeg
    have hV := congrArg PinocchioProof.gV hev
    have hW := congrArg PinocchioProof.gW hev
    have hK := congrArg PinocchioProof.gK hev
    have hH := congrArg PinocchioProof.gH hev
    dsimp only at hV hW hK hH
    have hchk : checkDivisibility B (pinocchioVerifKey B Q td)
        (pinocchioProve B (pinocchioEvalKey B Q td) t' H) := hs.1
    have hEq := (checkDivisibility_iff_eval_eq B Q td hrV hrW _
      ((Q.evalV t').eval s) ((Q.evalW t').eval s) ((Q.evalK t').eval s) (H.eval s)
      hV hW hK hH).mp hchk
    rw [Q.eval_polyF_eq, hEq, mul_comm]
    rfl
  have hcard :
      (Finset.univ.filter fun s : ZMod p ↦
        PinocchioVerify B (pinocchioVerifKey B Q (td₀.withS s))
          (pinocchioProve B (pinocchioEvalKey B Q (td₀.withS s)) t' H)).card ≤ 2 * N :=
    (Finset.card_le_card hsub).trans (qap_card_false_acceptance_le hdeg htdeg hnot hHdeg)
  have hle : (((Finset.univ.filter fun s : ZMod p ↦
      PinocchioVerify B (pinocchioVerifKey B Q (td₀.withS s))
        (pinocchioProve B (pinocchioEvalKey B Q (td₀.withS s)) t' H)).card : ℕ) : ℚ) ≤
      (2 * N : ℚ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- End-to-end compilation pipeline completeness (`main.tex:162-286`): every arithmetic circuit
`c : Circuit (arithSignature (ZMod p)) n m`, every distinct gate-root embedding `r`, every input
`x`, and every trapdoor `td` admit a bounded-degree quotient `H` whose Pinocchio proof passes
`PinocchioVerify`. -/
theorem pinocchio_end_to_end_circuit_complete (B : BilinearGroup p G GT) {n m : ℕ}
    (c : Circuit (arithSignature (ZMod p)) n m) (r : Fin c.size ↪ ZMod p)
    (x : Fin n → ZMod p) (td : PinocchioTrapdoor p) :
    ∃ H : Polynomial (ZMod p),
      H.natDegree ≤ c.size ∧
        PinocchioVerify B
          (pinocchioVerifKey B (compileCircuitToQAP c r) td)
          (pinocchioProve B (pinocchioEvalKey B (compileCircuitToQAP c r) td)
            (circuitTraceSolution c x) H) := by
  obtain ⟨H, hHT, hHdeg⟩ :=
    compileCircuitToQAP_exists_quotient_degree_le c r (isCircuitSolution_circuitTraceSolution c x)
  exact ⟨H, hHdeg, pinocchio_complete B (compileCircuitToQAP c r) td hHT hHdeg⟩

end PinocchioProtocol

/-! ### Concrete End-to-End Witness & Formalization-Note Counterexamples -/

/-- Prime instance for `101` used in the end-to-end Pinocchio 3-coloring witness. -/
local instance instFactPrime101Pinocchio : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- Prime instance for `5` used in the generator-typo counterexample. -/
local instance instFactPrime5Pinocchio : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-trivial trapdoor over `ZMod 101` used in the end-to-end witness. -/
def wheelGraph5Trapdoor : PinocchioTrapdoor 101 :=
  ⟨3, 5, 37, 7, 11, 13, 17, 19⟩

/-- Unconditional non-degenerate end-to-end witness of the full Pinocchio pipeline on the paper's
5-vertex 3-coloring circuit `circuitF1` over `ZMod 101` with concrete bilinear group
`zmodBilinearGroup 101` and non-trivial trapdoor `wheelGraph5Trapdoor`. -/
theorem pinocchio_wheelGraph5_witness :
    ∃ H : Polynomial (ZMod 101),
      H.natDegree ≤ (circuitF1 (ZMod 101)).size ∧
        PinocchioVerify (zmodBilinearGroup 101)
          (pinocchioVerifKey (zmodBilinearGroup 101)
            (compileCircuitToQAP (circuitF1 (ZMod 101)) circuitF1ZMod101Roots)
            wheelGraph5Trapdoor)
          (pinocchioProve (zmodBilinearGroup 101)
            (pinocchioEvalKey (zmodBilinearGroup 101)
              (compileCircuitToQAP (circuitF1 (ZMod 101)) circuitF1ZMod101Roots)
              wheelGraph5Trapdoor)
            (circuitTraceSolution (circuitF1 (ZMod 101)) ![1, 2, 3, 2, 3]) H) :=
  pinocchio_end_to_end_circuit_complete (zmodBilinearGroup 101) (circuitF1 (ZMod 101))
    circuitF1ZMod101Roots ![1, 2, 3, 2, 3] wheelGraph5Trapdoor

/-- Formalization-note counterexample (`main.tex:234`): using the literal typo
`g_v = g_w = g_k = g^{r_v}` (instead of `g_v = g^{r_v}`, `g_w = g^{r_w}`, `g_k = g^{r_v r_w}`)
breaks Verification Check 1 on an honest QAP solution (here `p = 5`, `r_v = 2`, `v(s) = w(s) =
k(s) = 1`, `T(s) = 0`, `H(s) = 0`, where `v(s) w(s) - k(s) = 0 = H(s) T(s)` yet
`E(g^{r_v · 1}, g^{r_v · 1}) = E(g, g)^4 ≠ E(g, g)^2 = E(g^{r_v · 0}, g^0) · E(g^{r_v · 1}, g)`). -/
theorem literal_generator_typo_breaks_checkDivisibility :
    (zmodBilinearGroup 5).pairing
        ((zmodBilinearGroup 5).gpow ((zmodBilinearGroup 5).gpow (zmodBilinearGroup 5).gen 2) 1)
        ((zmodBilinearGroup 5).gpow ((zmodBilinearGroup 5).gpow (zmodBilinearGroup 5).gen 2) 1) ≠
      (zmodBilinearGroup 5).pairing
          ((zmodBilinearGroup 5).gpow ((zmodBilinearGroup 5).gpow (zmodBilinearGroup 5).gen 2) 0)
          ((zmodBilinearGroup 5).gpow (zmodBilinearGroup 5).gen 0) *
        (zmodBilinearGroup 5).pairing
          ((zmodBilinearGroup 5).gpow ((zmodBilinearGroup 5).gpow (zmodBilinearGroup 5).gen 2) 1)
          (zmodBilinearGroup 5).gen := by
  let B := zmodBilinearGroup 5
  let gV := B.gpow B.gen (2 : ZMod 5)
  intro hEq
  have h1 : B.pairing (B.gpow gV 1) (B.gpow gV 1) =
      B.gtpow (B.pairing B.gen B.gen) (4 : ZMod 5) := by
    simp only [gV, B.gpow_one, B.pairing_gpow]
    norm_num
  have h2 : B.pairing (B.gpow gV 0) (B.gpow B.gen 0) * B.pairing (B.gpow gV 1) B.gen =
      B.gtpow (B.pairing B.gen B.gen) (2 : ZMod 5) := by
    simp only [gV, B.gpow_zero, B.gpow_one, B.pairing_one_left, one_mul, B.pairing_gpow_left]
  rw [h1, h2, B.pairing_gen_gtpow_inj] at hEq
  exact absurd hEq (by decide)

/-- Formalization-note counterexample (`main.tex:224`): the multiplicative group `(ZMod 5)ˣ` of
`ZMod 5` has order `4 ≠ 5`, so exponentiating a generator `g = 2 ∈ (ZMod 5)ˣ` by `ZMod 5`
representatives violates `g ^ (a + b).val = g ^ a.val * g ^ b.val` (at `a = b = 3`,
`2 ^ (3 + 3 : ZMod 5).val = 2 ^ 1 = 2 ≠ 4 = 2 ^ 3 * 2 ^ 3`); hence Pinocchio requires a
prime-order pairing group of order `p = |F|` rather than `Fˣ`. -/
theorem mult_group_order_mismatch_counterexample :
    ∃ (g : (ZMod 5)ˣ) (a b : ZMod 5),
      g ^ (a + b).val ≠ g ^ a.val * g ^ b.val := by
  refine ⟨Units.mkOfMulEqOne (2 : ZMod 5) 3 (by decide), 3, 3, ?_⟩
  decide

end Papers.arxiv_2401_02935
