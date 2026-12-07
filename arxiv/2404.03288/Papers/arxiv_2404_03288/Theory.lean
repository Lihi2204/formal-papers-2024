module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Sac-Épée, "Small degree Salem
   numbers with trace -3", arXiv:2404.03288, https://arxiv.org/abs/2404.03288. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.ModularIrreducibility
public import PaperLib.NumberTheory.AlgebraicIntegers.SalemCorrespondence
public import PaperLib.NumberTheory.AlgebraicIntegers.TotallyPositive

import PaperLib.Algebra.Polynomial.JoukowskyLift
import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
import PaperLib.NumberTheory.AlgebraicIntegers.SalemTrace
import Papers.arxiv_2404_03288.FlammangCert17Part2
import Papers.arxiv_2404_03288.FlammangCert18Part2
import Papers.arxiv_2404_03288.FlammangCert19Part2
import Papers.arxiv_2404_03288.FlammangCert20Part2

/-!
# Theory and Computable Row Certification for Trace `-3` Salem Numbers

This module formalizes the theoretical results and computable certification machinery for
Jean-Marc Sac-Épée, *"Small degree Salem numbers with trace $-3$"*, under standard Lean axioms:

1. **Computable `List ℤ` certification (`@[expose]`)**: exact integer-list arithmetic
   (`listAddZ`, `mulZ`, `shiftPlusTwoZ`, `shiftedLiftList`, `selfRecipFromDescHalf`) and kernel-
   decidable row checks (`salemRowCheckBase`, `salemRowSingleBool`, `salemRowPairBool`).
2. **Row predicate and certification combinators**: `IsTraceNegThreeSalemPair` together with
   `intListToPoly_shiftedLiftList`, `certify_salem_row_single`, and `certify_salem_row_pair`.
3. **Section 1 basic properties and families**: `salem_minimal_poly_basic`,
   `quarticSalemPoly_isSalem` ($X^4 - n X^3 - (2n+1) X^2 - n X + 1$, $n \ge 1$), and
   `sexticZeroTracePoly_isSalem` ($X^6 - X^4 - 2 X^3 - X^2 + 1$).
4. **Sections 2.1–2.2 correspondence and root bounds**: `salem_trace_neg_three_forward`,
   `salem_trace_neg_three_converse`, unconditional Table 1 root bounds
   `table1_deg17_root_interval`–`table1_deg20_root_interval`, the unconditional Smyth bound
   `table1_unconditional_smyth_bound`, and `alternatingSigns_linear_feasibility`.
-/

public section

namespace Papers.arxiv_2404_03288

section ComputableCertification

open Polynomial

/-- Pointwise addition of lowest-to-highest integer coefficient lists without extra trailing
zeros. -/
@[expose] def listAddZ : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAddZ xs ys

/-- Convolution product of lowest-to-highest integer coefficient lists, returning `[]` whenever
either factor is empty so list lengths remain tight. -/
@[expose] def mulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x == 0 then 0 :: mulZ xs (y :: ys)
    else listAddZ ((y :: ys).map (x * ·)) (0 :: mulZ xs (y :: ys))

/-- Compute the lowest-to-highest coefficient list of `Q.comp (X + C 2)` from `q`. -/
@[expose] def shiftPlusTwoZ (q : List ℤ) : List ℤ :=
  q.foldr (fun c acc ↦ listAddZ [c] (mulZ [2, 1] acc)) []

/-- Compute the lowest-to-highest coefficient list of `shiftedReciprocalLift (q.length - 1) Q`
directly from `q : List ℤ`. -/
@[expose] def shiftedLiftList (q : List ℤ) : List ℤ :=
  match shiftPlusTwoZ q with
  | [] => []
  | c₀ :: rest => go [c₀] [1, 0, 1] rest
where
  /-- Iterative step mirroring `reciprocalLift_succ`. -/
  go (acc pow : List ℤ) : List ℤ → List ℤ
    | [] => acc
    | c :: cs => go (listAddZ (0 :: acc) (pow.map (c * ·))) (mulZ [1, 0, 1] pow) cs

/-- Reconstruct the full lowest-to-highest palindrome from the descending top half
`[a_{2d}, ..., a_d]`. -/
@[expose] def selfRecipFromDescHalf (half : List ℤ) : List ℤ :=
  half.dropLast ++ half.reverse

/-- Base computable certification check for a candidate totally positive polynomial `q` of degree
`d ≥ 2`, rational root separators `seps`, descending half `pHalf`, root upper bound
`bNum / bDen`, and Salem root approximation `aNum / 10 ^ 10`. -/
@[expose] def salemRowCheckBase (q : List ℤ) (seps : List (ℤ × ℤ)) (pHalf : List ℤ)
    (bNum bDen aNum : ℤ) : Bool :=
  let d := q.length - 1
  let pList := selfRecipFromDescHalf pHalf
  isMonicIntList q && decide (2 ≤ d) && (q.length == d + 1) &&
  (-(q.getD (d - 1) 0) == 2 * (d : ℤ) - 3) && alternatingSignsBool q seps &&
  decide (0 ≤ (seps.getD 0 (0, 1)).1) &&
  ((seps.getD (q.length - 2) (0, 1)).1 == 4 * (seps.getD (q.length - 2) (0, 1)).2) &&
  decide (0 < bDen) &&
  decide ((seps.getD d (0, 1)).1 * bDen < bNum * (seps.getD d (0, 1)).2) &&
  (shiftedLiftList q == pList) && (-(pList.getD (2 * d - 1) 0) == -3) &&
  decide ((10 ^ 10 : ℤ) < aNum - 1) &&
  decide (evalHomogZ pList (aNum - 1) (10 ^ 10) < 0) &&
  decide (0 < evalHomogZ pList (aNum + 1) (10 ^ 10))

/-- Single-prime computable certification check combining Rabin irreducibility modulo `p` with
`salemRowCheckBase`. -/
@[expose] def salemRowSingleBool (p : ℕ) (q : List ℤ) (seps : List (ℤ × ℤ)) (pHalf : List ℤ)
    (bNum bDen aNum : ℤ) : Bool :=
  rabinIrredBool p (intListMod p q) && salemRowCheckBase q seps pHalf bNum bDen aNum

/-- Two-prime computable certification check combining disjoint factor-degree certificates modulo
`p₁` and `p₂` with `salemRowCheckBase`. -/
@[expose] def salemRowPairBool (p₁ p₂ : ℕ) (q : List ℤ) (seps : List (ℤ × ℤ)) (pHalf : List ℤ)
    (L₁ L₂ : List (List ℕ)) (bNum bDen aNum : ℤ) : Bool :=
  twoPrimeDisjointDegsBool p₁ p₂ q L₁ L₂ && salemRowCheckBase q seps pHalf bNum bDen aNum

end ComputableCertification

end Papers.arxiv_2404_03288

end

public section

namespace Papers.arxiv_2404_03288

open Polynomial Real

section PredicateAndEquations

/-- Definitional expansion of `selfRecipFromDescHalf`. -/
theorem selfRecipFromDescHalf_def (half : List ℤ) :
    selfRecipFromDescHalf half = half.dropLast ++ half.reverse := by rfl

/-- Definitional expansion of `salemRowCheckBase`. -/
theorem salemRowCheckBase_def (q : List ℤ) (seps : List (ℤ × ℤ)) (pHalf : List ℤ)
    (bNum bDen aNum : ℤ) :
    salemRowCheckBase q seps pHalf bNum bDen aNum =
      let d := q.length - 1
      let pList := selfRecipFromDescHalf pHalf
      isMonicIntList q && decide (2 ≤ d) && (q.length == d + 1) &&
      (-(q.getD (d - 1) 0) == 2 * (d : ℤ) - 3) && alternatingSignsBool q seps &&
      decide (0 ≤ (seps.getD 0 (0, 1)).1) &&
      ((seps.getD (q.length - 2) (0, 1)).1 == 4 * (seps.getD (q.length - 2) (0, 1)).2) &&
      decide (0 < bDen) &&
      decide ((seps.getD d (0, 1)).1 * bDen < bNum * (seps.getD d (0, 1)).2) &&
      (shiftedLiftList q == pList) && (-(pList.getD (2 * d - 1) 0) == -3) &&
      decide ((10 ^ 10 : ℤ) < aNum - 1) &&
      decide (evalHomogZ pList (aNum - 1) (10 ^ 10) < 0) &&
      decide (0 < evalHomogZ pList (aNum + 1) (10 ^ 10)) := by rfl

/-- Definitional expansion of `salemRowSingleBool`. -/
theorem salemRowSingleBool_def (p : ℕ) (q : List ℤ) (seps : List (ℤ × ℤ)) (pHalf : List ℤ)
    (bNum bDen aNum : ℤ) :
    salemRowSingleBool p q seps pHalf bNum bDen aNum =
      (rabinIrredBool p (intListMod p q) &&
        salemRowCheckBase q seps pHalf bNum bDen aNum) := by rfl

/-- Definitional expansion of `salemRowPairBool`. -/
theorem salemRowPairBool_def (p₁ p₂ : ℕ) (q : List ℤ) (seps : List (ℤ × ℤ)) (pHalf : List ℤ)
    (L₁ L₂ : List (List ℕ)) (bNum bDen aNum : ℤ) :
    salemRowPairBool p₁ p₂ q seps pHalf L₁ L₂ bNum bDen aNum =
      (twoPrimeDisjointDegsBool p₁ p₂ q L₁ L₂ &&
        salemRowCheckBase q seps pHalf bNum bDen aNum) := by rfl

/-- Specification of a matched pair `(Q, P)` of degree-`d` totally positive polynomial `Q` of
trace `2 * d - 3` (having `d - 1` roots in `(0, 4)`, one root above `4`, and all roots in
`(0, bound)`) and its degree-`2 * d` Salem polynomial lift `P` of trace `-3` with unique Salem
root `β` within `10 ^ (-10 : ℤ)` of `approx`. -/
def IsTraceNegThreeSalemPair (d : ℕ) (Q P : ℤ[X]) (bound approx : ℝ) : Prop :=
  Q.Monic ∧ Q.natDegree = d ∧ -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3 ∧
  Irreducible Q ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
  (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
  (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
  (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
  (∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < bound) ∧
  P = shiftedReciprocalLift d Q ∧ P.Monic ∧ P.natDegree = 2 * d ∧ P.IsSelfReciprocal ∧
  -(P.coeff (2 * d - 1)) = -3 ∧ Irreducible P ∧ Irreducible (P.map (Int.castRingHom ℚ)) ∧
  ∃ β : ℝ, 1 < β ∧ aeval β P = 0 ∧ β.IsSalem ∧ minpoly ℤ β = P ∧
    minpoly ℚ β = P.map (Int.castRingHom ℚ) ∧ (∀ x : ℝ, 1 < x → aeval x P = 0 → x = β) ∧
    |β - approx| < (10 : ℝ) ^ (-10 : ℤ)

/-- Unapplied definitional equality for `IsTraceNegThreeSalemPair`. -/
theorem isTraceNegThreeSalemPair_def :
    IsTraceNegThreeSalemPair = fun (d : ℕ) (Q P : ℤ[X]) (bound approx : ℝ) ↦
      Q.Monic ∧ Q.natDegree = d ∧ -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3 ∧
      Irreducible Q ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
      (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
      (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
      (∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < bound) ∧
      P = shiftedReciprocalLift d Q ∧ P.Monic ∧ P.natDegree = 2 * d ∧ P.IsSelfReciprocal ∧
      -(P.coeff (2 * d - 1)) = -3 ∧ Irreducible P ∧ Irreducible (P.map (Int.castRingHom ℚ)) ∧
      ∃ β : ℝ, 1 < β ∧ aeval β P = 0 ∧ β.IsSalem ∧ minpoly ℤ β = P ∧
        minpoly ℚ β = P.map (Int.castRingHom ℚ) ∧ (∀ x : ℝ, 1 < x → aeval x P = 0 → x = β) ∧
        |β - approx| < (10 : ℝ) ^ (-10 : ℤ) := by rfl

/-- Characterization equivalence for `IsTraceNegThreeSalemPair`. -/
@[simp] theorem isTraceNegThreeSalemPair_iff (d : ℕ) (Q P : ℤ[X]) (bound approx : ℝ) :
    IsTraceNegThreeSalemPair d Q P bound approx ↔
      Q.Monic ∧ Q.natDegree = d ∧ -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3 ∧
      Irreducible Q ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
      (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
      (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
      (∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < bound) ∧
      P = shiftedReciprocalLift d Q ∧ P.Monic ∧ P.natDegree = 2 * d ∧ P.IsSelfReciprocal ∧
      -(P.coeff (2 * d - 1)) = -3 ∧ Irreducible P ∧ Irreducible (P.map (Int.castRingHom ℚ)) ∧
      ∃ β : ℝ, 1 < β ∧ aeval β P = 0 ∧ β.IsSalem ∧ minpoly ℤ β = P ∧
        minpoly ℚ β = P.map (Int.castRingHom ℚ) ∧ (∀ x : ℝ, 1 < x → aeval x P = 0 → x = β) ∧
        |β - approx| < (10 : ℝ) ^ (-10 : ℤ) := by rfl

end PredicateAndEquations

section LiftAndCertificationSoundness

private lemma intListToPoly_listAddZ :
    ∀ xs ys : List ℤ, intListToPoly (listAddZ xs ys) = intListToPoly xs + intListToPoly ys
  | [], _ => by simp [listAddZ, intListToPoly_nil]
  | _ :: xs, [] => by simp [listAddZ, intListToPoly_nil]
  | x :: xs, y :: ys => by
    simp only [listAddZ, intListToPoly_cons, map_add, intListToPoly_listAddZ xs ys]
    ring

private lemma intListToPoly_map_mul (c : ℤ) :
    ∀ l : List ℤ, intListToPoly (l.map (c * ·)) = C c * intListToPoly l
  | [] => by simp [intListToPoly_nil]
  | a :: l => by
    simp only [List.map_cons, intListToPoly_cons, map_mul, intListToPoly_map_mul c l]
    ring

private lemma intListToPoly_mulZ :
    ∀ xs ys : List ℤ, intListToPoly (mulZ xs ys) = intListToPoly xs * intListToPoly ys
  | [], _ => by simp [mulZ, intListToPoly_nil]
  | _ :: _, [] => by simp [mulZ, intListToPoly_nil]
  | x :: xs, y :: ys => by
    simp only [mulZ]
    split_ifs with hx
    · have hx0 : x = 0 := beq_iff_eq.mp hx
      simp only [intListToPoly_cons, hx0, map_zero, zero_add,
        intListToPoly_mulZ xs (y :: ys)]
      ring
    · simp only [intListToPoly_listAddZ, intListToPoly_map_mul, intListToPoly_cons,
        map_zero, zero_add, intListToPoly_mulZ xs (y :: ys)]
      ring

private lemma intListToPoly_shiftPlusTwoZ :
    ∀ q : List ℤ, intListToPoly (shiftPlusTwoZ q) = (intListToPoly q).comp (X + C 2)
  | [] => by simp [shiftPlusTwoZ, intListToPoly_nil]
  | c :: q => by
    have ih := intListToPoly_shiftPlusTwoZ q
    change intListToPoly (listAddZ [c] (mulZ [2, 1] (shiftPlusTwoZ q))) = _
    rw [intListToPoly_listAddZ, intListToPoly_mulZ, ih]
    have hc : intListToPoly [c] = C c := by simp [intListToPoly_cons, intListToPoly_nil]
    have h21 : intListToPoly [2, 1] = X + C 2 := by
      simp only [intListToPoly_cons, intListToPoly_nil, mul_zero, add_zero, mul_one, C_1]
      ring
    rw [hc, h21, intListToPoly_cons, add_comp, C_comp, mul_comp, X_comp]

private lemma length_listAddZ :
    ∀ xs ys : List ℤ, (listAddZ xs ys).length = max xs.length ys.length
  | [], ys => by simp [listAddZ]
  | x :: xs, [] => by simp [listAddZ]
  | x :: xs, y :: ys => by
    simp only [listAddZ, List.length_cons, length_listAddZ xs ys]
    omega

private lemma mulZ_two_one_length :
    ∀ l : List ℤ, l ≠ [] → (mulZ [2, 1] l).length = l.length + 1
  | [], hl => (hl rfl).elim
  | a :: t, _ => by
    have h1 : mulZ [1] (a :: t) = listAddZ ((a :: t).map (1 * ·)) [0] := by
      simp [mulZ]
    have hlen1 : (mulZ [1] (a :: t)).length = t.length + 1 := by
      rw [h1, length_listAddZ, List.length_map, List.length_cons, List.length_singleton]
      omega
    have h2 : mulZ [2, 1] (a :: t) =
        listAddZ ((a :: t).map (2 * ·)) (0 :: mulZ [1] (a :: t)) := by
      simp [mulZ]
    rw [h2, length_listAddZ, List.length_map, List.length_cons, List.length_cons, hlen1]
    omega

private lemma length_shiftPlusTwoZ :
    ∀ q : List ℤ, (shiftPlusTwoZ q).length = q.length
  | [] => rfl
  | c :: t => by
    change (listAddZ [c] (mulZ [2, 1] (shiftPlusTwoZ t))).length = t.length + 1
    have ih := length_shiftPlusTwoZ t
    cases ht : t with
    | nil => simp [shiftPlusTwoZ, mulZ, listAddZ]
    | cons a as =>
      rw [ht] at ih
      have hne : shiftPlusTwoZ (a :: as) ≠ [] := by
        intro h0
        rw [h0] at ih
        simp at ih
      rw [length_listAddZ, List.length_singleton, mulZ_two_one_length _ hne, ih,
        List.length_cons]
      omega

private lemma shiftedLiftList_go_spec (G : ℤ[X]) :
    ∀ (cs acc pow : List ℤ) (k : ℕ),
      intListToPoly acc = reciprocalLift k G →
      intListToPoly pow = (X ^ 2 + 1 : ℤ[X]) ^ (k + 1) →
      (∀ j (hj : j < cs.length), G.coeff (k + 1 + j) = cs[j]'hj) →
      intListToPoly (shiftedLiftList.go acc pow cs) =
        reciprocalLift (k + cs.length) G
  | [], acc, _, k, hacc, _, _ => by simpa [shiftedLiftList.go] using hacc
  | c :: cs, acc, pow, k, hacc, hpow, hcoeff => by
    rw [shiftedLiftList.go]
    have hc : G.coeff (k + 1) = c := by simpa using hcoeff 0 (Nat.zero_lt_succ _)
    have hacc' : intListToPoly (listAddZ (0 :: acc) (pow.map (c * ·))) =
        reciprocalLift (k + 1) G := by
      rw [intListToPoly_listAddZ, intListToPoly_cons, map_zero, zero_add, hacc,
        intListToPoly_map_mul, hpow, ← hc, ← reciprocalLift_succ]
    have hpow' : intListToPoly (mulZ [1, 0, 1] pow) = (X ^ 2 + 1 : ℤ[X]) ^ (k + 1 + 1) := by
      rw [intListToPoly_mulZ, hpow]
      have h101 : intListToPoly [1, 0, 1] = (X ^ 2 + 1 : ℤ[X]) := by
        rw [intListToPoly_cons, intListToPoly_cons, intListToPoly_cons, intListToPoly_nil]
        simp only [map_zero, map_one, mul_zero, add_zero, mul_one]
        ring
      rw [h101, ← pow_succ']
    have hcoeff' : ∀ j (hj : j < cs.length), G.coeff (k + 1 + 1 + j) = cs[j]'hj := by
      intro j hj
      rw [show k + 1 + 1 + j = k + 1 + (j + 1) by omega]
      exact hcoeff (j + 1) (Nat.succ_lt_succ hj)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 cs.length] using
      shiftedLiftList_go_spec G cs _ _ (k + 1) hacc' hpow' hcoeff'

/-- Soundness of `shiftedLiftList`: for any nonempty coefficient list `q`, `shiftedLiftList q`
represents `Polynomial.shiftedReciprocalLift (q.length - 1) (intListToPoly q)`. -/
theorem intListToPoly_shiftedLiftList {q : List ℤ} (hq : q ≠ []) :
    intListToPoly (shiftedLiftList q) =
      shiftedReciprocalLift (q.length - 1) (intListToPoly q) := by
  have hlen : (shiftPlusTwoZ q).length = q.length := length_shiftPlusTwoZ q
  cases hg : shiftPlusTwoZ q with
  | nil =>
    have hq0 : q.length = 0 := by rw [← hlen, hg]; rfl
    exact (hq (List.length_eq_zero_iff.mp hq0)).elim
  | cons c₀ rest =>
    set G : ℤ[X] := (intListToPoly q).comp (X + C 2)
    have hG : intListToPoly (shiftPlusTwoZ q) = G := intListToPoly_shiftPlusTwoZ q
    have hG_list : intListToPoly (c₀ :: rest) = G := hg ▸ hG
    have hc₀ : G.coeff 0 = c₀ := by
      rw [← hG_list, coeff_intListToPoly]
      rfl
    have hacc0 : intListToPoly [c₀] = reciprocalLift 0 G := by
      rw [reciprocalLift_zero_left, hc₀, intListToPoly_cons, intListToPoly_nil, mul_zero,
        add_zero]
    have hpow0 : intListToPoly [1, 0, 1] = (X ^ 2 + 1 : ℤ[X]) ^ (0 + 1) := by
      rw [pow_one, intListToPoly_cons, intListToPoly_cons, intListToPoly_cons, intListToPoly_nil]
      simp only [map_zero, map_one, mul_zero, add_zero, mul_one]
      ring
    have hcoeff0 : ∀ j (hj : j < rest.length), G.coeff (0 + 1 + j) = rest[j]'hj := by
      intro j hj
      rw [← hG_list, coeff_intListToPoly, zero_add, add_comm 1 j]
      simp [List.getElem?_eq_getElem hj]
    have hgo := shiftedLiftList_go_spec G rest [c₀] [1, 0, 1] 0 hacc0 hpow0 hcoeff0
    have hrest : rest.length = q.length - 1 := by
      have := congrArg List.length hg
      rw [hlen] at this
      simp only [List.length_cons] at this
      omega
    rw [shiftedLiftList, hg]
    dsimp only
    rw [hgo, zero_add, hrest, shiftedReciprocalLift_apply]

private lemma intListTrim_eq_self_of_getLast?_eq_some_one :
    ∀ {q : List ℤ}, q.getLast? = some 1 → intListTrim q = q
  | [], h => by simp at h
  | [a], h => by
    have ha : a = 1 := by simpa using h
    subst ha
    decide
  | a :: b :: t, h => by
    have htail : (b :: t).getLast? = some 1 := by simpa using h
    have ih := intListTrim_eq_self_of_getLast?_eq_some_one htail
    change (match intListTrim (b :: t) with
      | [] => if a == 0 then [] else [a]
      | r => a :: r) = a :: b :: t
    rw [ih]

private lemma certify_salem_row_of_irred {q : List ℤ} {seps : List (ℤ × ℤ)}
    {pHalf : List ℤ} {bNum bDen aNum : ℤ} {bound approx : ℝ}
    (hirr : Irreducible (intListToPoly q) ∧
      Irreducible ((intListToPoly q).map (Int.castRingHom ℚ)))
    (hbase : salemRowCheckBase q seps pHalf bNum bDen aNum = true)
    (hb : bound = (bNum : ℝ) / (bDen : ℝ))
    (ha : approx = (aNum : ℝ) / (10 : ℝ) ^ 10) :
    IsTraceNegThreeSalemPair (q.length - 1) (intListToPoly q)
      (intListToPoly (selfRecipFromDescHalf pHalf)) bound approx := by
  rw [salemRowCheckBase_def] at hbase
  dsimp only at hbase
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbase
  rcases hbase with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmon_b, hd2⟩, hlen_eq⟩, hq_tr⟩, halt⟩, hs0⟩, hs4⟩, hbDen⟩, hb_lt⟩,
      hpList_eq⟩, hp_tr⟩, ha_gt⟩, hp_neg⟩, hp_pos⟩
  set d := q.length - 1
  set pList := selfRecipFromDescHalf pHalf
  set Q := intListToPoly q
  set P := intListToPoly pList
  have hlast1 : q.getLast? = some 1 := by
    rw [alternatingSignsBool_def] at halt
    simp only [Bool.and_eq_true, beq_iff_eq] at halt
    exact halt.1.1.1.1.1
  have hq_ne : q ≠ [] := fun h0 ↦ by simp [h0] at hlast1
  have htrim : intListTrim q = q := intListTrim_eq_self_of_getLast?_eq_some_one hlast1
  have hQ_mon : Q.Monic := (isMonicIntList_iff q).mp hmon_b
  have hQ_deg : Q.natDegree = d := by rw [natDegree_intListToPoly_of_intListTrim, htrim]
  have hQ_tr : -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3 := by
    simpa [Q, coeff_intListToPoly, List.getD_eq_getElem?_getD] using hq_tr
  obtain ⟨hQ_tp, _, _, _, _, hIoo, hgt, hbounds, _⟩ :=
    roots_split_at_four_of_alternatingSignsBool halt hs0 hs4
  have hseps_len : seps.length = q.length := by
    rw [alternatingSignsBool_def] at halt
    simp only [Bool.and_eq_true, beq_iff_eq] at halt
    exact halt.1.1.1.2
  have hseps_pos : ∀ p ∈ seps, 0 < p.2 := by
    rw [alternatingSignsBool_def] at halt
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at halt
    exact halt.1.1.2
  have hsep_den_pos : 0 < (seps.getD d (0, 1)).2 := by
    have hd_lt : d < seps.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd_lt]
    exact hseps_pos _ (List.getElem_mem hd_lt)
  have hR_lt_bound :
      ((seps.getD d (0, 1)).1 : ℝ) / ((seps.getD d (0, 1)).2 : ℝ) < bound := by
    rw [hb, div_lt_div_iff₀ (Int.cast_pos.mpr hsep_den_pos) (Int.cast_pos.mpr hbDen)]
    exact_mod_cast hb_lt
  have hbounds' : ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < bound := fun r hr ↦
    ⟨(hbounds r hr).1, (hbounds r hr).2.trans hR_lt_bound⟩
  have hP_lift : P = shiftedReciprocalLift d Q := by
    dsimp only [P]; rw [← hpList_eq]; exact intListToPoly_shiftedLiftList hq_ne
  have hP_mon : P.Monic := hP_lift ▸ monic_shiftedReciprocalLift hQ_mon hQ_deg
  have hP_deg : P.natDegree = 2 * d := hP_lift ▸ natDegree_shiftedReciprocalLift hQ_deg
  have hP_sr : P.IsSelfReciprocal := hP_lift ▸ isSelfReciprocal_shiftedReciprocalLift hQ_deg
  have hP_tr : -(P.coeff (2 * d - 1)) = -3 := by
    simpa [P, coeff_intListToPoly, List.getD_eq_getElem?_getD] using hp_tr
  have hP_irr := hP_lift ▸ irreducible_shiftedReciprocalLift_of_countP hd2 hQ_mon hQ_deg hirr.2
    hQ_tp.splits hIoo hgt
  obtain ⟨u₀, ⟨_, _, hu₀_props⟩, _⟩ :=
    isSalem_of_irreducible_shiftedReciprocal_of_countP hd2 hQ_mon hQ_deg hirr.2 hQ_tp.splits
      hIoo hgt
  dsimp only at hu₀_props
  rw [← hP_lift] at hu₀_props
  obtain ⟨hbeta_gt1, hbeta_aeval, hmin_int, hmin_rat, hsalem, huniq, henclose⟩ := hu₀_props
  have hpList_ne : pList ≠ [] := fun hnil ↦ by simp [hnil, evalHomogZ_nil] at hp_pos
  have h10_pos : (0 : ℤ) < 10 ^ 10 := by decide
  have h10R_pos : (0 : ℝ) < ((10 ^ 10 : ℤ) : ℝ) := Int.cast_pos.mpr h10_pos
  have hpow_pos : (0 : ℝ) < ((10 ^ 10 : ℤ) : ℝ) ^ (pList.length - 1) := pow_pos h10R_pos _
  set r₁ : ℝ := ((aNum - 1 : ℤ) : ℝ) / ((10 ^ 10 : ℤ) : ℝ)
  set r₂ : ℝ := ((aNum + 1 : ℤ) : ℝ) / ((10 ^ 10 : ℤ) : ℝ)
  have hr₁_gt1 : 1 < r₁ := by
    dsimp only [r₁]; rw [one_lt_div h10R_pos]; exact_mod_cast ha_gt
  have hr₁_lt_r₂ : r₁ < r₂ := by
    dsimp only [r₁, r₂]; rw [div_lt_div_iff_of_pos_right h10R_pos]; push_cast; linarith
  have hev₁ : (P.map (algebraMap ℤ ℝ)).eval r₁ < 0 := by
    have heq := evalHomogZ_eq_pow_mul_eval hpList_ne (aNum - 1) h10_pos.ne'
    change (evalHomogZ pList (aNum - 1) (10 ^ 10) : ℝ) =
      ((10 ^ 10 : ℤ) : ℝ) ^ (pList.length - 1) * (P.map (algebraMap ℤ ℝ)).eval r₁ at heq
    have hltR : (evalHomogZ pList (aNum - 1) (10 ^ 10) : ℝ) < 0 := Int.cast_lt_zero.mpr hp_neg
    rw [heq] at hltR
    exact neg_of_mul_neg_right hltR hpow_pos.le
  have hev₂ : 0 < (P.map (algebraMap ℤ ℝ)).eval r₂ := by
    have heq := evalHomogZ_eq_pow_mul_eval hpList_ne (aNum + 1) h10_pos.ne'
    change (evalHomogZ pList (aNum + 1) (10 ^ 10) : ℝ) =
      ((10 ^ 10 : ℤ) : ℝ) ^ (pList.length - 1) * (P.map (algebraMap ℤ ℝ)).eval r₂ at heq
    have hgtR : (0 : ℝ) < (evalHomogZ pList (aNum + 1) (10 ^ 10) : ℝ) := Int.cast_pos.mpr hp_pos
    rw [heq] at hgtR
    exact pos_of_mul_pos_right hgtR hpow_pos.le
  obtain ⟨hbeta_gt_r₁, hbeta_lt_r₂⟩ := henclose r₁ r₂ hr₁_gt1 hr₁_lt_r₂ hev₁ hev₂
  have h10_eq : ((10 ^ 10 : ℤ) : ℝ) = (10 : ℝ) ^ 10 := by norm_num
  have hinv_eq : ((10 : ℝ) ^ (-10 : ℤ)) = ((10 : ℝ) ^ 10)⁻¹ := by
    rw [show (-10 : ℤ) = -(10 : ℕ) by rfl, zpow_neg, zpow_natCast]
  have hr₁_eq : r₁ = approx - (10 : ℝ) ^ (-10 : ℤ) := by
    dsimp only [r₁]; rw [ha, h10_eq, hinv_eq, Int.cast_sub, Int.cast_one]; ring
  have hr₂_eq : r₂ = approx + (10 : ℝ) ^ (-10 : ℤ) := by
    dsimp only [r₂]; rw [ha, h10_eq, hinv_eq, Int.cast_add, Int.cast_one]; ring
  have hdist : |((u₀ - 2) + Real.sqrt ((u₀ - 2) ^ 2 - 4)) / 2 - approx| <
      (10 : ℝ) ^ (-10 : ℤ) := by
    rw [hr₁_eq] at hbeta_gt_r₁; rw [hr₂_eq] at hbeta_lt_r₂
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨hQ_mon, hQ_deg, hQ_tr, hirr.1, hirr.2, hQ_tp, hIoo, hgt, hbounds', hP_lift, hP_mon,
    hP_deg, hP_sr, hP_tr, hP_irr.1, hP_irr.2, _, hbeta_gt1, hbeta_aeval, hsalem, hmin_int,
    hmin_rat, huniq, hdist⟩

/-- Soundness of the single-prime row certification function `salemRowSingleBool`. -/
theorem certify_salem_row_single {p : ℕ} {q : List ℤ} {seps : List (ℤ × ℤ)}
    {pHalf : List ℤ} {bNum bDen aNum : ℤ} {bound approx : ℝ}
    (hp : p.Prime)
    (hbool : salemRowSingleBool p q seps pHalf bNum bDen aNum = true)
    (hb : bound = (bNum : ℝ) / (bDen : ℝ))
    (ha : approx = (aNum : ℝ) / (10 : ℝ) ^ 10) :
    IsTraceNegThreeSalemPair (q.length - 1) (intListToPoly q)
      (intListToPoly (selfRecipFromDescHalf pHalf)) bound approx := by
  rw [salemRowSingleBool_def, Bool.and_eq_true] at hbool
  rcases hbool with ⟨hrab, hbase⟩
  have hbase' := hbase
  rw [salemRowCheckBase_def] at hbase'
  dsimp only at hbase'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase'
  have hmon : isMonicIntList q = true := hbase'.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hd2 : 2 ≤ q.length - 1 := hbase'.1.1.1.1.1.1.1.1.1.1.1.1.2
  have halt : alternatingSignsBool q seps = true := hbase'.1.1.1.1.1.1.1.1.1.2
  have hlast1 : q.getLast? = some 1 := by
    rw [alternatingSignsBool_def] at halt
    simp only [Bool.and_eq_true, beq_iff_eq] at halt
    exact halt.1.1.1.1.1
  have htrim : intListTrim q = q := intListTrim_eq_self_of_getLast?_eq_some_one hlast1
  have hlen : 2 ≤ (intListTrim q).length := by rw [htrim]; omega
  exact certify_salem_row_of_irred (irreducible_of_rabinIrredBool hp hmon hlen hrab) hbase hb ha

/-- Soundness of the two-prime row certification function `salemRowPairBool`. -/
theorem certify_salem_row_pair {p₁ p₂ : ℕ} {q : List ℤ} {seps : List (ℤ × ℤ)}
    {pHalf : List ℤ} {L₁ L₂ : List (List ℕ)} {bNum bDen aNum : ℤ} {bound approx : ℝ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hbool : salemRowPairBool p₁ p₂ q seps pHalf L₁ L₂ bNum bDen aNum = true)
    (hb : bound = (bNum : ℝ) / (bDen : ℝ))
    (ha : approx = (aNum : ℝ) / (10 : ℝ) ^ 10) :
    IsTraceNegThreeSalemPair (q.length - 1) (intListToPoly q)
      (intListToPoly (selfRecipFromDescHalf pHalf)) bound approx := by
  rw [salemRowPairBool_def, Bool.and_eq_true] at hbool
  exact certify_salem_row_of_irred
    (irreducible_of_twoPrimeDisjointDegsBool hp₁ hp₂ hbool.1) hbool.2 hb ha

end LiftAndCertificationSoundness

section SectionOneResults

/-- Basic properties of the integer minimal polynomial of any Salem number `β`: it is
self-reciprocal, has even degree at least `4`, and has trace equal to the first Newton power
sum. -/
theorem salem_minimal_poly_basic {β : ℝ} (hβ : β.IsSalem) :
    (minpoly ℤ β).IsSelfReciprocal ∧
    Even (minpoly ℤ β).natDegree ∧
    4 ≤ (minpoly ℤ β).natDegree ∧
    -(minpoly ℤ β).coeff ((minpoly ℤ β).natDegree - 1) =
      (minpoly ℤ β).newtonPowerSum (minpoly ℤ β).natDegree 1 := by
  have h4 := hβ.four_le_natDegree_minpoly_int
  refine ⟨hβ.isSelfReciprocal_minpoly_int, hβ.even_natDegree_minpoly_int, h4, ?_⟩
  rw [Polynomial.newtonPowerSum_one _ (by omega)]

/-- The quartic family `X ^ 4 - n * X ^ 3 - (2 * n + 1) * X ^ 2 - n * X + 1 : ℤ[X]` from
Section 1 (after McKee–Smyth 2005), yielding Salem numbers of arbitrary positive trace `n ≥ 1`. -/
noncomputable def quarticSalemPoly (n : ℕ) : ℤ[X] :=
  X ^ 4 - C (n : ℤ) * X ^ 3 - C (2 * (n : ℤ) + 1) * X ^ 2 - C (n : ℤ) * X + 1

/-- Unapplied definitional equality for `quarticSalemPoly`. -/
theorem quarticSalemPoly_def :
    quarticSalemPoly = fun n : ℕ ↦
      X ^ 4 - C (n : ℤ) * X ^ 3 - C (2 * (n : ℤ) + 1) * X ^ 2 - C (n : ℤ) * X + 1 := by rfl

/-- Evaluation equation for `quarticSalemPoly`. -/
theorem quarticSalemPoly_apply (n : ℕ) :
    quarticSalemPoly n =
      X ^ 4 - C (n : ℤ) * X ^ 3 - C (2 * (n : ℤ) + 1) * X ^ 2 - C (n : ℤ) * X + 1 := by rfl

/-- Shifted Joukowsky trace quadratic `X ^ 2 - (n + 4) * X + 1 : ℤ[X]` whose shifted
reciprocal lift is `quarticSalemPoly n`. -/
noncomputable def quarticTraceShifted (n : ℕ) : ℤ[X] :=
  X ^ 2 - C ((n : ℤ) + 4) * X + 1

/-- Unapplied definitional equality for `quarticTraceShifted`. -/
theorem quarticTraceShifted_def :
    quarticTraceShifted = fun n : ℕ ↦ X ^ 2 - C ((n : ℤ) + 4) * X + 1 := by rfl

/-- Evaluation equation for `quarticTraceShifted`. -/
theorem quarticTraceShifted_apply (n : ℕ) :
    quarticTraceShifted n = X ^ 2 - C ((n : ℤ) + 4) * X + 1 := by rfl

private lemma shiftedReciprocalLift_quarticTraceShifted (n : ℕ) :
    shiftedReciprocalLift 2 (quarticTraceShifted n) = quarticSalemPoly n := by
  rw [shiftedReciprocalLift_apply, quarticTraceShifted_apply, quarticSalemPoly_apply]
  have hcomp : (X ^ 2 - C ((n : ℤ) + 4) * X + 1).comp (X + C 2) =
      X ^ 2 - C (n : ℤ) * X - C (2 * (n : ℤ) + 3) := by
    simp only [add_comp, sub_comp, pow_comp, mul_comp, C_comp, X_comp, one_comp, ofNat_comp,
      C_add, C_mul, C_ofNat]
    ring
  rw [hcomp, reciprocalLift_two]
  have hc2 : (X ^ 2 - C (n : ℤ) * X - C (2 * (n : ℤ) + 3)).coeff 2 = 1 := by
    simp [coeff_X_pow]
  have hc1 : (X ^ 2 - C (n : ℤ) * X - C (2 * (n : ℤ) + 3)).coeff 1 = -(n : ℤ) := by
    simp [coeff_X_pow]
  have hc0 : (X ^ 2 - C (n : ℤ) * X - C (2 * (n : ℤ) + 3)).coeff 0 = -(2 * (n : ℤ) + 3) := by
    simp [coeff_X_pow, coeff_X]
  rw [hc2, hc1, hc0]
  simp only [C_1, C_neg, C_add, C_mul, C_ofNat]
  ring

/-- For every `n ≥ 1`, `quarticSalemPoly n` is the minimal polynomial of a Salem number `β > 1`
of trace `n`, and `β` is its largest real root (and unique real root strictly above `1`). -/
theorem quarticSalemPoly_isSalem {n : ℕ} (hn : 1 ≤ n) :
    ∃ β : ℝ, 1 < β ∧ β.IsSalem ∧ minpoly ℤ β = quarticSalemPoly n ∧
      -(quarticSalemPoly n).coeff 3 = (n : ℤ) ∧
      (∀ x : ℝ, aeval x (quarticSalemPoly n) = 0 → x ≤ β) ∧
      (∀ x : ℝ, 1 < x → aeval x (quarticSalemPoly n) = 0 → x = β) := by
  set Q := quarticTraceShifted n
  have hQ_eq : Q = X ^ 2 + (-C ((n : ℤ) + 4) * X + 1) := by
    dsimp only [Q]; rw [quarticTraceShifted_apply]; ring
  have hneg_eq : (-C ((n : ℤ) + 4) * X : ℤ[X]) = C (-((n : ℤ) + 4)) * X := by rw [map_neg]
  have hdeg1 : (-C ((n : ℤ) + 4) * X : ℤ[X]).degree ≤ 1 := by
    rw [hneg_eq]; exact (degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)
  have hlt_deg : (-C ((n : ℤ) + 4) * X + 1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
    refine (degree_add_le _ _).trans_lt ?_
    rw [degree_X_pow 2]
    exact max_lt (hdeg1.trans_lt (by decide)) (degree_one_le.trans_lt (by decide))
  have hQ_mon : Q.Monic := hQ_eq ▸ (monic_X_pow 2).add_of_left hlt_deg
  have hQ_deg : Q.natDegree = 2 := by
    rw [hQ_eq, natDegree_add_eq_left_of_degree_lt hlt_deg, natDegree_X_pow]
  have hQ_c0 : Q.coeff 0 = 1 := by simp [Q, quarticTraceShifted_apply]
  have hQ_irr : Irreducible Q := by
    rw [hQ_mon.irreducible_quadratic_int_iff hQ_deg]
    intro r hr heval
    rw [hQ_c0] at hr
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hr) with rfl | rfl
    · simp only [Q, quarticTraceShifted_apply, eval_add, eval_sub, eval_pow, eval_mul,
        eval_X, eval_C, eval_one] at heval; omega
    · simp only [Q, quarticTraceShifted_apply, eval_add, eval_sub, eval_pow, eval_mul,
        eval_X, eval_C, eval_one] at heval; omega
  have hQ_rat_irr : Irreducible (Q.map (Int.castRingHom ℚ)) :=
    hQ_mon.irreducible_int_iff_map_rat.mp hQ_irr
  set QR : ℝ[X] := Q.map (algebraMap ℤ ℝ)
  have hQR_mon : QR.Monic := hQ_mon.map _
  have hQR_deg : QR.natDegree = 2 := by rw [hQ_mon.natDegree_map, hQ_deg]
  let s : Fin 3 → ℝ
    | 0 => 0
    | 1 => 4
    | 2 => (n : ℝ) + 4
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_mono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · change (0 : ℝ) < 4; norm_num
    · change (4 : ℝ) < (n : ℝ) + 4; linarith
  have hQR_0 : QR.eval (s 0) = 1 := by
    change QR.eval 0 = 1; simp [QR, Q, quarticTraceShifted_apply]
  have hQR_1 : QR.eval (s 1) = -4 * (n : ℝ) + 1 := by
    change QR.eval 4 = -4 * (n : ℝ) + 1
    simp only [QR, Q, quarticTraceShifted_apply, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_one, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one]
    norm_num; ring
  have hQR_2 : QR.eval (s 2) = 1 := by
    change QR.eval ((n : ℝ) + 4) = 1
    simp only [QR, Q, quarticTraceShifted_apply, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_one, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one]
    norm_num; ring
  have halt : ∀ i : Fin 2, QR.eval (s i.castSucc) * QR.eval (s i.succ) < 0 := fun i ↦ by
    fin_cases i
    · change QR.eval (s 0) * QR.eval (s 1) < 0; rw [hQR_0, hQR_1]; nlinarith
    · change QR.eval (s 1) * QR.eval (s 2) < 0; rw [hQR_1, hQR_2]; nlinarith
  obtain ⟨hQR_tp, _, _, hlt4, hgt4, _⟩ :=
    isTotallyPositive_and_root_split_at_four_of_alternatingSigns (by decide : 0 < 2) hQR_mon
      hQR_deg hs_mono halt (by change (0 : ℝ) ≤ 0; rfl) rfl rfl
  have hIoo : QR.roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = 2 - 1 := by
    rw [hQR_tp.countP_Ioo_zero_four_eq, hlt4]
  have hgt : QR.roots.countP (4 < ·) = 1 := by rw [Multiset.countP_eq_card_filter, hgt4]
  obtain ⟨u₀, ⟨_, _, hu₀⟩, _⟩ :=
    isSalem_of_irreducible_shiftedReciprocal_of_countP (by decide : 2 ≤ 2) hQ_mon hQ_deg
      hQ_rat_irr hQR_tp.splits hIoo hgt
  dsimp only at hu₀; rw [shiftedReciprocalLift_quarticTraceShifted] at hu₀
  obtain ⟨hbeta_gt1, _, hmin_int, _, hsalem, huniq, _⟩ := hu₀
  have htr : -(quarticSalemPoly n).coeff 3 = (n : ℤ) := by
    rw [quarticSalemPoly_apply]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]; norm_num
  refine ⟨_, hbeta_gt1, hsalem, hmin_int, htr, fun x hx ↦ ?_, huniq⟩
  rcases le_or_gt x 1 with hx1 | hx1
  · exact hx1.trans hbeta_gt1.le
  · exact (huniq x hx1 hx).le

/-- The explicit trace-zero sextic Salem polynomial `X ^ 6 - X ^ 4 - 2 * X ^ 3 - X ^ 2 + 1 : ℤ[X]`
from Section 1. -/
noncomputable def sexticZeroTracePoly : ℤ[X] :=
  X ^ 6 - X ^ 4 - 2 * X ^ 3 - X ^ 2 + 1

/-- Definitional expansion of `sexticZeroTracePoly`. -/
theorem sexticZeroTracePoly_def :
    sexticZeroTracePoly = X ^ 6 - X ^ 4 - 2 * X ^ 3 - X ^ 2 + 1 := by rfl

/-- `sexticZeroTracePoly` is the minimal polynomial of a unique Salem number `β > 1` of trace
`0`. -/
theorem sexticZeroTracePoly_isSalem :
    ∃ β : ℝ, 1 < β ∧ β.IsSalem ∧ minpoly ℤ β = sexticZeroTracePoly ∧
      -(sexticZeroTracePoly.coeff 5) = 0 ∧
      (∀ x : ℝ, 1 < x → aeval x sexticZeroTracePoly = 0 → x = β) := by
  let q : List ℤ := [-2, 8, -6, 1]
  have hrab : rabinIrredBool 3 (intListMod 3 q) = true := by decide
  have halt : alternatingSignsBool q [(0, 1), (1, 1), (4, 1), (5, 1)] = true := by decide
  have hlift : shiftedLiftList q = [1, 0, -1, -2, -1, 0, 1] := by decide
  have hQ_mon : (intListToPoly q).Monic := (isMonicIntList_iff q).mp (by decide)
  have htrim : intListTrim q = q := by decide
  have hQ_deg : (intListToPoly q).natDegree = 3 := by
    rw [natDegree_intListToPoly_of_intListTrim, htrim]; decide
  have hQ_irr := irreducible_of_rabinIrredBool Nat.prime_three (by decide)
    (by rw [htrim]; decide) hrab
  obtain ⟨hQR_tp, _, _, _, _, hIoo, hgt, _⟩ :=
    roots_split_at_four_of_alternatingSignsBool halt (by decide) (by decide)
  obtain ⟨u₀, ⟨_, _, hu₀⟩, _⟩ :=
    isSalem_of_irreducible_shiftedReciprocal_of_countP (by decide : 2 ≤ 3) hQ_mon hQ_deg
      hQ_irr.2 hQR_tp.splits (by simpa [q] using hIoo) (by simpa [q] using hgt)
  dsimp only at hu₀
  have hlift_poly : shiftedReciprocalLift 3 (intListToPoly q) = sexticZeroTracePoly := by
    have hq_ne : q ≠ [] := by decide
    have hs := intListToPoly_shiftedLiftList hq_ne
    rw [hlift] at hs
    have hsextic : intListToPoly [1, 0, -1, -2, -1, 0, 1] = sexticZeroTracePoly := by
      rw [sexticZeroTracePoly_def]
      simp only [intListToPoly_cons, intListToPoly_nil, map_zero, map_one, map_neg, map_ofNat]
      ring
    simpa [q, hsextic] using hs.symm
  rw [hlift_poly] at hu₀
  obtain ⟨hbeta_gt1, _, hmin_int, _, hsalem, huniq, _⟩ := hu₀
  have htr : -(sexticZeroTracePoly.coeff 5) = 0 := by
    rw [sexticZeroTracePoly_def]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_ofNat_mul, coeff_one]; norm_num
  exact ⟨_, hbeta_gt1, hsalem, hmin_int, htr, huniq⟩

end SectionOneResults

section CorrespondenceAndTableOne

/-- **Section 2.1 forward correspondence**: if `β` is a Salem number of degree `2 * d` and trace
`-3`, then `Q = shiftedReciprocalTrace d (minpoly ℤ β)` is monic of degree `d`, trace
`2 * d - 3`, irreducible over `ℤ` and `ℚ`, totally positive with `d - 1` roots in `(0, 4)` and
one root `β + β⁻¹ + 2 > 4`, and lifts back to `minpoly ℤ β`. -/
theorem salem_trace_neg_three_forward {β : ℝ} (hβ : β.IsSalem) {d : ℕ}
    (hdeg : (minpoly ℤ β).natDegree = 2 * d)
    (htrace : -((minpoly ℤ β).coeff (2 * d - 1)) = -3) :
    let Q := shiftedReciprocalTrace d (minpoly ℤ β)
    2 ≤ d ∧ Q.Monic ∧ Q.natDegree = d ∧ -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3 ∧
      Irreducible Q ∧ Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive ∧
      (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
      (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1 ∧
      4 < β + β⁻¹ + 2 ∧
      shiftedReciprocalLift d Q = minpoly ℤ β := by
  intro Q
  obtain ⟨hd2, hQ_mon, hQ_deg, hQ_irr, hQ_rat_irr, hQr_split, hgt4, _, hroot_class, hIoo,
    _, hgt, htr⟩ := hβ.shiftedReciprocalTrace_props hdeg
  have hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive := by
    rw [isTotallyPositive_iff]
    refine ⟨hQ_mon.map _, by rw [hQ_mon.natDegree_map, hQ_deg]; omega, hQr_split, fun r hr ↦ ?_⟩
    exact (hroot_class r ((mem_roots (hQ_mon.map _).ne_zero).mp hr)).1
  have hQ_tr : -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3 := by
    have htr' : -(Q.coeff (d - 1)) = -(minpoly ℤ β).coeff (2 * d - 1) + 2 * (d : ℤ) := htr
    rw [htrace] at htr'; omega
  have hlift : shiftedReciprocalLift d Q = minpoly ℤ β :=
    shiftedReciprocalLift_shiftedReciprocalTrace hβ.isSelfReciprocal_minpoly_int hdeg
  exact ⟨hd2, hQ_mon, hQ_deg, hQ_tr, hQ_irr, hQ_rat_irr, hQ_tp, hIoo, hgt, hgt4, hlift⟩

/-- **Section 2.1 converse correspondence**: any monic `ℚ`-irreducible degree-`d` (`d ≥ 2`)
integer polynomial `Q` of trace `2 * d - 3` that splits over `ℝ` with `d - 1` roots in `(0, 4)`
and one root `> 4` lifts via `shiftedReciprocalLift d Q` to an irreducible self-reciprocal
polynomial `P` of degree `2 * d` and trace `-3`, which is the minimal polynomial of a unique
Salem number `β > 1`. -/
theorem salem_trace_neg_three_converse {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hmon : Q.Monic) (hdeg : Q.natDegree = d)
    (htrace : -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3)
    (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hsplit : (Q.map (algebraMap ℤ ℝ)).Splits)
    (hIoo : (Q.map (algebraMap ℤ ℝ)).roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1)
    (hgt : (Q.map (algebraMap ℤ ℝ)).roots.countP (4 < ·) = 1) :
    let P := shiftedReciprocalLift d Q
    P.Monic ∧ P.natDegree = 2 * d ∧ P.IsSelfReciprocal ∧
      -(P.coeff (2 * d - 1)) = -3 ∧
      Irreducible P ∧ Irreducible (P.map (Int.castRingHom ℚ)) ∧
      ∃ β : ℝ, 1 < β ∧ β.IsSalem ∧ minpoly ℤ β = P ∧
        minpoly ℚ β = P.map (Int.castRingHom ℚ) ∧
        ∀ x : ℝ, 1 < x → aeval x P = 0 → x = β := by
  intro P
  have hP_mon : P.Monic := monic_shiftedReciprocalLift hmon hdeg
  have hP_deg : P.natDegree = 2 * d := natDegree_shiftedReciprocalLift hdeg
  have hP_sr : P.IsSelfReciprocal := isSelfReciprocal_shiftedReciprocalLift hdeg
  have hP_tr : -(P.coeff (2 * d - 1)) = -3 := by
    have hcoeff := coeff_two_mul_sub_one_shiftedReciprocalLift (by omega : 1 ≤ d) hdeg
    have hQd : Q.coeff d = 1 := by rw [← hdeg, ← leadingCoeff, hmon.leadingCoeff]
    change P.coeff (2 * d - 1) = Q.coeff (d - 1) + 2 * (d : ℤ) * Q.coeff d at hcoeff
    rw [hQd, mul_one] at hcoeff; omega
  have hP_irr := irreducible_shiftedReciprocalLift_of_countP hd hmon hdeg hirr hsplit hIoo hgt
  obtain ⟨u₀, ⟨_, _, _, _, hmin_int, hmin_rat, hsalem, huniq, _⟩, _⟩ :=
    isSalem_of_irreducible_shiftedReciprocal_of_countP hd hmon hdeg hirr hsplit hIoo hgt
  exact ⟨hP_mon, hP_deg, hP_sr, hP_tr, hP_irr.1, hP_irr.2, _,
    hsalem.one_lt, hsalem, hmin_int, hmin_rat, huniq⟩

private lemma table1_root_interval_aux {d : ℕ} {B : ℝ}
    (hF : FlammangAuxFunctionHypothesis d (2 * (d : ℝ) - 3) B)
    {Q : ℤ[X]} (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = d)
    (htrace : -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < B := by
  refine isTotallyPositive_roots_lt_of_flammang hF hQ_mon hQ_deg hQ_tp hQ_irr ?_
  exact (by exact_mod_cast htrace : -(Q.coeff (d - 1) : ℝ) = 2 * (d : ℝ) - 3).le

/-- Table 1 (`d = 17`, trace `31`, interval `(0, 6.69)`): unconditional root upper bound for
any monic $\mathbb{Q}$-irreducible totally positive polynomial of degree `17` and trace `31`. -/
theorem table1_deg17_root_interval
    {Q : ℤ[X]} (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = 17)
    (htrace : -(Q.coeff 16) = 31)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (6.69 : ℝ) :=
  table1_root_interval_aux flammang_deg17_hyp hQ_mon hQ_deg (by simpa using htrace) hQ_tp hQ_irr

/-- Table 1 (`d = 18`, trace `33`, interval `(0, 7.11)`): unconditional root upper bound for
any monic $\mathbb{Q}$-irreducible totally positive polynomial of degree `18` and trace `33`. -/
theorem table1_deg18_root_interval
    {Q : ℤ[X]} (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = 18)
    (htrace : -(Q.coeff 17) = 33)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.11 : ℝ) :=
  table1_root_interval_aux flammang_deg18_hyp hQ_mon hQ_deg (by simpa using htrace) hQ_tp hQ_irr

/-- Table 1 (`d = 19`, trace `35`, interval `(0, 7.50)`): unconditional root upper bound for
any monic $\mathbb{Q}$-irreducible totally positive polynomial of degree `19` and trace `35`. -/
theorem table1_deg19_root_interval
    {Q : ℤ[X]} (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = 19)
    (htrace : -(Q.coeff 18) = 35)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.50 : ℝ) :=
  table1_root_interval_aux flammang_deg19_hyp hQ_mon hQ_deg (by simpa using htrace) hQ_tp hQ_irr

/-- Table 1 (`d = 20`, trace `37`, interval `(0, 7.86)`): unconditional root upper bound for
any monic $\mathbb{Q}$-irreducible totally positive polynomial of degree `20` and trace `37`. -/
theorem table1_deg20_root_interval
    {Q : ℤ[X]} (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = 20)
    (htrace : -(Q.coeff 19) = 37)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (7.86 : ℝ) :=
  table1_root_interval_aux flammang_deg20_hyp hQ_mon hQ_deg (by simpa using htrace) hQ_tp hQ_irr

/-- Unconditional Smyth two-polynomial root upper bound for any monic $\mathbb{Q}$-irreducible
totally positive polynomial `Q` of degree `d ≥ 2` and trace `2 * d - 3`: every root `r` lies in
`(0, (15 / 7) * d - 5)`. -/
theorem table1_unconditional_smyth_bound {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = d)
    (htrace : -(Q.coeff (d - 1)) = 2 * (d : ℤ) - 3)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < (15 / 7 : ℝ) * (d : ℝ) - 5 := by
  have hT : -(Q.coeff (d - 1) : ℝ) ≤ 2 * (d : ℝ) - 3 :=
    (by exact_mod_cast htrace : -(Q.coeff (d - 1) : ℝ) = 2 * (d : ℝ) - 3).le
  have hbound := auxLogFun_twoPoly_root_upper_bound hd hQ_mon hQ_deg hQ_tp hQ_irr hT
  have heq : (20 / 7 : ℝ) * (2 * (d : ℝ) - 3 - ((d : ℝ) - 1) * (5 / 4)) =
      (15 / 7 : ℝ) * (d : ℝ) - 5 := by ring
  simpa only [heq] using hbound

/-- **Section 2.2 alternating-sign linear feasibility criterion**: if a monic degree-`d`
(`d ≥ 2`) polynomial `Q : ℤ[X]` satisfies the signed linear separator constraints
`0 < (-1) ^ (d - i) * Q(s_i)` at strictly increasing separators `0 ≤ s_0 < ... < s_{d-1} = 4 <
s_d = R`, then `Q` is totally positive with `d - 1` simple roots in `(0, 4)` and a unique root
in `(4, R)`. -/
theorem alternatingSigns_linear_feasibility {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hmon : Q.Monic) (hdeg : Q.natDegree = d)
    {s : Fin (d + 1) → ℝ} (hs : StrictMono s)
    (hs0 : 0 ≤ s 0) (hs_four : s ⟨d - 1, by omega⟩ = 4)
    {R : ℝ} (hs_R : s ⟨d, Nat.lt_succ_self d⟩ = R)
    (hsgn : ∀ i : Fin (d + 1),
      0 < (-1 : ℝ) ^ (d - i.val) * (Q.map (algebraMap ℤ ℝ)).eval (s i)) :
    let QR := Q.map (algebraMap ℤ ℝ)
    QR.IsTotallyPositive ∧ QR.roots.Nodup ∧ QR.roots.card = d ∧
      QR.roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
      QR.roots.countP (4 < ·) = 1 ∧
      (∀ r ∈ QR.roots, 0 < r ∧ r < R) ∧
      (∃! r ∈ QR.roots, 4 < r ∧ r < R) := by
  intro QR
  have hQR_mon : QR.Monic := hmon.map _
  have hQR_deg : QR.natDegree = d := by rw [hmon.natDegree_map, hdeg]
  have halt : ∀ i : Fin d, QR.eval (s i.castSucc) * QR.eval (s i.succ) < 0 := fun i ↦ by
    have hmul := mul_pos (hsgn i.castSucc) (hsgn i.succ)
    have hexp : d - i.castSucc.val + (d - i.succ.val) = 2 * (d - i.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have hneg : (-1 : ℝ) ^ (d - i.castSucc.val) * (-1 : ℝ) ^ (d - i.succ.val) = -1 := by
      rw [← pow_add, hexp, pow_succ, pow_mul, neg_one_sq, one_pow]; norm_num
    have hid : ((-1 : ℝ) ^ (d - i.castSucc.val) * QR.eval (s i.castSucc)) *
        ((-1 : ℝ) ^ (d - i.succ.val) * QR.eval (s i.succ)) =
        -(QR.eval (s i.castSucc) * QR.eval (s i.succ)) := by
      calc _ = ((-1 : ℝ) ^ (d - i.castSucc.val) * (-1 : ℝ) ^ (d - i.succ.val)) *
                (QR.eval (s i.castSucc) * QR.eval (s i.succ)) := by ring
        _ = -(QR.eval (s i.castSucc) * QR.eval (s i.succ)) := by rw [hneg, neg_one_mul]
    linarith
  obtain ⟨htp, hnodup, hcard, hlt4, hgt4, hbounds, huniq⟩ :=
    isTotallyPositive_and_root_split_at_four_of_alternatingSigns (by omega : 0 < d) hQR_mon
      hQR_deg hs halt hs0 hs_four hs_R
  refine ⟨htp, hnodup, hcard, ?_, ?_, hbounds, huniq⟩
  · rw [htp.countP_Ioo_zero_four_eq, hlt4]
  · rw [Multiset.countP_eq_card_filter, hgt4]

end CorrespondenceAndTableOne

end Papers.arxiv_2404_03288

end
