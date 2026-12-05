module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.MinDistPreservation
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Section 4: Non-Narrow-Sense BCH Codes and Corollary 4.6

This module formalizes the genuine-carrier counterexample demonstrating that Corollary 4.6 of
José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian
Codes multiplying dimension of cyclic codes"* (`arXiv:2402.04295v1`, Section 4, lines 280–284),
requires the narrow-sense hypothesis ($b = 1$) from MacWilliams–Sloane (Ch. 9, §3, Theorem 5).

For $q = 2$, $m = 4$, $r = 2^4 - 1 = 15$, $h = 2$, $\delta = 2^2 - 1 = 3$, and starting exponent
$b = 5$, the binary BCH code $C = B_2(\alpha_2, 3, 5)$ and its multiplied-dimension abelian code
$C_n$ (for any odd $n \ge 1$) satisfy $C \ne 0$, $sd^*(C) = sd^*(C_n) = 3$, and
$d(C) = d(C_n) = 4 \ne sd^*(C_n)$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_04295.bchCode1D_non_narrow_sense_counterexample`: genuine-carrier
  counterexample on `bchCode1D F 15 α₂ 5 3` and `multipliedCode F n (α₁, α₂) C` over any binary
  field $F$, any extension $L / F$, and any odd $n \ge 1$.
* `Papers.arxiv_2402_04295.exists_bchCode1D_non_narrow_sense_counterexample`: concrete
  non-vacuity witness with $F = \mathbb{Z}_2$, $L = \mathbb{F}_{16}$ (`GaloisField 2 4`),
  and $n = 3$.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`), Section 4, Corollary 4.6
  (lines 280–284): documents and formally refutes the non-narrow-sense ($b \ne 1$) reading of
  Corollary 4.6; see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2402_04295

section BCHCounterexample

private def bch15DefSet : Finset (ZMod 15) := {3, 5, 6, 9, 10, 12}

private lemma bchDefiningSet1D_two_fifteen_five_three :
    bchDefiningSet1D 2 15 5 3 = bch15DefSet := by
  have hq : (qOrbit1D 2 : ZMod 15 → Finset (ZMod 15)) =
      fun a ↦ (Finset.range 4).image (fun i : ℕ ↦ a * (2 : ZMod 15) ^ i) :=
    _root_.funext (qOrbit1D_eq_image_range (by decide) (by decide))
  ext x
  simp only [bchDefiningSet1D_def, bchConsecSet1D_def, hq, bch15DefSet, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  revert x; decide

private lemma mul_mem_bch15DefSet_iff {u : ZMod 15} (hu : Nat.Coprime u.val 15) (x : ZMod 15) :
    u * x ∈ bch15DefSet ↔ x ∈ bch15DefSet := by
  revert u hu x; decide

private lemma bch15DefSet_ne_univ : bch15DefSet ≠ Finset.univ := fun h ↦
  absurd (h ▸ Finset.mem_univ (0 : ZMod 15)) (by decide)

private lemma strongApparentDistVec_bch15DefSet :
    strongApparentDistVec (affordedVector1D ℕ bch15DefSet) = 3 := by
  have hv := affordedVector1D_ne_zero_of_ne_univ ℕ bch15DefSet_ne_univ
  rw [strongApparentDistVec_of_ne_zero hv]
  refine le_antisymm (Finset.sup_le fun b _ ↦ ?_) ?_
  · have hle : consecZeroLen1D (affordedVector1D ℕ bch15DefSet) b ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hex : ∀ x : ZMod 15, ∃ j : ℕ, j < 3 ∧ x + (j : ZMod 15) ∉ bch15DefSet := by decide
      rcases hex b with ⟨j, hj_lt, hj_not⟩
      have h0 := apply_add_eq_zero_of_lt_consecZeroLen1D (lt_of_lt_of_le hj_lt hgt)
      simp [affordedVector1D_apply, hj_not] at h0
    omega
  · have h5 : 2 ≤ consecZeroLen1D (affordedVector1D ℕ bch15DefSet) 5 :=
      le_consecZeroLen1D_of_forall_lt hv fun j hj ↦ by
        have hmem : (5 : ZMod 15) + (j : ZMod 15) ∈ bch15DefSet := by interval_cases j <;> decide
        simp [affordedVector1D_apply, hmem]
    have hsup := Finset.le_sup (f := fun b : ZMod 15 ↦
      consecZeroLen1D (affordedVector1D ℕ bch15DefSet) b + 1) (Finset.mem_univ (5 : ZMod 15))
    omega

private lemma zmod15_eq_of_mod3_mod5 {a b : ZMod 15}
    (h3 : a.val % 3 = b.val % 3) (h5 : a.val % 5 = b.val % 5) : a = b := by
  revert a b h3 h5; decide

private lemma card_ge_four_of_mod3_mod5_parity {S : Finset (ZMod 15)} (hne : S.Nonempty)
    (h3 : ∀ k < 3, (S.filter (fun i : ZMod 15 ↦ i.val % 3 = k)).card % 2 = S.card % 2)
    (h5 : ∀ k < 5, (S.filter (fun i : ZMod 15 ↦ i.val % 5 = k)).card % 2 = S.card % 2) :
    4 ≤ S.card := by
  by_contra hlt; push Not at hlt
  rcases Nat.mod_two_eq_zero_or_one S.card with heven | hodd
  · have hcard2 : S.card = 2 := by have := Finset.card_pos.mpr hne; omega
    rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, rfl⟩
    have hmod_eq : ∀ m : ℕ, 0 < m →
        (({a, b} : Finset (ZMod 15)).filter (fun i ↦ i.val % m = a.val % m)).card % 2 = 0 →
        a.val % m = b.val % m := fun m _ hce ↦ by
      set F := ({a, b} : Finset (ZMod 15)).filter (fun i ↦ i.val % m = a.val % m)
      have ha_in : a ∈ F := by simp [F]
      have hpos : 0 < F.card := Finset.card_pos.mpr ⟨a, ha_in⟩
      have hge : ({a, b} : Finset (ZMod 15)).card ≤ F.card := by rw [Finset.card_pair hab]; omega
      have hFeq : F = {a, b} := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hge
      have hb_in : b ∈ F := by rw [hFeq]; simp
      exact (Finset.mem_filter.mp hb_in).2.symm
    exact hab (zmod15_eq_of_mod3_mod5
      (hmod_eq 3 (by decide) (by rw [h3 (a.val % 3) (Nat.mod_lt _ (by decide)), heven]))
      (hmod_eq 5 (by decide) (by rw [h5 (a.val % 5) (Nat.mod_lt _ (by decide)), heven])))
  · have hsum : ∑ k ∈ Finset.range 5, (S.filter (fun i : ZMod 15 ↦ i.val % 5 = k)).card = S.card :=
      (Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range 5)
        (f := fun i : ZMod 15 ↦ i.val % 5)
        (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i.val (by decide)))).symm
    have hge5 : 5 ≤ ∑ k ∈ Finset.range 5, (S.filter (fun i : ZMod 15 ↦ i.val % 5 = k)).card := by
      calc 5 = ∑ _k ∈ Finset.range 5, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range 5, (S.filter (fun i : ZMod 15 ↦ i.val % 5 = k)).card :=
            Finset.sum_le_sum fun k hk ↦ by
              have := (h5 k (Finset.mem_range.mp hk)).trans hodd; omega
    omega

section FieldChar2Helpers

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

private lemma eq_zero_or_one_of_card_eq_two (hF : Fintype.card F = 2) (x : F) :
    x = 0 ∨ x = 1 := by
  classical
  have huniv : ({0, 1} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hF])
  simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({0, 1} : Finset F))

private lemma two_eq_zero_of_card_eq_two (hF : Fintype.card F = 2) : (2 : L) = 0 := by
  have h2F : (2 : F) = 0 := by
    rcases eq_zero_or_one_of_card_eq_two hF ((1 : F) + 1) with h0 | h1
    · rwa [one_add_one_eq_two] at h0
    · exact absurd (add_left_cancel (by simp [h1] : (1 : F) + 1 = 1 + 0)) one_ne_zero
  simpa [map_ofNat] using congr_arg (algebraMap F L) h2F

private lemma add_self_eq_zero_of_two_eq_zero (h2 : (2 : L) = 0) (x : L) : x + x = 0 := by
  rw [← two_mul, h2, zero_mul]

private lemma eq_of_add_eq_zero_of_two_eq_zero (h2 : (2 : L) = 0) {x y : L} (h : x + y = 0) :
    x = y := by
  have h' : x + y + y = 0 + y := congr_arg (· + y) h
  rwa [add_assoc, add_self_eq_zero_of_two_eq_zero h2 y, add_zero, zero_add] at h'

private lemma natCast_eq_ite_mod_two (h2 : (2 : L) = 0) (k : ℕ) :
    (k : L) = if k % 2 = 0 then 0 else 1 := by
  conv_lhs => rw [← Nat.div_add_mod k 2]
  push_cast; rw [h2, zero_mul, zero_add]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private lemma natCast_eq_zero_iff_mod_two (h2 : (2 : L) = 0) (k : ℕ) :
    (k : L) = 0 ↔ k % 2 = 0 := by
  rw [natCast_eq_ite_mod_two h2 k]; split_ifs with h <;> simp [h, one_ne_zero]

private lemma finset_sum_sq_of_two_eq_zero (h2 : (2 : L) = 0) {ι : Type*}
    (s : Finset ι) (g : ι → L) : (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, (g i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hmid : g a * (∑ i ∈ s, g i) + g a * (∑ i ∈ s, g i) = 0 :=
      add_self_eq_zero_of_two_eq_zero h2 _
    calc (g a + ∑ i ∈ s, g i) ^ 2
        = (g a) ^ 2 + (g a * (∑ i ∈ s, g i) + g a * (∑ i ∈ s, g i)) + (∑ i ∈ s, g i) ^ 2 := by ring
      _ = (g a) ^ 2 + (∑ i ∈ s, g i) ^ 2 := by rw [hmid, add_zero]

private lemma eval_sq_poly_natCast (h2 : (2 : L) = 0) (f : ℕ → ℕ) (x : L) :
    (∑ k ∈ Finset.range 4, Polynomial.C ((f k : ℕ) : L) * Polynomial.X ^ k).eval (x ^ 2) =
      ((∑ k ∈ Finset.range 4, Polynomial.C ((f k : ℕ) : L) * Polynomial.X ^ k).eval x) ^ 2 := by
  rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_evalRingHom, map_sum, map_sum,
    finset_sum_sq_of_two_eq_zero h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hfk : ((f k : ℕ) : L) ^ 2 = ((f k : ℕ) : L) := by
    rw [natCast_eq_ite_mod_two h2 (f k)]; split_ifs <;> simp
  rw [mul_pow, hfk, ← pow_mul, mul_comm 2 k, pow_mul]

private lemma weight_four_codeword_mem_bch15 (hF : Fintype.card F = 2) {α₂ : L}
    (hα₂ : IsPrimitiveRoot α₂ 15) :
    let S₀ : Finset (ZMod 15) := {0, 3, 5, 8}
    let c₀ : CyclicGroupAlg F 15 := ofCoeffVec1D (fun i : ZMod 15 ↦ if i ∈ S₀ then (1 : F) else 0)
    c₀ ∈ bchCode1D F 15 α₂ 5 3 ∧ c₀ ≠ 0 ∧ hammingWeight1D c₀ = 4 := by
  classical
  have h2 : (2 : L) = 0 := two_eq_zero_of_card_eq_two (F := F) hF
  let S₀ : Finset (ZMod 15) := {0, 3, 5, 8}
  let c₀ : CyclicGroupAlg F 15 := ofCoeffVec1D (fun i : ZMod 15 ↦ if i ∈ S₀ then (1 : F) else 0)
  have hc0_ne : c₀ ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun f : CyclicGroupAlg F 15 ↦ f.coeff 0) h0; simp [c₀, S₀] at this
  have hwt : hammingWeight1D c₀ = 4 := by
    rw [hammingWeight1D_def, hammingNorm]
    have hfilt : (Finset.univ.filter (fun i : ZMod 15 ↦ coeffVec1D c₀ i ≠ 0)) = S₀ := by
      ext i; simp [c₀]
    rw [hfilt]; decide
  have hc0_mem : c₀ ∈ bchCode1D F 15 α₂ 5 3 := by
    rw [bchCode1D_def, hF, bchDefiningSet1D_two_fifteen_five_three,
      mem_codeOfDefiningSet1D_iff hα₂.pow_eq_one]
    intro a ha
    have heval : evalAtRoot1D c₀ α₂ a =
        (1 + zmodPow α₂ (3 * a)) * (1 + zmodPow α₂ (5 * a)) := by
      rw [evalAtRoot1D_def]
      have hsum : (∑ i : ZMod 15, algebraMap F L (c₀.coeff i) * zmodPow α₂ (i * a)) =
          ∑ i ∈ S₀, zmodPow α₂ (i * a) := by
        rw [← Finset.sum_subset (Finset.subset_univ S₀)]
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [c₀, hi]
        · intro i _ hi; simp [c₀, hi]
      rw [hsum]
      have hS₀ : ∑ i ∈ S₀, zmodPow α₂ (i * a) =
          zmodPow α₂ (0 * a) + zmodPow α₂ (3 * a) + zmodPow α₂ (5 * a) + zmodPow α₂ (8 * a) := by
        simp only [S₀]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]; ring
      rw [hS₀, zero_mul, zmodPow_zero, show (8 : ZMod 15) * a = 3 * a + 5 * a by ring,
        zmodPow_add hα₂.pow_eq_one]; ring
    rw [heval]
    have h35 : ∀ x ∈ bch15DefSet, (3 : ZMod 15) * x = 0 ∨ (5 : ZMod 15) * x = 0 := by decide
    rcases h35 a ha with h3a | h5a
    · rw [h3a, zmodPow_zero, add_self_eq_zero_of_two_eq_zero h2 1, zero_mul]
    · rw [h5a, zmodPow_zero, add_self_eq_zero_of_two_eq_zero h2 1, mul_zero]
  exact ⟨hc0_mem, hc0_ne, hwt⟩

private lemma four_le_hammingWeight1D_of_mem_bch15 (hF : Fintype.card F = 2) {α₂ : L}
    (hα₂ : IsPrimitiveRoot α₂ 15) {c : CyclicGroupAlg F 15}
    (hc : c ∈ bchCode1D F 15 α₂ 5 3) (hc0 : c ≠ 0) : 4 ≤ hammingWeight1D c := by
  classical
  have h2 : (2 : L) = 0 := two_eq_zero_of_card_eq_two (F := F) hF
  set S : Finset (ZMod 15) := Finset.univ.filter (fun i : ZMod 15 ↦ c.coeff i ≠ 0)
  have hS_card : S.card = hammingWeight1D c := by
    rw [hammingWeight1D_def, hammingNorm]; simp [S, coeffVec1D_apply]
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hc0; ext i; by_contra hi
    exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have heval_eq : ∀ a : ZMod 15, evalAtRoot1D c α₂ a = ∑ i ∈ S, zmodPow α₂ (i * a) := fun a ↦ by
    rw [evalAtRoot1D_def, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(eq_zero_or_one_of_card_eq_two hF (c.coeff i)).resolve_left (Finset.mem_filter.mp hi).2,
        map_one, one_mul]
    · intro i _ hi
      have hci0 : c.coeff i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hci0, map_zero, zero_mul]
  rw [bchCode1D_def, hF, bchDefiningSet1D_two_fifteen_five_three,
    mem_codeOfDefiningSet1D_iff hα₂.pow_eq_one] at hc
  have h5_zero : ∑ i ∈ S, zmodPow α₂ (i * 5) = 0 := by rw [← heval_eq 5]; exact hc 5 (by decide)
  have h3_zero : ∑ i ∈ S, zmodPow α₂ (i * 3) = 0 := by rw [← heval_eq 3]; exact hc 3 (by decide)
  have hmod3 : ∀ k < 3, (S.filter (fun i : ZMod 15 ↦ i.val % 3 = k)).card % 2 = S.card % 2 := by
    let ω : L := zmodPow α₂ (5 : ZMod 15)
    have hω_ne0 : ω ≠ 0 := zmodPow_ne_zero hα₂.pow_eq_one 5
    have hω_ne1 : ω ≠ 1 := fun h1 ↦ absurd ((zmodPow_eq_one_iff hα₂ 5).mp h1) (by decide)
    have hω_pow3 : ω ^ 3 = 1 := by
      rw [zmodPow_pow_nat hα₂.pow_eq_one]; simp [show (5 : ZMod 15) * 3 = 0 by decide]
    have hω_rel : 1 + ω + ω ^ 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hω_pow3 : (ω - 1) * (1 + ω + ω ^ 2) = 0)).resolve_left
        (sub_ne_zero.mpr hω_ne1)
    have hω_sq : ω ^ 2 = 1 + ω :=
      eq_of_add_eq_zero_of_two_eq_zero h2 (by linear_combination hω_rel)
    let a : ℕ → ℕ := fun k ↦ (S.filter (fun i : ZMod 15 ↦ i.val % 3 = k)).card
    have hsum3 : (a 0 : L) + (a 1 : L) * ω + (a 2 : L) * ω ^ 2 = 0 := by
      have hterm : ∀ i : ZMod 15, zmodPow α₂ (i * 5) = ω ^ (i.val % 3) := fun i ↦ by
        rw [zmodPow_pow_nat hα₂.pow_eq_one]; congr 1; revert i; decide
      have hfib : ∑ i ∈ S, ω ^ (i.val % 3) = ∑ k ∈ Finset.range 3, (a k : L) * ω ^ k := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i.val (by decide : 0 < 3)))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ∑ i ∈ S.filter (fun i : ZMod 15 ↦ i.val % 3 = k), ω ^ (i.val % 3)
            = ∑ _i ∈ S.filter (fun i : ZMod 15 ↦ i.val % 3 = k), ω ^ k :=
              Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
          _ = (a k : L) * ω ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      have h0 : ∑ k ∈ Finset.range 3, (a k : L) * ω ^ k = 0 := by
        rw [← hfib]; simpa [hterm] using h5_zero
      simpa [Finset.sum_range_succ, pow_zero, pow_one, mul_one, add_assoc] using h0
    have hlin : ((a 0 + a 2 : ℕ) : L) + ((a 1 + a 2 : ℕ) : L) * ω = 0 := by
      rw [hω_sq] at hsum3; push_cast; linear_combination hsum3
    have ha02 : (a 0 + a 2) % 2 = 0 := by
      rw [← natCast_eq_zero_iff_mod_two h2]; by_contra h0ne
      have h0_one : ((a 0 + a 2 : ℕ) : L) = 1 := by
        rw [natCast_eq_ite_mod_two h2] at h0ne ⊢; split_ifs at h0ne ⊢ <;> tauto
      rw [h0_one] at hlin
      by_cases h1 : (a 1 + a 2) % 2 = 0
      · rw [(natCast_eq_zero_iff_mod_two h2 _).mpr h1, zero_mul, add_zero] at hlin
        exact one_ne_zero hlin
      · rw [natCast_eq_ite_mod_two h2 (a 1 + a 2), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          one_mul] at hlin
        exact hω_ne1 (eq_of_add_eq_zero_of_two_eq_zero h2 hlin).symm
    have ha12 : (a 1 + a 2) % 2 = 0 := by
      rw [← natCast_eq_zero_iff_mod_two h2]
      rw [(natCast_eq_zero_iff_mod_two h2 _).mpr ha02, zero_add] at hlin
      exact (mul_eq_zero.mp hlin).resolve_right hω_ne0
    have hScard : a 0 + a 1 + a 2 = S.card := by
      have h := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range 3)
        (f := fun i : ZMod 15 ↦ i.val % 3)
        (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i.val (by decide)))
      simpa [a, Finset.sum_range_succ, add_assoc] using h.symm
    intro k hk; interval_cases k <;> dsimp only [a] at ha02 ha12 hScard ⊢ <;> omega
  have hmod5 : ∀ k < 5, (S.filter (fun i : ZMod 15 ↦ i.val % 5 = k)).card % 2 = S.card % 2 := by
    let ζ : L := zmodPow α₂ (3 : ZMod 15)
    have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ absurd ((zmodPow_eq_one_iff hα₂ 3).mp h1) (by decide)
    have hζ_pow5 : ζ ^ 5 = 1 := by
      rw [zmodPow_pow_nat hα₂.pow_eq_one]; simp [show (3 : ZMod 15) * 5 = 0 by decide]
    have hζ_rel : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination hζ_pow5 :
        (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0)).resolve_left (sub_ne_zero.mpr hζ_ne1)
    have hζ_pow4 : ζ ^ 4 = 1 + ζ + ζ ^ 2 + ζ ^ 3 :=
      eq_of_add_eq_zero_of_two_eq_zero h2 (by linear_combination hζ_rel)
    let b : ℕ → ℕ := fun k ↦ (S.filter (fun i : ZMod 15 ↦ i.val % 5 = k)).card
    have hsum5 : ∑ k ∈ Finset.range 5, (b k : L) * ζ ^ k = 0 := by
      have hterm : ∀ i : ZMod 15, zmodPow α₂ (i * 3) = ζ ^ (i.val % 5) := fun i ↦ by
        rw [zmodPow_pow_nat hα₂.pow_eq_one]; congr 1; revert i; decide
      have hfib : ∑ i ∈ S, ζ ^ (i.val % 5) = ∑ k ∈ Finset.range 5, (b k : L) * ζ ^ k := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i.val (by decide : 0 < 5)))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ∑ i ∈ S.filter (fun i : ZMod 15 ↦ i.val % 5 = k), ζ ^ (i.val % 5)
            = ∑ _i ∈ S.filter (fun i : ZMod 15 ↦ i.val % 5 = k), ζ ^ k :=
              Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
          _ = (b k : L) * ζ ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hfib]; simpa [hterm] using h3_zero
    let P : L[X] := ∑ k ∈ Finset.range 4, Polynomial.C (((b k + b 4 : ℕ) : L)) * Polynomial.X ^ k
    have hP_eval1 : P.eval ζ = 0 := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_add, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, mul_one] at hsum5 ⊢
      rw [hζ_pow4] at hsum5; linear_combination hsum5
    have hP_eval2 : P.eval (ζ ^ 2) = 0 := by
      rw [eval_sq_poly_natCast h2 (fun k ↦ b k + b 4) ζ, hP_eval1, zero_pow (by decide)]
    have hP_eval4 : P.eval (ζ ^ 4) = 0 := by
      have h := eval_sq_poly_natCast h2 (fun k ↦ b k + b 4) (ζ ^ 2)
      rw [show (ζ ^ 2) ^ 2 = ζ ^ 4 by ring] at h
      rw [h, hP_eval2, zero_pow (by decide)]
    have hP_eval3 : P.eval (ζ ^ 3) = 0 := by
      have h := eval_sq_poly_natCast h2 (fun k ↦ b k + b 4) (ζ ^ 4)
      rw [show (ζ ^ 4) ^ 2 = ζ ^ 3 by linear_combination ζ ^ 3 * hζ_pow5] at h
      rw [h, hP_eval4, zero_pow (by decide)]
    have hP_zero : P = 0 := by
      by_contra hP_ne
      have hζ_pow_eq : ∀ m : ℕ, ζ ^ m = zmodPow α₂ ((3 * m : ℕ) : ZMod 15) := fun m ↦ by
        rw [zmodPow_pow_nat hα₂.pow_eq_one, Nat.cast_mul]; rfl
      have hroots_card : ({ζ, ζ ^ 2, ζ ^ 3, ζ ^ 4} : Finset L).card = 4 := by
        have hinj : ∀ m n : ℕ, (3 * m : ZMod 15) ≠ (3 * n : ZMod 15) → ζ ^ m ≠ ζ ^ n :=
          fun m n hmn heq ↦
            hmn (by simpa using zmodPow_injective hα₂ (by simpa [hζ_pow_eq] using heq))
        have h12 : ζ ≠ ζ ^ 2 := by simpa [pow_one] using hinj 1 2 (by decide)
        have h13 : ζ ≠ ζ ^ 3 := by simpa [pow_one] using hinj 1 3 (by decide)
        have h14 : ζ ≠ ζ ^ 4 := by simpa [pow_one] using hinj 1 4 (by decide)
        simp [Finset.card_insert_of_notMem, h12, h13, h14,
          hinj 2 3 (by decide), hinj 2 4 (by decide), hinj 3 4 (by decide)]
      have hsub : ({ζ, ζ ^ 2, ζ ^ 3, ζ ^ 4} : Finset L) ⊆ P.roots.toFinset := fun x hx ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hdeg : P.natDegree ≤ 3 := le_trans (Polynomial.natDegree_sum_le _ _)
        (Finset.sup_le fun k hk ↦ le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _)
          (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
      have h4le : 4 ≤ 3 := calc
        4 = ({ζ, ζ ^ 2, ζ ^ 3, ζ ^ 4} : Finset L).card := hroots_card.symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ 3 := hdeg
      omega
    have hbk4 : ∀ k < 4, (b k + b 4) % 2 = 0 := fun k hk ↦ by
      rw [← natCast_eq_zero_iff_mod_two h2]
      have hcoeff : (Polynomial.lcoeff L k) P = 0 := by rw [hP_zero, map_zero]
      rw [map_sum] at hcoeff
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
      rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [hjk.symm])
        (fun hk_not ↦ absurd (Finset.mem_range.mpr hk) hk_not)] at hcoeff
      simpa using hcoeff
    have hScard : b 0 + b 1 + b 2 + b 3 + b 4 = S.card := by
      have h := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range 5)
        (f := fun i : ZMod 15 ↦ i.val % 5)
        (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i.val (by decide)))
      simpa [b, Finset.sum_range_succ, add_assoc] using h.symm
    have h0 := hbk4 0 (by decide); have h1 := hbk4 1 (by decide)
    have h2' := hbk4 2 (by decide); have h3' := hbk4 3 (by decide)
    intro k hk; interval_cases k <;> dsimp only [b] at h0 h1 h2' h3' hScard ⊢ <;> omega
  rw [← hS_card]
  exact card_ge_four_of_mod3_mod5_parity hS_ne hmod3 hmod5

end FieldChar2Helpers

/-- **Genuine-carrier counterexample to the non-narrow-sense version of Corollary 4.6**:
over any binary field $F$ ($|F| = 2$), any extension $L / F$, and any odd $n \ge 1$, the binary
primitive BCH code $C = B_2(\alpha_2, 3, 5)$ of length $r = 2^4 - 1 = 15$ and designed distance
$\delta = 2^2 - 1 = 3$ (starting at $b = 5 \ne 1$) and its multiplied-dimension abelian code $C_n$
satisfy $C \ne 0$, $sd^*(C) = sd^*(C_n) = 3$, and $d(C) = d(C_n) = 4 \ne sd^*(C_n)$. -/
theorem bchCode1D_non_narrow_sense_counterexample {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n]
    (hF : Fintype.card F = 2) (hcop_n : Nat.Coprime n 2)
    {α₁ α₂ : L} (hα₁ : IsPrimitiveRoot α₁ n) (hα₂ : IsPrimitiveRoot α₂ 15) :
    let C := bchCode1D F 15 α₂ 5 3
    let Cn := multipliedCode F n (α₁, α₂) C
    C ≠ ⊥ ∧
      strongApparentDistCode1D L C = 3 ∧ minDist1D C = 4 ∧
      strongApparentDistCode2D L Cn = 3 ∧ minDist2D Cn = 4 ∧
      minDist2D Cn ≠ strongApparentDistCode2D L Cn := by
  have hcop_nF : Nat.Coprime n (Fintype.card F) := hF.symm ▸ hcop_n
  have hcop_15 : Nat.Coprime 15 (Fintype.card F) := by rw [hF]; decide
  have hα : IsBivariatePrimitiveRoot n 15 (α₁, α₂) :=
    (isBivariatePrimitiveRoot_def n 15 (α₁, α₂)).mpr ⟨hα₁, hα₂⟩
  set C := bchCode1D F 15 α₂ 5 3 with hC_def
  set Cn := multipliedCode F n (α₁, α₂) C
  obtain ⟨hc0_mem, hc0_ne, hc0_wt⟩ := weight_four_codeword_mem_bch15 (F := F) hF hα₂
  have hC_ne : C ≠ ⊥ := fun hbot ↦ hc0_ne (by rwa [← hC_def, hbot, Submodule.mem_bot] at hc0_mem)
  have hmin1D : minDist1D C = 4 := by
    refine le_antisymm ?_ ?_
    · rw [← hc0_wt]; exact minDist1D_le_hammingWeight1D hc0_mem hc0_ne
    · obtain ⟨c, hcC, hc0, hwt⟩ := exists_mem_ne_zero_hammingWeight1D_eq_minDist1D hC_ne
      rw [← hwt]; exact four_le_hammingWeight1D_of_mem_bch15 hF hα₂ hcC hc0
  have hmin2D : minDist2D Cn = 4 := by
    rw [minDist2D_multipliedCode_eq_minDist1D hα hcop_nF hcop_15 hC_ne, hmin1D]
  have hdef_α₂ : definingSet1D α₂ C = bch15DefSet := by
    rw [hC_def, bchCode1D_def,
      definingSet1D_codeOfDefiningSet1D hα₂ hcop_15 (isQOrbitClosed1D_bchDefiningSet1D _ 5 3),
      hF, bchDefiningSet1D_two_fifteen_five_three]
  have h_at_all : ∀ β : L, IsPrimitiveRoot β 15 → strongApparentDistCodeAt1D β C = 3 :=
    fun β hβ ↦ by
    obtain ⟨u, hu⟩ := exists_zmodPow_eq_of_pow_eq_one hα₂ hβ.pow_eq_one
    obtain ⟨v, hv⟩ := exists_zmodPow_eq_of_pow_eq_one hβ hα₂.pow_eq_one
    have huv : u * v = 1 := zmodPow_injective hα₂ (by
      rw [← zmodPow_zmodPow hα₂.pow_eq_one, hu, hv, zmodPow_def,
        show (1 : ZMod 15).val = 1 from by decide, pow_one])
    have hu_cop : Nat.Coprime u.val 15 := (ZMod.isUnit_iff_coprime u.val 15).mp (by
      rw [ZMod.natCast_zmod_val]; exact isUnit_iff_exists_inv.mpr ⟨v, huv⟩)
    have hdef_β : definingSet1D β C = bch15DefSet := by
      ext x; rw [mem_definingSet1D_iff, ← hu]
      simp_rw [evalAtRoot1D_zmodPow hα₂.pow_eq_one _ u x]
      rw [← mem_definingSet1D_iff, hdef_α₂, mul_mem_bch15DefSet_iff hu_cop x]
    rw [strongApparentDistCodeAt1D_eq_strongApparentDistVec hβ hcop_15 hC_ne, hdef_β,
      strongApparentDistVec_bch15DefSet]
  have h_sd1D : strongApparentDistCode1D L C = 3 := by
    refine le_antisymm ?_ ?_
    · rw [strongApparentDistCode1D_def]
      refine csSup_le ⟨_, ⟨α₂, hα₂, rfl⟩⟩ ?_
      rintro _ ⟨β, hβ, rfl⟩; exact (h_at_all β hβ).le
    · rw [← h_at_all α₂ hα₂]
      exact strongApparentDistCodeAt1D_le_strongApparentDistCode1D hα₂
  have hα₂_opt : α₂ ∈ optimizedRoots1D L C :=
    mem_optimizedRoots1D_iff.mpr ⟨hα₂, by rw [h_sd1D, h_at_all α₂ hα₂]⟩
  have h_sd2D : strongApparentDistCode2D L Cn = 3 := by
    rw [(multipliedCode_strongApparentDist_and_finrank hα₁ hα₂_opt hcop_nF hcop_15 hC_ne).2.1,
      h_sd1D]
  exact ⟨hC_ne, h_sd1D, hmin1D, h_sd2D, hmin2D, by rw [hmin2D, h_sd2D]; decide⟩

/-- Concrete non-vacuity witness for `bchCode1D_non_narrow_sense_counterexample` over
$F = \mathbb{Z}_2$, $L = \mathbb{F}_{16}$ (`GaloisField 2 4`), and $n = 3$. -/
theorem exists_bchCode1D_non_narrow_sense_counterexample :
    ∃ (α₁ α₂ : GaloisField 2 4),
      IsPrimitiveRoot α₁ 3 ∧ IsPrimitiveRoot α₂ 15 ∧
      let C := bchCode1D (ZMod 2) 15 α₂ 5 3
      let Cn := multipliedCode (ZMod 2) 3 (α₁, α₂) C
      C ≠ ⊥ ∧
        strongApparentDistCode1D (GaloisField 2 4) C = 3 ∧ minDist1D C = 4 ∧
        strongApparentDistCode2D (GaloisField 2 4) Cn = 3 ∧ minDist2D Cn = 4 ∧
        minDist2D Cn ≠ strongApparentDistCode2D (GaloisField 2 4) Cn := by
  have hcard : Nat.card (GaloisField 2 4) = 16 := by
    simpa using GaloisField.card 2 4 (by decide)
  have hcard_u : Nat.card (GaloisField 2 4)ˣ = 15 := by
    rw [Nat.card_units, hcard]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
  have hord_u : orderOf g = 15 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard_u]
  have hord : orderOf (g : GaloisField 2 4) = 15 := by
    rw [orderOf_units, hord_u]
  have hα₂ : IsPrimitiveRoot (g : GaloisField 2 4) 15 :=
    IsPrimitiveRoot.iff_orderOf.mpr hord
  have hα₁ : IsPrimitiveRoot ((g : GaloisField 2 4) ^ 5) 3 := by
    simpa using hα₂.pow_of_dvd (by decide : 5 ≠ 0) (by decide : 5 ∣ 15)
  exact ⟨(g : GaloisField 2 4) ^ 5, (g : GaloisField 2 4), hα₁, hα₂,
    bchCode1D_non_narrow_sense_counterexample (F := ZMod 2) (L := GaloisField 2 4) (n := 3)
      (by decide) (by decide) hα₁ hα₂⟩

end BCHCounterexample

end Papers.arxiv_2402_04295
