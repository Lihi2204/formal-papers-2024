module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan Ebejer and Josef Lauri, "Using Schur Rings to Produce GRRs for Dihedral Groups.",
arXiv:2401.02305 (v2), https://arxiv.org/abs/2401.02305. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.SchurRing.Basic
public import PaperLib.Algebra.SchurRing.CayleyAut
public import PaperLib.Combinatorics.SimpleGraph.GraphicalRegularRep
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.Coprime.Basic

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Nat.Choose.Sum

/-!
# Cubic Graphical Regular Representations of Odd Dihedral Groups via Schur Rings

This module formalizes Section 2 of Jonathan Ebejer and Josef Lauri,
*"Using Schur Rings to Produce GRRs for Dihedral Groups."* (`arXiv:2401.02305v2`), constructing
infinite parametric families of cubic (trivalent) graphical regular representations (GRRs) of odd
dihedral groups `DihedralGroup n` from three-reflection connecting sets
`dihedralTripleSet n r s t = {.sr (r : ZMod n), .sr (s : ZMod n), .sr (t : ZMod n)}`
(`{ab^r, ab^s, ab^t}`), proved under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2401_02305`:

* `pair_pow_mem_basicElements_of_coprime`: if `γ : Γ` has odd order `n`, `IsCoprime (r - t) n`,
  and `γ^r + γ^t ∈ 𝓑[S]`, then `γ^s + γ^{-s} ∈ 𝓑[S]` for every `s : ℤ` coprime to `n`.
* `dihedralTripleSet`, `dihedralTripleSet_def`, `mem_dihedralTripleSet_iff`,
  `sr_zero_mul_r_one_zpow`, `dihedralTripleSet_eq_sr_zero_mul_zpow`, `inv_dihedralTripleSet`,
  `one_notMem_dihedralTripleSet`, `ncard_dihedralTripleSet`,
  `isRegularOfDegree_three_mulCayley_dihedralTripleSet`: the three-reflection connecting set
  `{ab^r, ab^s, ab^t}` and its symmetry, loop-freeness, and cubic regularity.
* `isTrivial_ofSet_dihedralTripleSet_of_not_mem_basicElements`,
  `isTrivial_ofSet_dihedralTripleSet_of_natAbs_coprime`: sufficient conditions under which
  `⟨⟨{ab^r, ab^s, ab^t}⟩⟩` is the trivial Schur ring over `DihedralGroup n` for odd `n`.
* `isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul`,
  `isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_sub_two_mul`: cubic GRR criterion under
  `3r - 2s ≡ t (mod n)` for odd `n > 7` and its prime-factor corollary (`n ≠ 7`).
* `isGRR_mulCayley_dihedralTripleSet_of_three_mul_add_eq_four_mul`,
  `isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_add_eq_four_mul`: cubic GRR criterion under
  `3r + s ≡ 4t (mod n)` for odd `n > 5` with `n ≠ 7, 13` and its prime-factor corollary.
* `not_isGRR_mulCayley_dihedralTripleSet_seven_two_three_zero`,
  `not_isGRR_mulCayley_dihedralTripleSet_seven_one_four_zero`,
  `not_isGRR_mulCayley_dihedralTripleSet_thirteen_zero_four_one`: affine-automorphism
  counterexamples establishing sharpness of the `n ≠ 7` and `n ≠ 13` exclusions, paired with
  concrete positive GRR witnesses on `DihedralGroup 11` and `DihedralGroup 49`.

## Source correspondence

* Source file: `Paper1.tex` (`arXiv:2401.02305v2`, Section 2,
  lines 309–524).
* `\label{lem1}` (Lemma 2.1): `pair_pow_mem_basicElements_of_coprime`.
* `\label{lem2}` (Lemma 2.2): `isTrivial_ofSet_dihedralTripleSet_of_not_mem_basicElements`,
  `isTrivial_ofSet_dihedralTripleSet_of_natAbs_coprime`.
* `\label{thm:main}` (Theorem 2.1):
  `isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul`,
  `not_isGRR_mulCayley_dihedralTripleSet_seven_two_three_zero`.
* `\label{cor:tidy}` (Corollary 2.1.1):
  `isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_sub_two_mul`,
  `isGRR_mulCayley_dihedralTripleSet_eleven_three_four_one`,
  `isGRR_mulCayley_dihedralTripleSet_fortyNine_three_four_one`.
* Theorem 2.2 (`Paper1.tex`, lines 503–505):
  `isGRR_mulCayley_dihedralTripleSet_of_three_mul_add_eq_four_mul`,
  `not_isGRR_mulCayley_dihedralTripleSet_seven_one_four_zero`,
  `not_isGRR_mulCayley_dihedralTripleSet_thirteen_zero_four_one`.
* `\label{cor:tidy2}` (Corollary 2.2.1):
  `isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_add_eq_four_mul`,
  `isGRR_mulCayley_dihedralTripleSet_eleven_one_five_two`,
  `isGRR_mulCayley_dihedralTripleSet_fortyNine_one_five_two`.

## Formalization Notes

* **Boundary case `n = 7` in `\label{thm:main}` and `\label{cor:tidy}` (`arXiv:2401.02305v2`,
  lines 321–334, 460)**: the source states `n > 5` (`5 < n.minFac`), but in the proof's analysis of
  `B_6^2` (line 460), the congruence `x(r - s) ≡ y(r - s) (mod n)` with `x ∈ {±1, ±2, ±3}` and
  `y ∈ {±4, ±5, ±6}` admits `(x, y) = (-1, 6), (-2, 5), (-3, 4)` (`y - x = 7`) when `n = 7`. At
  `n = 7` and `(r, s, t) = (2, 3, 0)` (also listed in the Section 3.3 table, line 616), the affine
  automorphism `sr i ↦ sr (2i + 3)` permutes `{sr 2, sr 3, sr 0}` nontrivially while fixing `1`
  (`not_isGRR_mulCayley_dihedralTripleSet_seven_two_three_zero`). Strengthening `5 < n` to `7 < n`
  in Theorem 2.1 (and adding `n ≠ 7` to Corollary 2.1.1, which still holds for composite multiples
  such as `n = 49`) repairs both results sharply.
* **Boundary cases `n = 7` and `n = 13` in Theorem 2.2 and `\label{cor:tidy2}`
  (`arXiv:2401.02305v2`, lines 503–516)**: under `3r + s ≡ 4t (mod n)` (`5 < n`, `5 < n.minFac`),
  `(r, s, t) = (1, 4, 0)` at `n = 7` is stabilized by `sr i ↦ sr (-i + 1)`
  (`not_isGRR_mulCayley_dihedralTripleSet_seven_one_four_zero`), and `(r, s, t) = (0, 4, 1)` at
  `n = 13` is cyclically permuted by `sr i ↦ sr (3i + 1)`
  (`not_isGRR_mulCayley_dihedralTripleSet_thirteen_zero_four_one`). Adding `n ≠ 7` and `n ≠ 13`
  repairs Theorem 2.2 and Corollary 2.2.1 sharply for all odd `n > 5` (including `n = 11` and
  prime powers such as `n = 49, 169`).
* **Nonnegative range in `\label{cor:tidy}` and `\label{cor:tidy2}`**: following Section 3.2's
  standing convention on integer orderings (`Paper1.tex`, line 562) and Section 3.3's table
  (`0 ≤ r, s, t < p`), `0 ≤ r, s, t` is stated explicitly so distinctness below `n.minFac` implies
  pairwise coprime differences modulo `n`.
-/

public section

namespace Papers.arxiv_2401_02305

open SchurRing
open DihedralGroup
open scoped Pointwise

/-! ### 1. Binomial Power Spreading of Basic Pairs in Schur Rings (Lemma 2.1) -/

private lemma choose_strictMono_half {n : ℕ} :
    ∀ {i j : ℕ}, i < j → 2 * j < n → n.choose i < n.choose j := by
  intro i j hij h2j
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep : n.choose k < n.choose (k + 1) := by
      have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
      have hmul : n.choose k * (k + 1) < n.choose (k + 1) * (k + 1) := by
        rw [Nat.choose_succ_right_eq]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
      exact Nat.lt_of_mul_lt_mul_right hmul
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact hstep
    · exact lt_trans (ih hlt (by omega)) hstep

private lemma choose_eq_iff_of_odd {m i k : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hk1 : 1 ≤ k)
    (hk : k < 2 * m + 1) :
    (2 * m + 1).choose k = (2 * m + 1).choose i ↔ k = i ∨ k = 2 * m + 1 - i := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_cases hkm : k ≤ m
    · left
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (choose_strictMono_half hlt (by omega)))
      · rfl
      · exact absurd heq (ne_of_gt (choose_strictMono_half hgt (by omega)))
    · right
      have hsymm : (2 * m + 1).choose (2 * m + 1 - k) = (2 * m + 1).choose k :=
        Nat.choose_symm (n := 2 * m + 1) (k := k) (by omega)
      rw [← hsymm] at heq
      have hsub_eq : 2 * m + 1 - k = i := by
        rcases lt_trichotomy (2 * m + 1 - k) i with hlt | h | hgt
        · exact absurd heq (ne_of_lt (choose_strictMono_half hlt (by omega)))
        · exact h
        · exact absurd heq (ne_of_gt (choose_strictMono_half hgt (by omega)))
      omega
  · rcases h with rfl | rfl
    · rfl
    · exact Nat.choose_symm (n := 2 * m + 1) (k := i) (by omega)

private lemma zpow_ne_of_coprime_gt_one {Γ : Type*} [Group Γ] {γ : Γ} {n : ℕ}
    (hn_ord : orderOf γ = n) (hn1 : 1 < n) {a b : ℤ} (hcop : IsCoprime (a - b) (n : ℤ)) :
    γ ^ a ≠ γ ^ b := by
  intro heq
  have hmod : a ≡ b [ZMOD (n : ℤ)] := by rwa [← hn_ord, ← zpow_eq_zpow_iff_modEq]
  obtain ⟨q, hq⟩ := hmod.symm.dvd
  rcases hcop with ⟨u, v, huv⟩
  have hdvd1 : (n : ℤ) ∣ 1 := ⟨q * u + v, by linear_combination -huv + u * hq⟩
  have hle : n ≤ 1 := Int.le_of_ofNat_le_ofNat (Int.le_of_dvd zero_lt_one hdvd1)
  omega

private lemma coeff_finset_sum_single {Γ ι : Type*} [DecidableEq Γ] (s : Finset ι) (f : ι → Γ)
    (c : ι → ℤ) (g : Γ) :
    (∑ i ∈ s, MonoidAlgebra.single (f i) (c i)).coeff g =
      ∑ i ∈ s, if f i = g then c i else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- In any Schur ring `S` over a finite group `Γ`, if `γ : Γ` has odd order `n`, `r - t` is
coprime to `n`, and `single (γ ^ r) 1 + single (γ ^ t) 1 ∈ S.basicElements`, then
`single (γ ^ s) 1 + single (γ ^ (-s)) 1 ∈ S.basicElements` for every integer `s` coprime to
`n`. -/
theorem pair_pow_mem_basicElements_of_coprime {Γ : Type*} [Group Γ] [Finite Γ]
    {S : SchurRing Γ} {γ : Γ} {n : ℕ} (hn_ord : orderOf γ = n) (hn_odd : Odd n)
    {r t : ℤ} (hrt : IsCoprime (r - t) (n : ℤ))
    (hmem : MonoidAlgebra.single (γ ^ r) 1 + MonoidAlgebra.single (γ ^ t) 1 ∈ S.basicElements)
    {s : ℤ} (hs : IsCoprime s (n : ℤ)) :
    MonoidAlgebra.single (γ ^ s) 1 + MonoidAlgebra.single (γ ^ (-s)) 1 ∈ S.basicElements := by
  classical
  obtain ⟨m, rfl⟩ := hn_odd
  rcases eq_or_ne m 0 with rfl | hm0
  · exfalso
    have hγ1 : γ = 1 := orderOf_eq_one_iff.mp hn_ord
    rw [hγ1, one_zpow, one_zpow] at hmem
    rcases mem_basicElements_iff.mp hmem with ⟨B, _, hB⟩
    have hc := congrArg (fun x : MonoidAlgebra ℤ Γ ↦ x.coeff 1) hB
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hc
    by_cases h1B : (1 : Γ) ∈ B
    · rw [coeff_simpleQuantity_of_mem h1B] at hc; omega
    · rw [coeff_simpleQuantity_of_notMem h1B] at hc; omega
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  set N : ℕ := 2 * m + 1
  have hN_gt1 : 1 < N := by omega
  have hγN : γ ^ (N : ℤ) = 1 := by rw [zpow_natCast, ← hn_ord, pow_orderOf_eq_one]
  set d : ℤ := r - t
  have hne_rt : γ ^ r ≠ γ ^ t := zpow_ne_of_coprime_gt_one hn_ord hN_gt1 hrt
  have hcomm : Commute (MonoidAlgebra.single (γ ^ r) (1 : ℤ))
      (MonoidAlgebra.single (γ ^ t) (1 : ℤ)) := by
    rw [commute_iff_eq, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      ((Commute.refl γ).zpow_left r |>.zpow_right t).eq]
  let P : MonoidAlgebra ℤ Γ :=
    (MonoidAlgebra.single (γ ^ r) 1 + MonoidAlgebra.single (γ ^ t) 1) ^ N
  have hP_mem : P ∈ S := S.pow_mem (S.basicElements_subset hmem) N
  have hsingle_pow : ∀ (a : ℤ) (k : ℕ),
      (MonoidAlgebra.single (γ ^ a) (1 : ℤ)) ^ k = MonoidAlgebra.single (γ ^ (a * (k : ℤ))) 1 := by
    intro a k; induction k with
    | zero => simp only [pow_zero, Nat.cast_zero, mul_zero, zpow_zero, MonoidAlgebra.one_def]
    | succ k ih =>
      rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, ← zpow_add]
      push_cast; ring_nf
  have hP_eq : P = ∑ k ∈ Finset.range (N + 1),
      MonoidAlgebra.single (γ ^ (d * (k : ℤ))) (N.choose k : ℤ) := by
    change (MonoidAlgebra.single (γ ^ r) (1 : ℤ) + MonoidAlgebra.single (γ ^ t) 1) ^ N = _
    rw [hcomm.add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← nsmul_eq_mul', hsingle_pow r k, hsingle_pow t (N - k), MonoidAlgebra.single_mul_single,
      one_mul, ← zpow_add, MonoidAlgebra.smul_single, nsmul_eq_mul, mul_one]
    congr 1
    have hexp : r * (k : ℤ) + t * ((N - k : ℕ) : ℤ) = d * (k : ℤ) + t * (N : ℤ) := by
      rw [Int.ofNat_sub hkle]; dsimp only [d]; ring
    rw [hexp, zpow_add, zpow_mul' γ t (N : ℤ), hγN, one_zpow, mul_one]
  have hd_inj : ∀ {k₁ k₂ : ℕ}, k₁ < N → k₂ < N →
      γ ^ (d * (k₁ : ℤ)) = γ ^ (d * (k₂ : ℤ)) → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    rw [zpow_eq_zpow_iff_modEq, hn_ord, Int.modEq_iff_dvd] at heq
    have hsub : d * (k₂ : ℤ) - d * (k₁ : ℤ) = d * ((k₂ : ℤ) - (k₁ : ℤ)) := by ring
    rw [hsub] at heq
    have hdvd : (N : ℤ) ∣ (k₂ : ℤ) - (k₁ : ℤ) := hrt.symm.dvd_of_dvd_mul_left heq
    rcases eq_or_ne k₁ k₂ with h | hne
    · exact h
    · exfalso
      have habs : ((k₂ : ℤ) - (k₁ : ℤ)).natAbs < N := by omega
      have hpos : 0 < ((k₂ : ℤ) - (k₁ : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
      have hle := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
      omega
  have hP_coeff : ∀ g : Γ, P.coeff g =
      (if (1 : Γ) = g then 2 else 0) +
        ∑ k ∈ Finset.Ico 1 N, if γ ^ (d * (k : ℤ)) = g then (N.choose k : ℤ) else 0 := by
    intro g
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp only [Finset.mem_Ico]; omega
    have hN1 : γ ^ (d * (N : ℤ)) = 1 := by rw [zpow_mul', hγN, one_zpow]
    rw [hP_eq, Finset.sum_range_succ, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_finset_sum_single, hsplit, Finset.sum_insert h0_not, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    simp only [Nat.cast_zero, mul_zero, zpow_zero, Nat.choose_zero_right, Nat.cast_one, hN1,
      Nat.choose_self]
    by_cases h1g : (1 : Γ) = g <;> simp only [h1g, ↓reduceIte] <;> ring
  have hdk_ne_one : ∀ {k : ℕ}, k ∈ Finset.Ico 1 N → γ ^ (d * (k : ℤ)) ≠ 1 := by
    intro k hk heq
    have hk' := Finset.mem_Ico.mp hk
    have h0 : γ ^ (d * ((0 : ℕ) : ℤ)) = 1 := by simp
    have hkeq : k = 0 := hd_inj hk'.2 (by positivity) (heq.trans h0.symm)
    exact absurd hkeq (by linarith [hk'.1])
  have hbasic_half : ∀ i : ℕ, 1 ≤ i → i ≤ m → IsCoprime (i : ℤ) (N : ℤ) →
      MonoidAlgebra.single (γ ^ (d * (i : ℤ))) 1 +
        MonoidAlgebra.single (γ ^ (-(d * (i : ℤ)))) 1 ∈ S.basicElements := by
    intro i hi1 him hi_cop
    have hci_ge : N ≤ N.choose i := by
      rcases eq_or_lt_of_le hi1 with rfl | hlt
      · simp only [Nat.choose_one_right, le_refl]
      · exact le_of_lt (by simpa only [Nat.choose_one_right] using
          choose_strictMono_half hlt (by omega))
    have hneg_eq : γ ^ (-(d * (i : ℤ))) = γ ^ (d * ((N - i : ℕ) : ℤ)) := by
      have hexp : d * ((N - i : ℕ) : ℤ) = -(d * (i : ℤ)) + d * (N : ℤ) := by
        rw [Int.ofNat_sub (by omega)]; ring
      rw [hexp, zpow_add, zpow_mul' γ d (N : ℤ), hγN, one_zpow, mul_one]
    have hpair_ne : γ ^ (d * (i : ℤ)) ≠ γ ^ (-(d * (i : ℤ))) := by
      rw [hneg_eq]; intro heq; have := hd_inj (by omega) (by omega) heq; omega
    have hlevel_eq : levelSet P (N.choose i : ℤ) =
        MonoidAlgebra.single (γ ^ (d * (i : ℤ))) 1 +
          MonoidAlgebra.single (γ ^ (-(d * (i : ℤ)))) 1 := by
      rw [← simpleQuantity_pair hpair_ne]
      refine levelSet_eq_simpleQuantity (Set.ext fun g ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hP_coeff]
      by_cases h1g : (1 : Γ) = g
      · subst h1g
        have hsum0 : (∑ k ∈ Finset.Ico 1 N,
            if γ ^ (d * (k : ℤ)) = 1 then (N.choose k : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ ite_eq_right (hdk_ne_one hk)
        rw [ite_eq_left rfl, hsum0, add_zero]
        refine ⟨fun habs ↦ by omega, fun h ↦ ?_⟩
        rcases h with h | h
        · exact absurd h.symm (hdk_ne_one (Finset.mem_Ico.mpr ⟨hi1, by omega⟩))
        · rw [hneg_eq] at h
          exact absurd h.symm (hdk_ne_one (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      · rw [ite_eq_right h1g, zero_add]
        by_cases hex : ∃ k ∈ Finset.Ico 1 N, γ ^ (d * (k : ℤ)) = g
        · obtain ⟨k₀, hk₀, rfl⟩ := hex
          have hsum_single : (∑ k ∈ Finset.Ico 1 N,
              if γ ^ (d * (k : ℤ)) = γ ^ (d * (k₀ : ℤ)) then (N.choose k : ℤ) else 0) =
              (N.choose k₀ : ℤ) := by
            rw [Finset.sum_eq_single k₀]
            · exact ite_eq_left rfl
            · intro k hk hkne
              exact ite_eq_right fun heq ↦ hkne (hd_inj (Finset.mem_Ico.mp hk).2
                (Finset.mem_Ico.mp hk₀).2 heq)
            · exact fun habs ↦ absurd hk₀ habs
          rw [hsum_single, Int.ofNat_inj,
            choose_eq_iff_of_odd hi1 him (Finset.mem_Ico.mp hk₀).1 (Finset.mem_Ico.mp hk₀).2,
            hneg_eq]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (h1 ▸ rfl)) (fun h2 ↦ Or.inr (h2 ▸ rfl)),
            fun h ↦ h.elim
              (fun h1 ↦ Or.inl (hd_inj (Finset.mem_Ico.mp hk₀).2 (by omega) h1))
              (fun h2 ↦ Or.inr (hd_inj (Finset.mem_Ico.mp hk₀).2 (by omega) h2))⟩
        · push Not at hex
          rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (hex k hk)]
          refine ⟨fun habs ↦ by omega, fun h ↦ ?_⟩
          rcases h with rfl | h
          · exact absurd rfl (hex i (Finset.mem_Ico.mpr ⟨hi1, by omega⟩))
          · rw [hneg_eq] at h
            exact absurd h.symm (hex (N - i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hp_mem : MonoidAlgebra.single (γ ^ (d * (i : ℤ))) 1 +
        MonoidAlgebra.single (γ ^ (-(d * (i : ℤ)))) 1 ∈ S :=
      hlevel_eq ▸ S.levelSet_mem hP_mem (N.choose i : ℤ)
    rcases S.mem_basicElements_or_isolated_of_pair hpair_ne hp_mem with hbasic | ⟨hiso, _⟩
    · exact hbasic
    · exfalso
      have hdi_cop : IsCoprime (d * (i : ℤ)) (N : ℤ) := hrt.mul_left hi_cop
      rcases hdi_cop with ⟨u, v, huv⟩
      have hγ_eq : (γ ^ (d * (i : ℤ))) ^ u = γ := by
        rw [← zpow_mul]
        have hexp : d * (i : ℤ) * u = 1 + (-v) * (N : ℤ) := by linear_combination huv
        rw [hexp, zpow_add, zpow_one, zpow_mul' γ (-v) (N : ℤ), hγN, one_zpow, mul_one]
      have hγ_iso : S.IsIsolated γ := hγ_eq ▸ hiso.zpow u
      have hr_set : ({γ ^ r} : Set Γ) ∈ S.basicSets :=
        isIsolated_iff_singleton_mem_basicSets.mp (hγ_iso.zpow r)
      have hrt_set : ({γ ^ r, γ ^ t} : Set Γ) ∈ S.basicSets := by
        rw [← simpleQuantity_mem_basicElements_iff, simpleQuantity_pair hne_rt]
        exact hmem
      have heq_set := S.eq_of_mem_basicSets hr_set hrt_set (Set.mem_singleton _)
        (Set.mem_insert _ _)
      have ht_mem : γ ^ t ∈ ({γ ^ r} : Set Γ) := heq_set.symm ▸ Set.mem_insert_of_mem _
        (Set.mem_singleton _)
      exact hne_rt (Set.mem_singleton_iff.mp ht_mem).symm
  rcases hrt with ⟨u, v, huv⟩
  have hN_pos_int : (0 : ℤ) < (N : ℤ) := by positivity
  set z : ℤ := (u * s) % (N : ℤ)
  have hz0 : 0 ≤ z := Int.emod_nonneg _ hN_pos_int.ne'
  have hzN : z < (N : ℤ) := Int.emod_lt_of_pos _ hN_pos_int
  set j : ℕ := z.toNat
  have hj_cast : (j : ℤ) = z := Int.toNat_of_nonneg hz0
  have hj_lt : j < N := by omega
  have hdj_mod : d * (j : ℤ) ≡ s [ZMOD (N : ℤ)] := by
    rw [hj_cast, Int.modEq_iff_dvd]
    refine ⟨v * s + d * ((u * s) / (N : ℤ)), ?_⟩
    have hdiv := Int.ediv_mul_add_emod (u * s) (N : ℤ)
    dsimp only [z]
    calc s - d * ((u * s) % (N : ℤ))
        = s * (u * d + v * (N : ℤ)) - d * ((u * s) / (N : ℤ) * (N : ℤ) + (u * s) % (N : ℤ) -
            (u * s) / (N : ℤ) * (N : ℤ)) := by rw [huv, mul_one]; ring
      _ = s * (u * d + v * (N : ℤ)) - d * (u * s - (u * s) / (N : ℤ) * (N : ℤ)) := by rw [hdiv]
      _ = (N : ℤ) * (v * s + d * ((u * s) / (N : ℤ))) := by ring
  have hj_cop : IsCoprime (j : ℤ) (N : ℤ) := by
    obtain ⟨q, hq⟩ := hdj_mod.dvd
    rcases hs with ⟨a, b, hab⟩
    refine ⟨a * d, b + a * q, ?_⟩
    calc (a * d) * (j : ℤ) + (b + a * q) * (N : ℤ)
        = a * (d * (j : ℤ) + (N : ℤ) * q) + b * (N : ℤ) := by ring
      _ = a * s + b * (N : ℤ) := by rw [← hq]; ring
      _ = 1 := hab
  have hj_pos : 1 ≤ j := by
    rcases eq_or_ne j 0 with hj0 | hj0
    · exfalso
      rcases hj_cop with ⟨a, b, hab⟩
      rw [hj0, Nat.cast_zero, mul_zero, zero_add] at hab
      have hle : N ≤ 1 := Int.le_of_ofNat_le_ofNat
        (Int.le_of_dvd zero_lt_one ⟨b, by rw [mul_comm]; exact hab.symm⟩)
      omega
    · omega
  have hγ_dj : γ ^ (d * (j : ℤ)) = γ ^ s := zpow_eq_zpow_iff_modEq.mpr (hn_ord.symm ▸ hdj_mod)
  have hγ_neg_dj : γ ^ (-(d * (j : ℤ))) = γ ^ (-s) := by rw [zpow_neg, hγ_dj, ← zpow_neg]
  rcases le_or_gt j m with hjm | hmj
  · rw [← hγ_dj, ← hγ_neg_dj]
    exact hbasic_half j hj_pos hjm hj_cop
  · set i : ℕ := N - j
    have hi1 : 1 ≤ i := by omega
    have him : i ≤ m := by omega
    have hi_cast : (i : ℤ) = (N : ℤ) - (j : ℤ) := Int.ofNat_sub (le_of_lt hj_lt)
    have hi_cop : IsCoprime (i : ℤ) (N : ℤ) := by
      rcases hj_cop with ⟨a, b, hab⟩
      exact ⟨-a, a + b, by rw [hi_cast]; linear_combination hab⟩
    have hγ_di : γ ^ (d * (i : ℤ)) = γ ^ (-s) := by
      have hexp : d * (i : ℤ) = -(d * (j : ℤ)) + d * (N : ℤ) := by rw [hi_cast]; ring
      rw [hexp, zpow_add, zpow_mul' γ d (N : ℤ), hγN, one_zpow, mul_one, hγ_neg_dj]
    have hγ_neg_di : γ ^ (-(d * (i : ℤ))) = γ ^ s := by
      rw [zpow_neg, hγ_di, ← zpow_neg, neg_neg]
    have hres := hbasic_half i hi1 him hi_cop
    rwa [hγ_di, hγ_neg_di, add_comm] at hres

/-! ### 2. Dihedral Three-Reflection Connecting Sets and Cayley Regularity -/

/-- The three-reflection connecting set `{ab^r, ab^s, ab^t} = {.sr r, .sr s, .sr t}` in
`DihedralGroup n`. -/
def dihedralTripleSet (n : ℕ) (r s t : ℤ) : Set (DihedralGroup n) :=
  {.sr (r : ZMod n), .sr (s : ZMod n), .sr (t : ZMod n)}

/-- Definitional unfolding of `dihedralTripleSet`. -/
theorem dihedralTripleSet_def (n : ℕ) (r s t : ℤ) :
    dihedralTripleSet n r s t = {.sr (r : ZMod n), .sr (s : ZMod n), .sr (t : ZMod n)} := by rfl

/-- Membership characterization for `dihedralTripleSet`. -/
@[simp, grind =] theorem mem_dihedralTripleSet_iff (n : ℕ) (r s t : ℤ) (g : DihedralGroup n) :
    g ∈ dihedralTripleSet n r s t ↔
      g = .sr (r : ZMod n) ∨ g = .sr (s : ZMod n) ∨ g = .sr (t : ZMod n) := by
  simp only [dihedralTripleSet_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Multiplication of `sr 0` by `(r 1) ^ k` yields `sr (k : ZMod n)`. -/
theorem sr_zero_mul_r_one_zpow (n : ℕ) (k : ℤ) :
    (DihedralGroup.sr 0 : DihedralGroup n) * (DihedralGroup.r 1) ^ k =
      DihedralGroup.sr (k : ZMod n) := by
  rw [r_one_zpow, sr_mul_r, zero_add]

/-- Presentation of `dihedralTripleSet n r s t` as `{a b^r, a b^s, a b^t}` with
`a = sr 0` and `b = r 1`. -/
theorem dihedralTripleSet_eq_sr_zero_mul_zpow (n : ℕ) (r s t : ℤ) :
    dihedralTripleSet n r s t =
      {(DihedralGroup.sr 0 : DihedralGroup n) * (DihedralGroup.r 1) ^ r,
       (DihedralGroup.sr 0 : DihedralGroup n) * (DihedralGroup.r 1) ^ s,
       (DihedralGroup.sr 0 : DihedralGroup n) * (DihedralGroup.r 1) ^ t} := by
  simp only [sr_zero_mul_r_one_zpow, dihedralTripleSet_def]

/-- Every three-reflection connecting set `dihedralTripleSet n r s t` is inverse-closed. -/
@[simp] theorem inv_dihedralTripleSet (n : ℕ) (r s t : ℤ) :
    (dihedralTripleSet n r s t)⁻¹ = dihedralTripleSet n r s t := by
  ext g
  simp only [Set.mem_inv, mem_dihedralTripleSet_iff]
  rcases g with i | i <;> simp [inv_r, inv_sr]

/-- The identity `1 : DihedralGroup n` never belongs to `dihedralTripleSet n r s t`. -/
theorem one_notMem_dihedralTripleSet (n : ℕ) (r s t : ℤ) :
    (1 : DihedralGroup n) ∉ dihedralTripleSet n r s t := by
  simp only [mem_dihedralTripleSet_iff, one_def]
  rintro (h | h | h) <;> cases h

/-- When `(r : ZMod n)`, `(s : ZMod n)`, `(t : ZMod n)` are pairwise distinct,
`dihedralTripleSet n r s t` has cardinality `3`. -/
theorem ncard_dihedralTripleSet {n : ℕ} {r s t : ℤ}
    (hrs : (r : ZMod n) ≠ s) (hrt : (r : ZMod n) ≠ t) (hst : (s : ZMod n) ≠ t) :
    (dihedralTripleSet n r s t).ncard = 3 := by
  rw [dihedralTripleSet_def]
  have h1 : (DihedralGroup.sr (r : ZMod n) : DihedralGroup n) ∉
      ({DihedralGroup.sr (s : ZMod n), DihedralGroup.sr (t : ZMod n)} :
        Set (DihedralGroup n)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.sr.injEq]
    exact not_or.mpr ⟨hrs, hrt⟩
  have h2 : (DihedralGroup.sr (s : ZMod n) : DihedralGroup n) ≠
      DihedralGroup.sr (t : ZMod n) := by
    simpa only [ne_eq, DihedralGroup.sr.injEq] using hst
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_pair h2]

/-- When `(r : ZMod n)`, `(s : ZMod n)`, `(t : ZMod n)` are pairwise distinct,
`SimpleGraph.mulCayley (dihedralTripleSet n r s t)` is `3`-regular. -/
theorem isRegularOfDegree_three_mulCayley_dihedralTripleSet {n : ℕ} {r s t : ℤ}
    [(SimpleGraph.mulCayley (dihedralTripleSet n r s t)).LocallyFinite]
    (hrs : (r : ZMod n) ≠ s) (hrt : (r : ZMod n) ≠ t) (hst : (s : ZMod n) ≠ t) :
    (SimpleGraph.mulCayley (dihedralTripleSet n r s t)).IsRegularOfDegree 3 :=
  (SimpleGraph.isRegularOfDegree_mulCayley_iff_ncard_eq
    (one_notMem_dihedralTripleSet n r s t) (inv_dihedralTripleSet n r s t) 3).mpr
    (ncard_dihedralTripleSet hrs hrt hst)

private lemma isCoprime_iff_natAbs_coprime {a : ℤ} {n : ℕ} :
    IsCoprime a (n : ℤ) ↔ a.natAbs.Coprime n := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one]

private lemma zmod_ne_of_coprime_sub {n : ℕ} (hn1 : n ≠ 1) {a b : ℤ}
    (hcop : IsCoprime (a - b) (n : ℤ)) : (a : ZMod n) ≠ b := by
  intro heq
  have hdvd : (n : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact heq
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨q, hq⟩
  have hn_dvd : (n : ℤ) ∣ 1 := ⟨u * q + v, by linear_combination -huv + u * hq⟩
  have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hn_dvd
  have hpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [Nat.cast_zero, zero_dvd_iff, one_ne_zero] at hn_dvd
  have hle' : n ≤ 1 := by exact_mod_cast hle
  omega

private lemma modEq_of_r_eq {n : ℕ} {a b : ℤ}
    (h : (DihedralGroup.r (a : ZMod n) : DihedralGroup n) = DihedralGroup.r (b : ZMod n)) :
    a ≡ b [ZMOD (n : ℤ)] :=
  (ZMod.intCast_eq_intCast_iff a b n).mp (DihedralGroup.r.inj h)

private lemma r_eq_r_of_modEq {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (n : ℤ)]) :
    (DihedralGroup.r (a : ZMod n) : DihedralGroup n) = DihedralGroup.r (b : ZMod n) :=
  congrArg DihedralGroup.r ((ZMod.intCast_eq_intCast_iff a b n).mpr h)

private lemma sr_eq_sr_of_modEq {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (n : ℤ)]) :
    (DihedralGroup.sr (a : ZMod n) : DihedralGroup n) = DihedralGroup.sr (b : ZMod n) :=
  congrArg DihedralGroup.sr ((ZMod.intCast_eq_intCast_iff a b n).mpr h)

private lemma closure_pair_sr_r_of_coprime {n : ℕ} {a d : ℤ} (hd : IsCoprime d (n : ℤ)) :
    Subgroup.closure
      ({DihedralGroup.sr (a : ZMod n), DihedralGroup.r (d : ZMod n)} : Set (DihedralGroup n)) =
      ⊤ := by
  rw [eq_top_iff]
  intro g _
  set H := Subgroup.closure
    ({DihedralGroup.sr (a : ZMod n), DihedralGroup.r (d : ZMod n)} : Set (DihedralGroup n))
  have hsa : DihedralGroup.sr (a : ZMod n) ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have hrd : DihedralGroup.r (d : ZMod n) ∈ H := Subgroup.subset_closure (Or.inr rfl)
  rcases hd with ⟨u, v, huv⟩
  have hr1_eq : (DihedralGroup.r (d : ZMod n)) ^ u = DihedralGroup.r 1 := by
    rw [← r_one_zpow d, ← zpow_mul, r_one_zpow]
    have hmod : d * u ≡ 1 [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨v, by rw [← huv]; ring⟩
    exact congrArg DihedralGroup.r (by
      simpa only [Int.cast_one] using (ZMod.intCast_eq_intCast_iff (d * u) 1 n).mpr hmod)
  have hr1 : DihedralGroup.r (1 : ZMod n) ∈ H := hr1_eq ▸ Subgroup.zpow_mem H hrd u
  have hr_mem : ∀ i : ZMod n, DihedralGroup.r i ∈ H := fun i ↦ by
    have hi : DihedralGroup.r i = (DihedralGroup.r (1 : ZMod n)) ^ (ZMod.cast i : ℤ) := by
      rw [r_one_zpow, ZMod.intCast_zmod_cast]
    exact hi ▸ Subgroup.zpow_mem H hr1 _
  have hsr0 : DihedralGroup.sr (0 : ZMod n) ∈ H := by
    have heq : DihedralGroup.sr (a : ZMod n) * DihedralGroup.r (-(a : ZMod n)) =
        DihedralGroup.sr (0 : ZMod n) := by
      rw [sr_mul_r, add_neg_cancel]
    exact heq ▸ Subgroup.mul_mem H hsa (hr_mem _)
  rcases g with i | i
  · exact hr_mem i
  · have heq : DihedralGroup.sr (0 : ZMod n) * DihedralGroup.r i = DihedralGroup.sr i := by
      rw [sr_mul_r, zero_add]
    exact heq ▸ Subgroup.mul_mem H hsr0 (hr_mem i)

private lemma closure_dihedralTripleSet_eq_top {n : ℕ} {r s t : ℤ}
    (hrs : IsCoprime (r - s) (n : ℤ)) :
    Subgroup.closure (dihedralTripleSet n r s t) = ⊤ := by
  have hsa : DihedralGroup.sr (r : ZMod n) ∈ Subgroup.closure (dihedralTripleSet n r s t) :=
    Subgroup.subset_closure (by simp)
  have hsb : DihedralGroup.sr (s : ZMod n) ∈ Subgroup.closure (dihedralTripleSet n r s t) :=
    Subgroup.subset_closure (by simp)
  have hrd : DihedralGroup.r ((s - r : ℤ) : ZMod n) ∈
      Subgroup.closure (dihedralTripleSet n r s t) := by
    have hmul : DihedralGroup.sr (r : ZMod n) * DihedralGroup.sr (s : ZMod n) =
        DihedralGroup.r ((s - r : ℤ) : ZMod n) := by
      rw [sr_mul_sr, Int.cast_sub]
    exact hmul ▸ Subgroup.mul_mem _ hsa hsb
  have hsub_cop : IsCoprime (s - r) (n : ℤ) := by
    have heq : s - r = -(r - s) := by ring
    exact heq ▸ hrs.neg_left
  refine eq_top_iff.mpr ?_
  rw [← closure_pair_sr_r_of_coprime (a := r) hsub_cop, Subgroup.closure_le]
  rintro _ (rfl | rfl) <;> assumption

private lemma isIsolated_sr_and_r_imp_trivial {n : ℕ} [NeZero n]
    {S : SchurRing (DihedralGroup n)} {a d : ℤ} (hd : IsCoprime d (n : ℤ))
    (hsa : S.IsIsolated (DihedralGroup.sr (a : ZMod n)))
    (hrd : S.IsIsolated (DihedralGroup.r (d : ZMod n))) : S.IsTrivial := by
  refine isTrivial_of_closure_eq_top (closure_pair_sr_r_of_coprime (a := a) hd) ?_
  rintro _ (rfl | rfl) <;> assumption

/-! ### 3. Triviality of `ofSet (dihedralTripleSet n r s t)` (Lemma 2.2) -/

private lemma isTrivial_of_pair_and_isolated_dihedralTripleSet {n : ℕ} [NeZero n]
    (hn_odd : Odd n) (hn1 : n ≠ 1)
    {S : SchurRing (DihedralGroup n)} {a b c : ℤ}
    (hab : IsCoprime (a - b) (n : ℤ)) (hac : IsCoprime (a - c) (n : ℤ))
    (hno : ¬ (a + c ≡ 2 * b [ZMOD (n : ℤ)]))
    (hpair : MonoidAlgebra.single (DihedralGroup.sr (a : ZMod n)) 1 +
      MonoidAlgebra.single (DihedralGroup.sr (c : ZMod n)) 1 ∈ S.basicElements)
    (hiso_b : S.IsIsolated (DihedralGroup.sr (b : ZMod n))) : S.IsTrivial := by
  have hprod : MonoidAlgebra.single (DihedralGroup.r ((b - a : ℤ) : ZMod n)) (1 : ℤ) +
      MonoidAlgebra.single (DihedralGroup.r ((b - c : ℤ) : ZMod n)) 1 ∈ S := by
    have heq : (MonoidAlgebra.single (DihedralGroup.sr (a : ZMod n)) (1 : ℤ) +
          MonoidAlgebra.single (DihedralGroup.sr (c : ZMod n)) 1) *
          MonoidAlgebra.single (DihedralGroup.sr (b : ZMod n)) 1 =
        MonoidAlgebra.single (DihedralGroup.r ((b - a : ℤ) : ZMod n)) 1 +
          MonoidAlgebra.single (DihedralGroup.r ((b - c : ℤ) : ZMod n)) 1 := by
      rw [add_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        mul_one, sr_mul_sr, sr_mul_sr, Int.cast_sub, Int.cast_sub]
    exact heq ▸ S.mul_mem (S.basicElements_subset hpair) (isIsolated_iff_single_mem.mp hiso_b)
  have hne_pair : (DihedralGroup.r ((b - a : ℤ) : ZMod n) : DihedralGroup n) ≠
      DihedralGroup.r ((b - c : ℤ) : ZMod n) := by
    intro heq
    have hdiff : IsCoprime ((b - a) - (b - c)) (n : ℤ) := by
      have h1 : (b - a) - (b - c) = -(a - c) := by ring
      exact h1 ▸ hac.neg_left
    exact zmod_ne_of_coprime_sub hn1 hdiff (DihedralGroup.r.inj heq)
  rcases S.mem_basicElements_or_isolated_of_pair hne_pair hprod with
    hpair_rot | ⟨hiso_ba, _⟩
  · exfalso
    have hdiff_cop : IsCoprime ((b - a) - (b - c)) (n : ℤ) := by
      have heq : (b - a) - (b - c) = -(a - c) := by ring
      exact heq ▸ hac.neg_left
    have hmem_pow : MonoidAlgebra.single ((DihedralGroup.r (1 : ZMod n) : DihedralGroup n) ^
          (b - a)) 1 +
        MonoidAlgebra.single ((DihedralGroup.r (1 : ZMod n) : DihedralGroup n) ^ (b - c)) 1 ∈
        S.basicElements := by
      simpa only [r_one_zpow] using hpair_rot
    have hsym := pair_pow_mem_basicElements_of_coprime (n := n)
      (γ := DihedralGroup.r (1 : ZMod n)) DihedralGroup.orderOf_r_one hn_odd hdiff_cop
      hmem_pow hab
    have hsym' : MonoidAlgebra.single (DihedralGroup.r ((a - b : ℤ) : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.r ((b - a : ℤ) : ZMod n)) 1 ∈ S.basicElements := by
      simpa only [r_one_zpow, neg_sub] using hsym
    have hset1 : ({DihedralGroup.r ((b - a : ℤ) : ZMod n),
        DihedralGroup.r ((b - c : ℤ) : ZMod n)} : Set (DihedralGroup n)) ∈ S.basicSets := by
      rw [← simpleQuantity_mem_basicElements_iff, simpleQuantity_pair hne_pair]
      exact hpair_rot
    have hne_sym : (DihedralGroup.r ((a - b : ℤ) : ZMod n) : DihedralGroup n) ≠
        DihedralGroup.r ((b - a : ℤ) : ZMod n) := by
      intro heq
      have hmod := modEq_of_r_eq heq
      have h2ba : 2 * (a - b) ≡ 0 [ZMOD (n : ℤ)] := by
        obtain ⟨q, hq⟩ := hmod.symm.dvd
        rw [Int.modEq_iff_dvd]
        exact ⟨-q, by linear_combination -hq⟩
      have h2cop : IsCoprime (2 : ℤ) (n : ℤ) := by
        rw [isCoprime_iff_natAbs_coprime]
        exact Nat.coprime_two_left.mpr hn_odd
      have hdvd1 : (n : ℤ) ∣ 1 := by
        rcases h2cop.mul_left hab with ⟨u, v, huv⟩
        obtain ⟨q, hq⟩ := h2ba.dvd
        exact ⟨u * (-q) + v, by rw [← huv]; linear_combination -u * hq⟩
      have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
      have hle' : n ≤ 1 := by exact_mod_cast hle
      have hpos : 0 < n := NeZero.pos n
      omega
    have hset2 : ({DihedralGroup.r ((a - b : ℤ) : ZMod n),
        DihedralGroup.r ((b - a : ℤ) : ZMod n)} : Set (DihedralGroup n)) ∈ S.basicSets := by
      rw [← simpleQuantity_mem_basicElements_iff, simpleQuantity_pair hne_sym]
      exact hsym'
    have heq_set := S.eq_of_mem_basicSets hset1 hset2 (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hbc_mem : DihedralGroup.r ((b - c : ℤ) : ZMod n) ∈
        ({DihedralGroup.r ((a - b : ℤ) : ZMod n),
          DihedralGroup.r ((b - a : ℤ) : ZMod n)} : Set (DihedralGroup n)) :=
      heq_set ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases hbc_mem with h1 | h2
    · have hmod := modEq_of_r_eq h1
      apply hno
      obtain ⟨q, hq⟩ := hmod.dvd
      rw [Int.modEq_iff_dvd]
      exact ⟨-q, by linear_combination -hq⟩
    · exact hne_pair h2.symm
  · have hba_cop : IsCoprime (b - a) (n : ℤ) := by
      have heq : b - a = -(a - b) := by ring
      exact heq ▸ hab.neg_left
    exact isIsolated_sr_and_r_imp_trivial hba_cop hiso_b hiso_ba

/-- **Lemma 2.2**: for odd `n`, if `simpleQuantity (dihedralTripleSet n r s t)`
is not a basic element of `ofSet (dihedralTripleSet n r s t)`, all pairwise differences of
`r, s, t` are coprime to `n`, and no two of `r, s, t` sum to twice the third modulo `n`, then
`ofSet (dihedralTripleSet n r s t)` is trivial. -/
theorem isTrivial_ofSet_dihedralTripleSet_of_not_mem_basicElements {n : ℕ} [NeZero n]
    (hn_odd : Odd n) {r s t : ℤ} (hrs : IsCoprime (r - s) (n : ℤ))
    (hrt : IsCoprime (r - t) (n : ℤ)) (hst : IsCoprime (s - t) (n : ℤ))
    (hnot : simpleQuantity (dihedralTripleSet n r s t) ∉
      (ofSet (dihedralTripleSet n r s t)).basicElements)
    (hno_arith : ¬ (r + t ≡ 2 * s [ZMOD (n : ℤ)]) ∧
      ¬ (r + s ≡ 2 * t [ZMOD (n : ℤ)]) ∧
      ¬ (s + t ≡ 2 * r [ZMOD (n : ℤ)])) :
    (ofSet (dihedralTripleSet n r s t)).IsTrivial := by
  have hn1 : n ≠ 1 := by
    intro h1
    apply hno_arith.1
    rw [h1, Nat.cast_one]
    exact Int.modEq_one
  have hrs_ne : (DihedralGroup.sr (r : ZMod n) : DihedralGroup n) ≠
      DihedralGroup.sr (s : ZMod n) :=
    fun h ↦ zmod_ne_of_coprime_sub hn1 hrs (DihedralGroup.sr.inj h)
  have hrt_ne : (DihedralGroup.sr (r : ZMod n) : DihedralGroup n) ≠
      DihedralGroup.sr (t : ZMod n) :=
    fun h ↦ zmod_ne_of_coprime_sub hn1 hrt (DihedralGroup.sr.inj h)
  have hst_ne : (DihedralGroup.sr (s : ZMod n) : DihedralGroup n) ≠
      DihedralGroup.sr (t : ZMod n) :=
    fun h ↦ zmod_ne_of_coprime_sub hn1 hst (DihedralGroup.sr.inj h)
  set S := ofSet (dihedralTripleSet n r s t)
  have hC_eq : simpleQuantity (dihedralTripleSet n r s t) =
      MonoidAlgebra.single (DihedralGroup.sr (r : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.sr (s : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.sr (t : ZMod n)) 1 := by
    rw [dihedralTripleSet_def, simpleQuantity_triple hrs_ne hrt_ne hst_ne]
  have hmem_S : MonoidAlgebra.single (DihedralGroup.sr (r : ZMod n)) (1 : ℤ) +
      MonoidAlgebra.single (DihedralGroup.sr (s : ZMod n)) 1 +
      MonoidAlgebra.single (DihedralGroup.sr (t : ZMod n)) 1 ∈ S :=
    hC_eq ▸ simpleQuantity_mem_ofSet _
  have hnot' : MonoidAlgebra.single (DihedralGroup.sr (r : ZMod n)) (1 : ℤ) +
      MonoidAlgebra.single (DihedralGroup.sr (s : ZMod n)) 1 +
      MonoidAlgebra.single (DihedralGroup.sr (t : ZMod n)) 1 ∉ S.basicElements :=
    hC_eq ▸ hnot
  rcases S.isolated_or_pair_mem_basicElements_of_triple hrs_ne hrt_ne hst_ne hmem_S hnot' with
    ⟨_, _, _⟩ | ⟨hrs_p, ht_iso⟩ | ⟨hrt_p, hs_iso⟩ | ⟨hst_p, hr_iso⟩
  · refine isTrivial_of_closure_eq_top (closure_dihedralTripleSet_eq_top (t := t) hrs) ?_
    intro g hg
    rcases (mem_dihedralTripleSet_iff n r s t g).mp hg with rfl | rfl | rfl <;> assumption
  · exact isTrivial_of_pair_and_isolated_dihedralTripleSet hn_odd hn1 hrt hrs
      hno_arith.2.1 hrs_p ht_iso
  · exact isTrivial_of_pair_and_isolated_dihedralTripleSet hn_odd hn1 hrs hrt
      hno_arith.1 hrt_p hs_iso
  · exact isTrivial_of_pair_and_isolated_dihedralTripleSet hn_odd hn1
      (by simpa [neg_sub] using hrs.neg_left) hst
      hno_arith.2.2 hst_p hr_iso

/-- **Lemma 2.2**, `Nat.Coprime` difference form. -/
theorem isTrivial_ofSet_dihedralTripleSet_of_natAbs_coprime {n : ℕ} [NeZero n] (hn_odd : Odd n)
    {r s t : ℤ} (hrs : (r - s).natAbs.Coprime n) (hrt : (r - t).natAbs.Coprime n)
    (hst : (s - t).natAbs.Coprime n)
    (hnot : simpleQuantity (dihedralTripleSet n r s t) ∉
      (ofSet (dihedralTripleSet n r s t)).basicElements)
    (hno_arith : ¬ (r + t ≡ 2 * s [ZMOD (n : ℤ)]) ∧
      ¬ (r + s ≡ 2 * t [ZMOD (n : ℤ)]) ∧
      ¬ (s + t ≡ 2 * r [ZMOD (n : ℤ)])) :
    (ofSet (dihedralTripleSet n r s t)).IsTrivial :=
  isTrivial_ofSet_dihedralTripleSet_of_not_mem_basicElements hn_odd
    (isCoprime_iff_natAbs_coprime.mpr hrs) (isCoprime_iff_natAbs_coprime.mpr hrt)
    (isCoprime_iff_natAbs_coprime.mpr hst) hnot hno_arith

/-! ### 4. Shared Schur–Wielandt Helpers for Squared Rotation Sums -/

private lemma r_int_zpow {n : ℕ} (d k : ℤ) :
    (DihedralGroup.r (d : ZMod n) : DihedralGroup n) ^ k =
      DihedralGroup.r ((k * d : ℤ) : ZMod n) := by
  rw [← r_one_zpow, ← zpow_mul, r_one_zpow]
  congr 1; push_cast; ring

private lemma sr_mul_sr_eq_r_zpow {n : ℕ} {d k a b : ℤ} (hmod : b - a ≡ k * d [ZMOD (n : ℤ)]) :
    (DihedralGroup.sr (a : ZMod n) : DihedralGroup n) * DihedralGroup.sr (b : ZMod n) =
      (DihedralGroup.r (d : ZMod n)) ^ k := by
  rw [sr_mul_sr, r_int_zpow, ← Int.cast_sub]
  exact r_eq_r_of_modEq hmod

private lemma sr_ne_of_coprime_sub {n : ℕ} (hn1 : n ≠ 1) {a b : ℤ}
    (hcop : IsCoprime (a - b) (n : ℤ)) :
    (DihedralGroup.sr (a : ZMod n) : DihedralGroup n) ≠ DihedralGroup.sr (b : ZMod n) :=
  fun h ↦ zmod_ne_of_coprime_sub hn1 hcop (DihedralGroup.sr.inj h)

private lemma coeff_sq_sum_zpow (I : Finset ℤ) {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (x g : Γ) :
    ((∑ i ∈ I, MonoidAlgebra.single (x ^ i) (1 : ℤ)) *
      (∑ j ∈ I, MonoidAlgebra.single (x ^ j) (1 : ℤ))).coeff g =
      ∑ p ∈ I ×ˢ I, if x ^ (p.1 + p.2) = g then (1 : ℤ) else 0 := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, ← zpow_add]
  rw [← Finset.sum_product']
  exact coeff_finset_sum_single (I ×ˢ I) (fun p ↦ x ^ (p.1 + p.2)) (fun _ ↦ (1 : ℤ)) g

private lemma r_zpow_eq_iff_modEq {n : ℕ} {d : ℤ} (hd : IsCoprime d (n : ℤ))
    (j₁ j₂ : ℤ) :
    ((DihedralGroup.r (d : ZMod n) : DihedralGroup n) ^ j₁ =
      (DihedralGroup.r (d : ZMod n) : DihedralGroup n) ^ j₂) ↔ j₁ ≡ j₂ [ZMOD (n : ℤ)] := by
  rw [← r_one_zpow d, ← zpow_mul, ← zpow_mul, zpow_eq_zpow_iff_modEq, DihedralGroup.orderOf_r_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h.dvd
    exact (Int.modEq_iff_dvd).mpr (hd.symm.dvd_of_dvd_mul_left ⟨q, by linear_combination hq⟩)
  · obtain ⟨q, hq⟩ := h.dvd
    rw [Int.modEq_iff_dvd]
    exact ⟨d * q, by linear_combination d * hq⟩

private lemma isCoprime_two_of_odd {n : ℕ} (hn_odd : Odd n) : IsCoprime (2 : ℤ) (n : ℤ) := by
  rw [isCoprime_iff_natAbs_coprime]
  exact Nat.coprime_two_left.mpr hn_odd

private lemma isCoprime_of_dvd_modEq {n : ℕ} {a b c : ℤ} (ha : IsCoprime a (n : ℤ))
    (hmod : a ≡ b * c [ZMOD (n : ℤ)]) : IsCoprime b (n : ℤ) := by
  obtain ⟨q, hq⟩ := hmod.dvd
  rcases ha with ⟨u, v, huv⟩
  refine ⟨u * c, v - u * q, ?_⟩
  have hbc : b * c - (n : ℤ) * q = a := by linear_combination hq
  calc (u * c) * b + (v - u * q) * (n : ℤ)
      = u * (b * c - (n : ℤ) * q) + v * (n : ℤ) := by ring
    _ = u * a + v * (n : ℤ) := by rw [hbc]
    _ = 1 := huv

private lemma not_modEq_zero_of_isCoprime_mul_of_nat_lt {n : ℕ} {d k : ℤ}
    (hd : IsCoprime d (n : ℤ)) (hk0 : k ≠ 0) (hkn : k.natAbs < n) :
    ¬ (k * d ≡ 0 [ZMOD (n : ℤ)]) := by
  intro hmod
  obtain ⟨q, hq⟩ := hmod.symm.dvd
  have hdvd_k : (n : ℤ) ∣ k := hd.symm.dvd_of_dvd_mul_right ⟨q, by linear_combination hq⟩
  have hle : n ≤ k.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) (Int.natCast_dvd.mp hdvd_k)
  omega

private lemma sr_add_mul_eq_iff_modEq {n : ℕ} {r d a b : ℤ} (hd : IsCoprime d (n : ℤ)) :
    (DihedralGroup.sr ((r + a * d : ℤ) : ZMod n) : DihedralGroup n) =
      DihedralGroup.sr ((r + b * d : ℤ) : ZMod n) ↔ a ≡ b [ZMOD (n : ℤ)] := by
  rw [DihedralGroup.sr.injEq, ZMod.intCast_eq_intCast_iff (r + a * d) (r + b * d) n]
  refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hmod.dvd
    exact (Int.modEq_iff_dvd).mpr (hd.symm.dvd_of_dvd_mul_right ⟨q, by linear_combination hq⟩)
  · obtain ⟨q, hq⟩ := hmod.dvd
    exact (Int.modEq_iff_dvd).mpr ⟨q * d, by linear_combination d * hq⟩

private lemma modEq_iff_eq_of_natAbs_lt {n : ℕ} {a b : ℤ} (hlt : (a - b).natAbs < n) :
    a ≡ b [ZMOD (n : ℤ)] ↔ a = b := by
  refine ⟨fun hmod ↦ ?_, fun h ↦ h ▸ Int.ModEq.refl _⟩
  by_contra hne
  obtain ⟨q, hq⟩ := hmod.dvd
  have hpos : 0 < (b - a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hdvd : n ∣ (b - a).natAbs := Int.natCast_dvd.mp ⟨q, by linear_combination hq⟩
  have hle := Nat.le_of_dvd hpos hdvd
  omega

private lemma ite_modEq_of_lt {n : ℕ} (M : ℕ) (hMn : M ≤ n) {a b : ℤ}
    (hlt : (a - b).natAbs < M) :
    (if a ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0) = if a = b then 1 else 0 := by
  simp only [modEq_iff_eq_of_natAbs_lt (lt_of_lt_of_le hlt hMn)]

private lemma r_zpow_ne_neg_of_lt {n : ℕ} {d : ℤ} (hd : IsCoprime d (n : ℤ))
    {a : ℤ} (ha0 : a ≠ 0) (hlt : (2 * a).natAbs < n) :
    (DihedralGroup.r (d : ZMod n) : DihedralGroup n) ^ a ≠
      (DihedralGroup.r (d : ZMod n)) ^ (-a) := fun h ↦ by
  have hmod := (r_zpow_eq_iff_modEq hd a (-a)).mp h
  rw [modEq_iff_eq_of_natAbs_lt (by simpa [two_mul] using hlt)] at hmod
  omega

private lemma coeff_triple_sr_add_mul_single_r {n : ℕ} {r d a₁ a₂ a₃ k b : ℤ}
    (hd : IsCoprime d (n : ℤ)) :
    ((MonoidAlgebra.single (DihedralGroup.sr ((r + a₁ * d : ℤ) : ZMod n)) (1 : ℤ) +
        MonoidAlgebra.single (DihedralGroup.sr ((r + a₂ * d : ℤ) : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.sr ((r + a₃ * d : ℤ) : ZMod n)) 1) *
      MonoidAlgebra.single (DihedralGroup.r ((k * d : ℤ) : ZMod n)) 1).coeff
        (DihedralGroup.sr ((r + b * d : ℤ) : ZMod n)) =
      (if a₁ + k ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0) +
      (if a₂ + k ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0) +
      (if a₃ + k ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0) := by
  classical
  have hstep : ∀ a : ℤ,
      ((DihedralGroup.sr ((r + a * d : ℤ) : ZMod n) : DihedralGroup n) *
          DihedralGroup.r ((k * d : ℤ) : ZMod n) =
        DihedralGroup.sr ((r + b * d : ℤ) : ZMod n)) ↔ a + k ≡ b [ZMOD (n : ℤ)] := fun a ↦ by
    rw [sr_mul_r, ← Int.cast_add, show r + a * d + k * d = r + (a + k) * d by ring]
    exact sr_add_mul_eq_iff_modEq hd
  simp only [add_mul, MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_add,
    Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, hstep]

private lemma coeff_triple_sr_add_mul_pair_r {n : ℕ} {r d a₁ a₂ a₃ k₁ k₂ b : ℤ}
    (hd : IsCoprime d (n : ℤ)) :
    ((MonoidAlgebra.single (DihedralGroup.sr ((r + a₁ * d : ℤ) : ZMod n)) (1 : ℤ) +
        MonoidAlgebra.single (DihedralGroup.sr ((r + a₂ * d : ℤ) : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.sr ((r + a₃ * d : ℤ) : ZMod n)) 1) *
      (MonoidAlgebra.single (DihedralGroup.r ((k₁ * d : ℤ) : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.r ((k₂ * d : ℤ) : ZMod n)) 1)).coeff
        (DihedralGroup.sr ((r + b * d : ℤ) : ZMod n)) =
      ((if a₁ + k₁ ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0) +
       (if a₁ + k₂ ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0)) +
      ((if a₂ + k₁ ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0) +
       (if a₂ + k₂ ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0)) +
      ((if a₃ + k₁ ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0) +
       (if a₃ + k₂ ≡ b [ZMOD (n : ℤ)] then (1 : ℤ) else 0)) := by
  classical
  have hstep : ∀ a k : ℤ,
      ((DihedralGroup.sr ((r + a * d : ℤ) : ZMod n) : DihedralGroup n) *
          DihedralGroup.r ((k * d : ℤ) : ZMod n) =
        DihedralGroup.sr ((r + b * d : ℤ) : ZMod n)) ↔ a + k ≡ b [ZMOD (n : ℤ)] := fun a k ↦ by
    rw [sr_mul_r, ← Int.cast_add, show r + a * d + k * d = r + (a + k) * d by ring]
    exact sr_add_mul_eq_iff_modEq hd
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_add,
    Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, hstep]
  ring

private lemma levelSet_sq_sum_zpow_eq_pair {n : ℕ} [NeZero n] {d : ℤ}
    (hd : IsCoprime d (n : ℤ)) (I : Finset ℤ) {M k a : ℤ} (hk : k ≠ 0)
    (hsum_Icc : ∀ p ∈ I, ∀ q ∈ I, p + q ∈ Finset.Icc (-M) M)
    (ha_mem : a ∈ Finset.Icc (-M) M) (hna_mem : -a ∈ Finset.Icc (-M) M)
    (hcount : ∀ m ∈ Finset.Icc (-M) M,
      (∑ p ∈ I ×ˢ I, if p.1 + p.2 ≡ m [ZMOD (n : ℤ)] then (1 : ℤ) else 0) = k ↔
        m ≡ a [ZMOD (n : ℤ)] ∨ m ≡ -a [ZMOD (n : ℤ)])
    (hne : (DihedralGroup.r (d : ZMod n) : DihedralGroup n) ^ a ≠
      (DihedralGroup.r (d : ZMod n) : DihedralGroup n) ^ (-a)) :
    let x : DihedralGroup n := DihedralGroup.r (d : ZMod n)
    let B : MonoidAlgebra ℤ (DihedralGroup n) := ∑ i ∈ I, MonoidAlgebra.single (x ^ i) 1
    levelSet (B * B) k = MonoidAlgebra.single (x ^ a) 1 + MonoidAlgebra.single (x ^ (-a)) 1 := by
  intro x B
  rw [← simpleQuantity_pair hne]
  refine levelSet_eq_simpleQuantity (Set.ext fun g ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsum_coeff : ∀ m : ℤ, (B * B).coeff (x ^ m) =
      ∑ q ∈ I ×ˢ I, if q.1 + q.2 ≡ m [ZMOD (n : ℤ)] then (1 : ℤ) else 0 := fun m ↦ by
    dsimp only [B, x]
    rw [coeff_sq_sum_zpow]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [r_zpow_eq_iff_modEq hd]
  constructor
  · intro hcoeff
    have hpos : (B * B).coeff g ≠ 0 := by omega
    dsimp only [B] at hpos
    rw [coeff_sq_sum_zpow] at hpos
    have hex : ∃ p ∈ I ×ˢ I, x ^ (p.1 + p.2) = g := by
      by_contra hall
      push Not at hall
      exact hpos (Finset.sum_eq_zero fun p hp ↦ ite_eq_right (hall p hp))
    obtain ⟨p, hp, rfl⟩ := hex
    have hm := hsum_Icc p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    rw [hsum_coeff, hcount _ hm] at hcoeff
    rcases hcoeff with h1 | h1
    · exact Or.inl ((r_zpow_eq_iff_modEq hd _ _).mpr h1)
    · exact Or.inr ((r_zpow_eq_iff_modEq hd _ _).mpr h1)
  · rintro (rfl | rfl)
    · rw [hsum_coeff]; exact (hcount a ha_mem).mpr (Or.inl (Int.ModEq.refl _))
    · rw [hsum_coeff]; exact (hcount (-a) hna_mem).mpr (Or.inr (Int.ModEq.refl _))

private lemma sq_sum_modEq_iff_eq_count {I : Finset ℤ} {n B : ℕ} (hn : 2 * B < n)
    (hI : ∀ p ∈ I, ∀ q ∈ I, p + q ∈ Finset.Icc (-(B : ℤ)) B)
    {k a m : ℤ} (ha : a ∈ Finset.Icc (-(B : ℤ)) B) (hm : m ∈ Finset.Icc (-(B : ℤ)) B)
    (hcount : (∑ p ∈ I ×ˢ I, if p.1 + p.2 = m then (1 : ℤ) else 0) = k ↔ m = a ∨ m = -a) :
    (∑ p ∈ I ×ˢ I, if p.1 + p.2 ≡ m [ZMOD (n : ℤ)] then (1 : ℤ) else 0) = k ↔
      m ≡ a [ZMOD (n : ℤ)] ∨ m ≡ -a [ZMOD (n : ℤ)] := by
  have ha' := Finset.mem_Icc.mp ha
  have hm' := Finset.mem_Icc.mp hm
  have hcong : ∀ p ∈ I ×ˢ I,
      (if p.1 + p.2 ≡ m [ZMOD (n : ℤ)] then (1 : ℤ) else 0) =
        if p.1 + p.2 = m then (1 : ℤ) else 0 := fun p hp ↦ by
    have hs := Finset.mem_Icc.mp
      (hI p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2)
    simp only [modEq_iff_eq_of_natAbs_lt (show (p.1 + p.2 - m).natAbs < n by omega)]
  rw [Finset.sum_congr rfl hcong,
    modEq_iff_eq_of_natAbs_lt (show (m - a).natAbs < n by omega),
    modEq_iff_eq_of_natAbs_lt (show (m - -a).natAbs < n by omega)]
  exact hcount

private lemma three_smul_one_eq (n : ℕ) :
    (3 : ℤ) • (1 : MonoidAlgebra ℤ (DihedralGroup n)) =
      MonoidAlgebra.single 1 1 + MonoidAlgebra.single 1 1 + MonoidAlgebra.single 1 1 := by
  rw [MonoidAlgebra.one_def, show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]

private lemma not_isGRR_dihedralTripleSet_of_autOfAffine (n : ℕ) (r s t : ℤ)
    (b a aInv : ZMod n) (ha1 : a * aInv = 1) (ha2 : aInv * a = 1)
    (hne : DihedralGroup.r (a * 1) ≠ DihedralGroup.r (1 : ZMod n))
    (hstab_r : ∀ i : ZMod n, DihedralGroup.r i ∈ dihedralTripleSet n r s t ↔
      DihedralGroup.r (a * i) ∈ dihedralTripleSet n r s t)
    (hstab_sr : ∀ i : ZMod n, DihedralGroup.sr i ∈ dihedralTripleSet n r s t ↔
      DihedralGroup.sr (a * i + b) ∈ dihedralTripleSet n r s t) :
    ¬ (SimpleGraph.mulCayley (dihedralTripleSet n r s t)).IsGRR (DihedralGroup n) := by
  let α := DihedralGroup.autOfAffine n ⟨Multiplicative.ofAdd b, ⟨a, aInv, ha1, ha2⟩⟩
  refine SimpleGraph.not_isGRR_mulCayley_of_mulAut_ne_one (α := α) ?_ ?_
  · intro heq
    have h := congrArg (fun f : MulAut (DihedralGroup n) ↦ f (DihedralGroup.r 1)) heq
    dsimp only [α] at h
    rw [DihedralGroup.autOfAffine_r] at h
    exact hne h
  · intro g
    rcases g with i | i
    · dsimp only [α]; rw [DihedralGroup.autOfAffine_r]; exact hstab_r i
    · dsimp only [α]; rw [DihedralGroup.autOfAffine_sr]; exact hstab_sr i

/-! ### 5. Main GRR Theorems and Sharpness / Witness Results (Section 2) -/

private def setI₁ : Finset ℤ := {1, -1, 2, -2, 3, -3}

private lemma mem_Icc_six_of_mem_setI₁ {a b : ℤ} (ha : a ∈ setI₁) (hb : b ∈ setI₁) :
    a + b ∈ Finset.Icc (-6 : ℤ) 6 := by
  simp only [setI₁, Finset.mem_insert, Finset.mem_singleton] at ha hb
  simp only [Finset.mem_Icc]
  omega

private lemma setI₁_eq_count_four :
    ∀ m ∈ Finset.Icc (-6 : ℤ) 6,
      (∑ p ∈ setI₁ ×ˢ setI₁, if p.1 + p.2 = m then (1 : ℤ) else 0) = 4 ↔
        m = 1 ∨ m = -1 := by decide

private lemma setI₁_mod9_count_four :
    ∀ m ∈ Finset.Icc (-6 : ℤ) 6,
      (∑ p ∈ setI₁ ×ˢ setI₁, if p.1 + p.2 ≡ m [ZMOD 9] then (1 : ℤ) else 0) = 4 ↔
        m ≡ 1 [ZMOD 9] ∨ m ≡ -1 [ZMOD 9] := by decide

private lemma setI₁_mod11_count_four :
    ∀ m ∈ Finset.Icc (-6 : ℤ) 6,
      (∑ p ∈ setI₁ ×ˢ setI₁, if p.1 + p.2 ≡ m [ZMOD 11] then (1 : ℤ) else 0) = 4 ↔
        m ≡ 1 [ZMOD 11] ∨ m ≡ -1 [ZMOD 11] := by decide

private lemma setI₁_modEq_count_four {n : ℕ} (hn_odd : Odd n) (hn7 : 7 < n)
    {m : ℤ} (hm : m ∈ Finset.Icc (-6 : ℤ) 6) :
    (∑ p ∈ setI₁ ×ˢ setI₁, if p.1 + p.2 ≡ m [ZMOD (n : ℤ)] then (1 : ℤ) else 0) = 4 ↔
      m ≡ 1 [ZMOD (n : ℤ)] ∨ m ≡ -1 [ZMOD (n : ℤ)] := by
  have hcases : n = 9 ∨ n = 11 ∨ 13 ≤ n := by obtain ⟨k, rfl⟩ := hn_odd; omega
  rcases hcases with rfl | rfl | hn13
  · exact setI₁_mod9_count_four m hm
  · exact setI₁_mod11_count_four m hm
  · exact sq_sum_modEq_iff_eq_count (B := 6) (by omega)
      (fun _ ha _ hb ↦ mem_Icc_six_of_mem_setI₁ ha hb) (by decide) hm (setI₁_eq_count_four m hm)

/-- **Theorem 2.1**: for odd `n > 7` and integers `r, s, t` with pairwise
differences coprime to `n` satisfying `3 * r - 2 * s ≡ t [ZMOD n]`, the cubic Cayley graph
`SimpleGraph.mulCayley (dihedralTripleSet n r s t)` is a GRR of `DihedralGroup n`. -/
theorem isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul {n : ℕ}
    (hn_odd : Odd n) (hn7 : 7 < n) {r s t : ℤ}
    (hrs : (r - s).natAbs.Coprime n) (hrt : (r - t).natAbs.Coprime n)
    (hst : (s - t).natAbs.Coprime n) (hmod : 3 * r - 2 * s ≡ t [ZMOD (n : ℤ)]) :
    (SimpleGraph.mulCayley (dihedralTripleSet n r s t)).IsGRR (DihedralGroup n) := by
  have : NeZero n := ⟨by omega⟩
  have hrs_cop : IsCoprime (r - s) (n : ℤ) := isCoprime_iff_natAbs_coprime.mpr hrs
  have hrt_cop : IsCoprime (r - t) (n : ℤ) := isCoprime_iff_natAbs_coprime.mpr hrt
  have hst_cop : IsCoprime (s - t) (n : ℤ) := isCoprime_iff_natAbs_coprime.mpr hst
  set d : ℤ := r - s
  have ht_mod : t ≡ r + 2 * d [ZMOD (n : ℤ)] := by
    have h := hmod.symm
    have hring : 3 * r - 2 * s = r + 2 * d := by dsimp only [d]; ring
    rwa [hring] at h
  have hno_arith : ¬ (r + t ≡ 2 * s [ZMOD (n : ℤ)]) ∧
      ¬ (r + s ≡ 2 * t [ZMOD (n : ℤ)]) ∧ ¬ (s + t ≡ 2 * r [ZMOD (n : ℤ)]) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · apply not_modEq_zero_of_isCoprime_mul_of_nat_lt hrs_cop (k := 4) (by decide) (by omega)
      have h' := (h.symm.trans ((Int.ModEq.refl r).add ht_mod)).sub_right (2 * s)
      rw [sub_self, show r + (r + 2 * d) - 2 * s = 4 * d by dsimp only [d]; ring] at h'
      exact h'.symm
    · apply not_modEq_zero_of_isCoprime_mul_of_nat_lt hrs_cop (k := 5) (by decide) (by omega)
      have h' := (h.trans (ht_mod.mul_left 2)).sub_right (r + s)
      rw [sub_self, show 2 * (r + 2 * d) - (r + s) = 5 * d by dsimp only [d]; ring] at h'
      exact h'.symm
    · apply not_modEq_zero_of_isCoprime_mul_of_nat_lt hrs_cop (k := 1) (by decide) (by omega)
      have h' := (((Int.ModEq.refl s).add ht_mod).symm.trans h).sub_right (2 * r)
      rw [sub_self, show s + (r + 2 * d) - 2 * r = 1 * d by dsimp only [d]; ring] at h'
      exact h'
  refine isGRR_mulCayley_of_isTrivial_ofSet (inv_dihedralTripleSet n r s t) ?_
  refine isTrivial_ofSet_dihedralTripleSet_of_natAbs_coprime hn_odd hrs hrt hst ?_ hno_arith
  intro hC_basic
  set S := ofSet (dihedralTripleSet n r s t)
  have hn1 : n ≠ 1 := by omega
  have hrs_ne := sr_ne_of_coprime_sub hn1 hrs_cop
  have hrt_ne := sr_ne_of_coprime_sub hn1 hrt_cop
  have hst_ne := sr_ne_of_coprime_sub hn1 hst_cop
  have hC_basicSet : dihedralTripleSet n r s t ∈ S.basicSets :=
    simpleQuantity_mem_basicElements_iff.mp hC_basic
  let c : MonoidAlgebra ℤ (DihedralGroup n) :=
    MonoidAlgebra.single (DihedralGroup.sr (r : ZMod n)) 1 +
      MonoidAlgebra.single (DihedralGroup.sr (s : ZMod n)) 1 +
      MonoidAlgebra.single (DihedralGroup.sr (t : ZMod n)) 1
  have hc_mem : c ∈ S := by
    dsimp only [c]
    rw [← simpleQuantity_triple hrs_ne hrt_ne hst_ne, ← dihedralTripleSet_def]
    exact simpleQuantity_mem_ofSet _
  let x : DihedralGroup n := DihedralGroup.r (d : ZMod n)
  let B6 : MonoidAlgebra ℤ (DihedralGroup n) := ∑ i ∈ setI₁, MonoidAlgebra.single (x ^ i) 1
  have hc2 : c * c = (3 : ℤ) • (1 : MonoidAlgebra ℤ (DihedralGroup n)) + B6 := by
    have h1 := sr_mul_sr_eq_r_zpow (n := n) (d := d) (k := 1) (a := s) (b := r)
      (by dsimp only [d]; rw [one_mul])
    have hm1 := sr_mul_sr_eq_r_zpow (n := n) (d := d) (k := -1) (a := r) (b := s)
      (by rw [show s - r = -1 * d by dsimp only [d]; ring])
    have h2 := sr_mul_sr_eq_r_zpow (n := n) (d := d) (k := 2) (a := r) (b := t)
      (by simpa [add_sub_cancel_left] using ht_mod.sub_right r)
    have hm2 := sr_mul_sr_eq_r_zpow (n := n) (d := d) (k := -2) (a := t) (b := r)
      (by simpa [show r - (r + 2 * d) = -2 * d by ring] using (Int.ModEq.refl r).sub ht_mod)
    have h3 := sr_mul_sr_eq_r_zpow (n := n) (d := d) (k := 3) (a := s) (b := t)
      (by simpa [show r + 2 * d - s = 3 * d by dsimp only [d]; ring] using ht_mod.sub_right s)
    have hm3 := sr_mul_sr_eq_r_zpow (n := n) (d := d) (k := -3) (a := t) (b := s)
      (by simpa [show s - (r + 2 * d) = -3 * d by dsimp only [d]; ring] using
        (Int.ModEq.refl s).sub ht_mod)
    have hB6_expand : B6 =
        MonoidAlgebra.single (x ^ (1 : ℤ)) 1 + MonoidAlgebra.single (x ^ (-1 : ℤ)) 1 +
          MonoidAlgebra.single (x ^ (2 : ℤ)) 1 + MonoidAlgebra.single (x ^ (-2 : ℤ)) 1 +
          MonoidAlgebra.single (x ^ (3 : ℤ)) 1 + MonoidAlgebra.single (x ^ (-3 : ℤ)) 1 := by
      dsimp only [B6, setI₁]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      abel
    dsimp only [c]
    simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_one, sr_mul_self,
      h1, hm1, h2, hm2, h3, hm3, hB6_expand, three_smul_one_eq]
    abel
  have hB6_mem : B6 ∈ S := by
    have heq : B6 = c * c - (3 : ℤ) • (1 : MonoidAlgebra ℤ (DihedralGroup n)) := by
      rw [hc2, add_sub_cancel_left]
    exact heq ▸ S.sub_mem (S.mul_mem hc_mem hc_mem) (S.zsmul_mem S.one_mem 3)
  have hx_ne_inv : x ^ (1 : ℤ) ≠ x ^ (-1 : ℤ) :=
    r_zpow_ne_neg_of_lt hrs_cop (by decide) (by omega)
  have hlevel : levelSet (B6 * B6) 4 =
      MonoidAlgebra.single (x ^ (1 : ℤ)) 1 + MonoidAlgebra.single (x ^ (-1 : ℤ)) 1 :=
    levelSet_sq_sum_zpow_eq_pair hrs_cop setI₁ (M := 6) (k := 4) (a := 1) (by decide)
      (fun _ ha _ hb ↦ mem_Icc_six_of_mem_setI₁ ha hb) (by decide) (by decide)
      (fun _ hm ↦ setI₁_modEq_count_four hn_odd hn7 hm) hx_ne_inv
  have hpair_mem : MonoidAlgebra.single (x ^ (1 : ℤ)) 1 +
      MonoidAlgebra.single (x ^ (-1 : ℤ)) 1 ∈ S :=
    hlevel ▸ S.levelSet_mem (S.mul_mem hB6_mem hB6_mem) 4
  have hsr_r : DihedralGroup.sr (r : ZMod n) =
      DihedralGroup.sr ((r + 0 * d : ℤ) : ZMod n) := by simp
  have hsr_s : DihedralGroup.sr (s : ZMod n) =
      DihedralGroup.sr ((r + (-1) * d : ℤ) : ZMod n) := by
    rw [show r + (-1) * d = s by dsimp only [d]; ring]
  have hsr_t : DihedralGroup.sr (t : ZMod n) =
      DihedralGroup.sr ((r + 2 * d : ℤ) : ZMod n) := sr_eq_sr_of_modEq ht_mod
  have hc_rep : c =
      MonoidAlgebra.single (DihedralGroup.sr ((r + 0 * d : ℤ) : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.sr ((r + (-1) * d : ℤ) : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.sr ((r + 2 * d : ℤ) : ZMod n)) 1 := by
    dsimp only [c]; rw [hsr_r, hsr_s, hsr_t]
  rcases S.mem_basicElements_or_isolated_of_pair hx_ne_inv hpair_mem with
    hpair_basic | ⟨hx_iso, _⟩
  · have hp_mem : c * (MonoidAlgebra.single (DihedralGroup.r ((1 * d : ℤ) : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.r (((-1) * d : ℤ) : ZMod n)) 1) ∈ S := by
      have hsub : MonoidAlgebra.single (x ^ (1 : ℤ)) 1 +
          MonoidAlgebra.single (x ^ (-1 : ℤ)) 1 ∈ S := S.basicElements_subset hpair_basic
      rw [show x ^ (1 : ℤ) = DihedralGroup.r ((1 * d : ℤ) : ZMod n) from r_int_zpow d 1,
        show x ^ (-1 : ℤ) = DihedralGroup.r (((-1) * d : ℤ) : ZMod n) from r_int_zpow d (-1)]
        at hsub
      exact S.mul_mem hc_mem hsub
    have hconst := mem_iff_const_on_basicSets.mp hp_mem _ hC_basicSet
      (DihedralGroup.sr ((r + 0 * d : ℤ) : ZMod n)) (by rw [← hsr_r]; simp)
      (DihedralGroup.sr ((r + 2 * d : ℤ) : ZMod n)) (by rw [← hsr_t]; simp)
    rw [hc_rep, coeff_triple_sr_add_mul_pair_r hrs_cop,
      coeff_triple_sr_add_mul_pair_r hrs_cop] at hconst
    simp (discharger := decide) only [ite_modEq_of_lt (n := n) 8 (by omega)] at hconst
    norm_num at hconst
  · have hx3_iso : S.IsIsolated (DihedralGroup.r ((3 * d : ℤ) : ZMod n)) :=
      r_int_zpow d 3 ▸ (zpow_one x ▸ hx_iso).zpow 3
    have hp_mem : c * MonoidAlgebra.single (DihedralGroup.r ((3 * d : ℤ) : ZMod n)) 1 ∈ S :=
      S.mul_mem hc_mem (isIsolated_iff_single_mem.mp hx3_iso)
    have hconst := mem_iff_const_on_basicSets.mp hp_mem _ hC_basicSet
      (DihedralGroup.sr ((r + (-1) * d : ℤ) : ZMod n)) (by rw [← hsr_s]; simp)
      (DihedralGroup.sr ((r + 2 * d : ℤ) : ZMod n)) (by rw [← hsr_t]; simp)
    rw [hc_rep, coeff_triple_sr_add_mul_single_r hrs_cop,
      coeff_triple_sr_add_mul_single_r hrs_cop] at hconst
    simp (discharger := decide) only [ite_modEq_of_lt (n := n) 8 (by omega)] at hconst
    norm_num at hconst

/-- Sharp `n = 7` counterexample to the original `n > 5` wording of Theorem 2.1:
at `n = 7` and `(r, s, t) = (2, 3, 0)` (`3 * 2 - 2 * 3 = 0`), the affine automorphism
`sr i ↦ sr (2 * i + 3)` stabilizes `{sr 2, sr 3, sr 0}` and fixes `1`. -/
theorem not_isGRR_mulCayley_dihedralTripleSet_seven_two_three_zero :
    ¬ (SimpleGraph.mulCayley (dihedralTripleSet 7 2 3 0)).IsGRR (DihedralGroup 7) :=
  not_isGRR_dihedralTripleSet_of_autOfAffine 7 2 3 0 3 2 4 (by decide) (by decide) (by decide)
    (fun i ↦ by simp only [mem_dihedralTripleSet_iff]; revert i; decide)
    (fun i ↦ by simp only [mem_dihedralTripleSet_iff]; revert i; decide)

private lemma minFac_eq_of_le_dvd {n p : ℕ} (hn1 : n ≠ 1) (hp : 2 ≤ p) (hdvd : p ∣ n)
    (hmin : ∀ k ≤ p, 2 ≤ k → k ∣ n → k = p) : n.minFac = p :=
  hmin n.minFac (Nat.minFac_le_of_dvd hp hdvd) (Nat.minFac_prime hn1).two_le (Nat.minFac_dvd n)

private lemma minFac_eleven : (11 : ℕ).minFac = 11 :=
  minFac_eq_of_le_dvd (by decide) (by decide) (by decide) (by decide)

private lemma minFac_fortyNine : (49 : ℕ).minFac = 7 :=
  minFac_eq_of_le_dvd (by decide) (by decide) (by decide) (by decide)

private lemma odd_minFac_gt_five_info {n : ℕ} (hn_min : 5 < n.minFac) :
    2 ≤ n ∧ 7 ≤ n.minFac := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn_min
  have hn1 : n ≠ 1 := by rintro rfl; simp at hn_min
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  have hp_ne6 : n.minFac ≠ 6 := by intro h6; rw [h6] at hp; exact absurd hp (by decide)
  exact ⟨by omega, by omega⟩

private lemma natAbs_sub_coprime_of_lt_minFac {n : ℕ} {a b : ℤ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a < n.minFac) (hb : b < n.minFac) (hab : a ≠ b) :
    (a - b).natAbs.Coprime n := by
  set k : ℕ := (a - b).natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr (sub_ne_zero.mpr hab)
  have hk_lt : k < n.minFac := by omega
  by_contra hnot
  set g : ℕ := k.gcd n
  have hg1 : g ≠ 1 := hnot
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hk_pos
  have hg_min_dvd : g.minFac ∣ n := Nat.dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right k n)
  have hg_min_prime : g.minFac.Prime := Nat.minFac_prime hg1
  have hmin_le : n.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hg_min_prime.two_le hg_min_dvd
  have hle_k : g ≤ k := Nat.le_of_dvd hk_pos (Nat.gcd_dvd_left k n)
  have hmin_le_g : g.minFac ≤ g := Nat.minFac_le hg_pos
  omega

/-- **Corollary 2.1.1**: for odd `n` whose smallest prime factor satisfies
`5 < n.minFac` and `n ≠ 7`, and pairwise distinct `0 ≤ r, s, t < n.minFac` satisfying
`3 * r - 2 * s ≡ t [ZMOD n]`, `SimpleGraph.mulCayley (dihedralTripleSet n r s t)` is a GRR of
`DihedralGroup n`. -/
theorem isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_sub_two_mul {n : ℕ}
    (hn_odd : Odd n) (hn_min : 5 < n.minFac) (hn7 : n ≠ 7) {r s t : ℤ}
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hrp : r < n.minFac) (hsp : s < n.minFac) (htp : t < n.minFac)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (hmod : 3 * r - 2 * s ≡ t [ZMOD (n : ℤ)]) :
    (SimpleGraph.mulCayley (dihedralTripleSet n r s t)).IsGRR (DihedralGroup n) := by
  obtain ⟨hn2, hmin7⟩ := odd_minFac_gt_five_info hn_min
  have hle_n : n.minFac ≤ n := Nat.minFac_le (by omega)
  exact isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul hn_odd (by omega)
    (natAbs_sub_coprime_of_lt_minFac hr0 hs0 hrp hsp hrs)
    (natAbs_sub_coprime_of_lt_minFac hr0 ht0 hrp htp hrt)
    (natAbs_sub_coprime_of_lt_minFac hs0 ht0 hsp htp hst) hmod

/-- Positive cubic GRR witness at `n = 11` with `(r, s, t) = (3, 4, 1)` from Corollary 2.1.1. -/
theorem isGRR_mulCayley_dihedralTripleSet_eleven_three_four_one :
    (SimpleGraph.mulCayley (dihedralTripleSet 11 3 4 1)).IsGRR (DihedralGroup 11) :=
  isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_sub_two_mul (n := 11)
    (by decide) (by rw [minFac_eleven]; decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [minFac_eleven]; decide) (by rw [minFac_eleven]; decide)
    (by rw [minFac_eleven]; decide) (by decide) (by decide) (by decide) (by decide)

/-- Positive composite-order cubic GRR witness at `n = 49` with `(r, s, t) = (3, 4, 1)` from
Corollary 2.1.1. -/
theorem isGRR_mulCayley_dihedralTripleSet_fortyNine_three_four_one :
    (SimpleGraph.mulCayley (dihedralTripleSet 49 3 4 1)).IsGRR (DihedralGroup 49) :=
  isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_sub_two_mul (n := 49)
    (by decide) (by rw [minFac_fortyNine]; decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [minFac_fortyNine]; decide) (by rw [minFac_fortyNine]; decide)
    (by rw [minFac_fortyNine]; decide) (by decide) (by decide) (by decide) (by decide)

private def setI₂ : Finset ℤ := {1, -1, 3, -3, 4, -4}

private lemma mem_Icc_eight_of_mem_setI₂ {a b : ℤ} (ha : a ∈ setI₂) (hb : b ∈ setI₂) :
    a + b ∈ Finset.Icc (-8 : ℤ) 8 := by
  simp only [setI₂, Finset.mem_insert, Finset.mem_singleton] at ha hb
  simp only [Finset.mem_Icc]
  omega

private lemma setI₂_mod11_count_four :
    ∀ m ∈ Finset.Icc (-8 : ℤ) 8,
      (∑ p ∈ setI₂ ×ˢ setI₂, if p.1 + p.2 ≡ m [ZMOD 11] then (1 : ℤ) else 0) = 4 ↔
        m ≡ 4 [ZMOD 11] ∨ m ≡ -4 [ZMOD 11] := by decide

private lemma setI₂_eq_count_three :
    ∀ m ∈ Finset.Icc (-8 : ℤ) 8,
      (∑ p ∈ setI₂ ×ˢ setI₂, if p.1 + p.2 = m then (1 : ℤ) else 0) = 3 ↔
        m = 2 ∨ m = -2 := by decide

/-- **Theorem 2.2 (`Paper1.tex:503–505`)**: for odd `n > 5` with `n ≠ 7` and `n ≠ 13`, and
integers `r, s, t` with pairwise differences coprime to `n` satisfying
`3 * r + s ≡ 4 * t [ZMOD n]`, `SimpleGraph.mulCayley (dihedralTripleSet n r s t)` is a GRR of
`DihedralGroup n`. -/
theorem isGRR_mulCayley_dihedralTripleSet_of_three_mul_add_eq_four_mul {n : ℕ}
    (hn_odd : Odd n) (hn5 : 5 < n) (hn7 : n ≠ 7) (hn13 : n ≠ 13) {r s t : ℤ}
    (hrs : (r - s).natAbs.Coprime n) (hrt : (r - t).natAbs.Coprime n)
    (hst : (s - t).natAbs.Coprime n) (hmod : 3 * r + s ≡ 4 * t [ZMOD (n : ℤ)]) :
    (SimpleGraph.mulCayley (dihedralTripleSet n r s t)).IsGRR (DihedralGroup n) := by
  have : NeZero n := ⟨by omega⟩
  have hrs_cop : IsCoprime (r - s) (n : ℤ) := isCoprime_iff_natAbs_coprime.mpr hrs
  have hrt_cop : IsCoprime (r - t) (n : ℤ) := isCoprime_iff_natAbs_coprime.mpr hrt
  have hst_cop : IsCoprime (s - t) (n : ℤ) := isCoprime_iff_natAbs_coprime.mpr hst
  set u : ℤ := t - r
  have hu_cop : IsCoprime u (n : ℤ) := by
    have heq : u = -(r - t) := by dsimp only [u]; ring
    exact heq ▸ hrt_cop.neg_left
  have h2cop : IsCoprime (2 : ℤ) (n : ℤ) := isCoprime_two_of_odd hn_odd
  have hs_mod : s ≡ r + 4 * u [ZMOD (n : ℤ)] := by
    simpa [show 3 * r + s - 3 * r = s by ring,
      show 4 * t - 3 * r = r + 4 * u by dsimp only [u]; ring] using hmod.sub_right (3 * r)
  have hst_3u : s - t ≡ 3 * u [ZMOD (n : ℤ)] := by
    simpa [show r + 4 * u - t = 3 * u by dsimp only [u]; ring] using hs_mod.sub_right t
  have h3cop : IsCoprime (3 : ℤ) (n : ℤ) := isCoprime_of_dvd_modEq hst_cop hst_3u
  have hn_not3 : ¬ (3 ∣ n) := by
    intro ⟨q, hq⟩
    rcases h3cop with ⟨a, b, hab⟩
    have h3dvd : (3 : ℤ) ∣ 1 := ⟨a + b * (q : ℤ), by
      have hn3 : (n : ℤ) = 3 * (q : ℤ) := by exact_mod_cast hq
      rw [← hab, hn3]; ring⟩
    omega
  have hn_cases : n = 11 ∨ 17 ≤ n := by
    obtain ⟨k, rfl⟩ := hn_odd
    have hne9 : 2 * k + 1 ≠ 9 := fun h ↦ hn_not3 ⟨3, by omega⟩
    have hne15 : 2 * k + 1 ≠ 15 := fun h ↦ hn_not3 ⟨5, by omega⟩
    omega
  have hn9 : 9 ≤ n := by omega
  have hno_arith : ¬ (r + t ≡ 2 * s [ZMOD (n : ℤ)]) ∧
      ¬ (r + s ≡ 2 * t [ZMOD (n : ℤ)]) ∧ ¬ (s + t ≡ 2 * r [ZMOD (n : ℤ)]) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · apply not_modEq_zero_of_isCoprime_mul_of_nat_lt hu_cop (k := 7) (by decide) (by omega)
      have h' := (h.trans (hs_mod.mul_left 2)).sub_right (r + t)
      rw [sub_self, show 2 * (r + 4 * u) - (r + t) = 7 * u by dsimp only [u]; ring] at h'
      exact h'.symm
    · apply not_modEq_zero_of_isCoprime_mul_of_nat_lt hu_cop (k := 2) (by decide) (by omega)
      have h' := (((Int.ModEq.refl r).add hs_mod).symm.trans h).sub_right (2 * t)
      rw [sub_self, show r + (r + 4 * u) - 2 * t = 2 * u by dsimp only [u]; ring] at h'
      exact h'
    · apply not_modEq_zero_of_isCoprime_mul_of_nat_lt hu_cop (k := 5) (by decide) (by omega)
      have h' := ((hs_mod.add (Int.ModEq.refl t)).symm.trans h).sub_right (2 * r)
      rw [sub_self, show r + 4 * u + t - 2 * r = 5 * u by dsimp only [u]; ring] at h'
      exact h'
  refine isGRR_mulCayley_of_isTrivial_ofSet (inv_dihedralTripleSet n r s t) ?_
  refine isTrivial_ofSet_dihedralTripleSet_of_natAbs_coprime hn_odd hrs hrt hst ?_ hno_arith
  intro hC_basic
  set S := ofSet (dihedralTripleSet n r s t)
  have hn1 : n ≠ 1 := by omega
  have hrs_ne := sr_ne_of_coprime_sub hn1 hrs_cop
  have hrt_ne := sr_ne_of_coprime_sub hn1 hrt_cop
  have hst_ne := sr_ne_of_coprime_sub hn1 hst_cop
  have hC_basicSet : dihedralTripleSet n r s t ∈ S.basicSets :=
    simpleQuantity_mem_basicElements_iff.mp hC_basic
  let c : MonoidAlgebra ℤ (DihedralGroup n) :=
    MonoidAlgebra.single (DihedralGroup.sr (r : ZMod n)) 1 +
      MonoidAlgebra.single (DihedralGroup.sr (s : ZMod n)) 1 +
      MonoidAlgebra.single (DihedralGroup.sr (t : ZMod n)) 1
  have hc_mem : c ∈ S := by
    dsimp only [c]
    rw [← simpleQuantity_triple hrs_ne hrt_ne hst_ne, ← dihedralTripleSet_def]
    exact simpleQuantity_mem_ofSet _
  let x : DihedralGroup n := DihedralGroup.r (u : ZMod n)
  let B6 : MonoidAlgebra ℤ (DihedralGroup n) := ∑ i ∈ setI₂, MonoidAlgebra.single (x ^ i) 1
  have hc2 : c * c = (3 : ℤ) • (1 : MonoidAlgebra ℤ (DihedralGroup n)) + B6 := by
    have h1 := sr_mul_sr_eq_r_zpow (n := n) (d := u) (k := 1) (a := r) (b := t)
      (by dsimp only [u]; rw [one_mul])
    have hm1 := sr_mul_sr_eq_r_zpow (n := n) (d := u) (k := -1) (a := t) (b := r)
      (by rw [show r - t = -1 * u by dsimp only [u]; ring])
    have h3 := sr_mul_sr_eq_r_zpow (n := n) (d := u) (k := 3) (a := t) (b := s)
      (by simpa [show r + 4 * u - t = 3 * u by dsimp only [u]; ring] using hs_mod.sub_right t)
    have hm3 := sr_mul_sr_eq_r_zpow (n := n) (d := u) (k := -3) (a := s) (b := t)
      (by simpa [show t - (r + 4 * u) = -3 * u by dsimp only [u]; ring] using
        (Int.ModEq.refl t).sub hs_mod)
    have h4 := sr_mul_sr_eq_r_zpow (n := n) (d := u) (k := 4) (a := r) (b := s)
      (by simpa [add_sub_cancel_left] using hs_mod.sub_right r)
    have hm4 := sr_mul_sr_eq_r_zpow (n := n) (d := u) (k := -4) (a := s) (b := r)
      (by simpa [show r - (r + 4 * u) = -4 * u by ring] using (Int.ModEq.refl r).sub hs_mod)
    have hB6_expand : B6 =
        MonoidAlgebra.single (x ^ (1 : ℤ)) 1 + MonoidAlgebra.single (x ^ (-1 : ℤ)) 1 +
          MonoidAlgebra.single (x ^ (3 : ℤ)) 1 + MonoidAlgebra.single (x ^ (-3 : ℤ)) 1 +
          MonoidAlgebra.single (x ^ (4 : ℤ)) 1 + MonoidAlgebra.single (x ^ (-4 : ℤ)) 1 := by
      dsimp only [B6, setI₂]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      abel
    dsimp only [c]
    simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_one, sr_mul_self,
      h1, hm1, h3, hm3, h4, hm4, hB6_expand, three_smul_one_eq]
    abel
  have hB6_mem : B6 ∈ S := by
    have heq : B6 = c * c - (3 : ℤ) • (1 : MonoidAlgebra ℤ (DihedralGroup n)) := by
      rw [hc2, add_sub_cancel_left]
    exact heq ▸ S.sub_mem (S.mul_mem hc_mem hc_mem) (S.zsmul_mem S.one_mem 3)
  have hsr_r : DihedralGroup.sr (r : ZMod n) =
      DihedralGroup.sr ((r + 0 * u : ℤ) : ZMod n) := by simp
  have hsr_s : DihedralGroup.sr (s : ZMod n) =
      DihedralGroup.sr ((r + 4 * u : ℤ) : ZMod n) := sr_eq_sr_of_modEq hs_mod
  have hsr_t : DihedralGroup.sr (t : ZMod n) =
      DihedralGroup.sr ((r + 1 * u : ℤ) : ZMod n) := by
    rw [show r + 1 * u = t by dsimp only [u]; ring]
  have hc_rep : c =
      MonoidAlgebra.single (DihedralGroup.sr ((r + 0 * u : ℤ) : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.sr ((r + 4 * u : ℤ) : ZMod n)) 1 +
        MonoidAlgebra.single (DihedralGroup.sr ((r + 1 * u : ℤ) : ZMod n)) 1 := by
    dsimp only [c]; rw [hsr_r, hsr_s, hsr_t]
  rcases hn_cases with rfl | hn17
  · have hx4_ne : x ^ (4 : ℤ) ≠ x ^ (-4 : ℤ) :=
      r_zpow_ne_neg_of_lt hu_cop (by decide) (by decide)
    have hlevel : levelSet (B6 * B6) 4 =
        MonoidAlgebra.single (x ^ (4 : ℤ)) 1 + MonoidAlgebra.single (x ^ (-4 : ℤ)) 1 :=
      levelSet_sq_sum_zpow_eq_pair hu_cop setI₂ (M := 8) (k := 4) (a := 4) (by decide)
        (fun _ ha _ hb ↦ mem_Icc_eight_of_mem_setI₂ ha hb) (by decide) (by decide)
        setI₂_mod11_count_four hx4_ne
    have hpair_mem : MonoidAlgebra.single (x ^ (4 : ℤ)) 1 +
        MonoidAlgebra.single (x ^ (-4 : ℤ)) 1 ∈ S :=
      hlevel ▸ S.levelSet_mem (S.mul_mem hB6_mem hB6_mem) 4
    rcases S.mem_basicElements_or_isolated_of_pair hx4_ne hpair_mem with
      hpair_basic | ⟨hx4_iso, _⟩
    · have hp_mem : c * (MonoidAlgebra.single (DihedralGroup.r ((4 * u : ℤ) : ZMod 11)) 1 +
          MonoidAlgebra.single (DihedralGroup.r (((-4) * u : ℤ) : ZMod 11)) 1) ∈ S := by
        have hsub : MonoidAlgebra.single (x ^ (4 : ℤ)) 1 +
            MonoidAlgebra.single (x ^ (-4 : ℤ)) 1 ∈ S := S.basicElements_subset hpair_basic
        rw [show x ^ (4 : ℤ) = DihedralGroup.r ((4 * u : ℤ) : ZMod 11) from r_int_zpow u 4,
          show x ^ (-4 : ℤ) = DihedralGroup.r (((-4) * u : ℤ) : ZMod 11) from
            r_int_zpow u (-4)] at hsub
        exact S.mul_mem hc_mem hsub
      have hconst := mem_iff_const_on_basicSets.mp hp_mem _ hC_basicSet
        (DihedralGroup.sr ((r + 4 * u : ℤ) : ZMod 11)) (by rw [← hsr_s]; simp)
        (DihedralGroup.sr ((r + 1 * u : ℤ) : ZMod 11)) (by rw [← hsr_t]; simp)
      rw [hc_rep, coeff_triple_sr_add_mul_pair_r hu_cop,
        coeff_triple_sr_add_mul_pair_r hu_cop] at hconst
      revert hconst; decide
    · have hx4_iso' : S.IsIsolated (DihedralGroup.r ((4 * u : ℤ) : ZMod 11)) :=
        r_int_zpow u 4 ▸ hx4_iso
      have hp_mem : c * MonoidAlgebra.single (DihedralGroup.r ((4 * u : ℤ) : ZMod 11)) 1 ∈ S :=
        S.mul_mem hc_mem (isIsolated_iff_single_mem.mp hx4_iso')
      have hconst := mem_iff_const_on_basicSets.mp hp_mem _ hC_basicSet
        (DihedralGroup.sr ((r + 4 * u : ℤ) : ZMod 11)) (by rw [← hsr_s]; simp)
        (DihedralGroup.sr ((r + 1 * u : ℤ) : ZMod 11)) (by rw [← hsr_t]; simp)
      rw [hc_rep, coeff_triple_sr_add_mul_single_r hu_cop,
        coeff_triple_sr_add_mul_single_r hu_cop] at hconst
      revert hconst; decide
  · have hx2_ne : x ^ (2 : ℤ) ≠ x ^ (-2 : ℤ) :=
      r_zpow_ne_neg_of_lt hu_cop (by decide) (by omega)
    have hlevel : levelSet (B6 * B6) 3 =
        MonoidAlgebra.single (x ^ (2 : ℤ)) 1 + MonoidAlgebra.single (x ^ (-2 : ℤ)) 1 :=
      levelSet_sq_sum_zpow_eq_pair hu_cop setI₂ (M := 8) (k := 3) (a := 2) (by decide)
        (fun _ ha _ hb ↦ mem_Icc_eight_of_mem_setI₂ ha hb) (by decide) (by decide)
        (fun m hm ↦ sq_sum_modEq_iff_eq_count (B := 8) (by omega)
          (fun _ ha _ hb ↦ mem_Icc_eight_of_mem_setI₂ ha hb) (by decide) hm
          (setI₂_eq_count_three m hm))
        hx2_ne
    have hpair_mem : MonoidAlgebra.single (x ^ (2 : ℤ)) 1 +
        MonoidAlgebra.single (x ^ (-2 : ℤ)) 1 ∈ S :=
      hlevel ▸ S.levelSet_mem (S.mul_mem hB6_mem hB6_mem) 3
    rcases S.mem_basicElements_or_isolated_of_pair hx2_ne hpair_mem with
      hpair2_basic | ⟨hx2_iso, _⟩
    · have hpair1_basic : MonoidAlgebra.single (x ^ (1 : ℤ)) 1 +
          MonoidAlgebra.single (x ^ (-1 : ℤ)) 1 ∈ S.basicElements := by
        have hpow_mem : MonoidAlgebra.single ((DihedralGroup.r (1 : ZMod n) : DihedralGroup n) ^
              (2 * u)) 1 +
            MonoidAlgebra.single ((DihedralGroup.r (1 : ZMod n) : DihedralGroup n) ^
              ((-2) * u)) 1 ∈ S.basicElements := by
          simpa only [x, ← r_one_zpow, ← zpow_mul, mul_comm] using hpair2_basic
        have hdiff4u : IsCoprime (2 * u - (-2) * u) (n : ℤ) := by
          rw [show 2 * u - (-2) * u = 4 * u by ring]
          exact (h2cop.mul_left h2cop).mul_left hu_cop
        have hres := pair_pow_mem_basicElements_of_coprime (n := n)
          (γ := DihedralGroup.r (1 : ZMod n)) DihedralGroup.orderOf_r_one hn_odd hdiff4u
          hpow_mem hu_cop
        simpa only [x, ← r_one_zpow, ← zpow_mul, mul_one, mul_neg_one] using hres
      have hp_mem : c * (MonoidAlgebra.single (DihedralGroup.r ((1 * u : ℤ) : ZMod n)) 1 +
            MonoidAlgebra.single (DihedralGroup.r (((-1) * u : ℤ) : ZMod n)) 1) ∈ S := by
        have hsub : MonoidAlgebra.single (x ^ (1 : ℤ)) 1 +
            MonoidAlgebra.single (x ^ (-1 : ℤ)) 1 ∈ S := S.basicElements_subset hpair1_basic
        rw [show x ^ (1 : ℤ) = DihedralGroup.r ((1 * u : ℤ) : ZMod n) from r_int_zpow u 1,
          show x ^ (-1 : ℤ) = DihedralGroup.r (((-1) * u : ℤ) : ZMod n) from
            r_int_zpow u (-1)] at hsub
        exact S.mul_mem hc_mem hsub
      have hconst := mem_iff_const_on_basicSets.mp hp_mem _ hC_basicSet
        (DihedralGroup.sr ((r + 0 * u : ℤ) : ZMod n)) (by rw [← hsr_r]; simp)
        (DihedralGroup.sr ((r + 4 * u : ℤ) : ZMod n)) (by rw [← hsr_s]; simp)
      rw [hc_rep, coeff_triple_sr_add_mul_pair_r hu_cop,
        coeff_triple_sr_add_mul_pair_r hu_cop] at hconst
      simp (discharger := decide) only [ite_modEq_of_lt (n := n) 17 hn17] at hconst
      norm_num at hconst
    · have hx_iso : S.IsIsolated (DihedralGroup.r ((1 * u : ℤ) : ZMod n)) := by
        rcases h2cop with ⟨a, b, hab⟩
        have hpow_eq : (x ^ (2 : ℤ)) ^ a = DihedralGroup.r ((1 * u : ℤ) : ZMod n) := by
          dsimp only [x]
          rw [← zpow_mul, one_mul]
          conv_rhs => rw [← zpow_one (DihedralGroup.r (u : ZMod n))]
          exact (r_zpow_eq_iff_modEq hu_cop (2 * a) 1).mpr
            (Int.modEq_iff_dvd.mpr ⟨b, by rw [← hab]; ring⟩)
        exact hpow_eq ▸ hx2_iso.zpow a
      have hp_mem : c * MonoidAlgebra.single (DihedralGroup.r ((1 * u : ℤ) : ZMod n)) 1 ∈ S :=
        S.mul_mem hc_mem (isIsolated_iff_single_mem.mp hx_iso)
      have hconst := mem_iff_const_on_basicSets.mp hp_mem _ hC_basicSet
        (DihedralGroup.sr ((r + 1 * u : ℤ) : ZMod n)) (by rw [← hsr_t]; simp)
        (DihedralGroup.sr ((r + 0 * u : ℤ) : ZMod n)) (by rw [← hsr_r]; simp)
      rw [hc_rep, coeff_triple_sr_add_mul_single_r hu_cop,
        coeff_triple_sr_add_mul_single_r hu_cop] at hconst
      simp (discharger := decide) only [ite_modEq_of_lt (n := n) 17 hn17] at hconst
      norm_num at hconst

/-- Sharp `n = 7` counterexample to the original `n > 5` wording of Theorem 2.2:
at `n = 7` and `(r, s, t) = (1, 4, 0)` (`3 * 1 + 4 = 7 ≡ 4 * 0 (mod 7)`), the affine
automorphism `sr i ↦ sr (-i + 1)` stabilizes `{sr 1, sr 4, sr 0}` and fixes `1`. -/
theorem not_isGRR_mulCayley_dihedralTripleSet_seven_one_four_zero :
    ¬ (SimpleGraph.mulCayley (dihedralTripleSet 7 1 4 0)).IsGRR (DihedralGroup 7) :=
  not_isGRR_dihedralTripleSet_of_autOfAffine 7 1 4 0 1 (-1) (-1) (by decide) (by decide)
    (by decide)
    (fun i ↦ by simp only [mem_dihedralTripleSet_iff]; revert i; decide)
    (fun i ↦ by simp only [mem_dihedralTripleSet_iff]; revert i; decide)

/-- Sharp `n = 13` counterexample to the original `n > 5` wording of Theorem 2.2:
at `n = 13` and `(r, s, t) = (0, 4, 1)` (`3 * 0 + 4 = 4 = 4 * 1`), the affine automorphism
`sr i ↦ sr (3 * i + 1)` stabilizes `{sr 0, sr 4, sr 1}` and fixes `1`. -/
theorem not_isGRR_mulCayley_dihedralTripleSet_thirteen_zero_four_one :
    ¬ (SimpleGraph.mulCayley (dihedralTripleSet 13 0 4 1)).IsGRR (DihedralGroup 13) :=
  not_isGRR_dihedralTripleSet_of_autOfAffine 13 0 4 1 1 3 9 (by decide) (by decide) (by decide)
    (fun i ↦ by simp only [mem_dihedralTripleSet_iff]; revert i; decide)
    (fun i ↦ by simp only [mem_dihedralTripleSet_iff]; revert i; decide)

/-- **Corollary 2.2.1**: for odd `n` whose smallest prime factor satisfies
`5 < n.minFac` with `n ≠ 7` and `n ≠ 13`, and pairwise distinct `0 ≤ r, s, t < n.minFac`
satisfying `3 * r + s ≡ 4 * t [ZMOD n]`, `SimpleGraph.mulCayley (dihedralTripleSet n r s t)` is a
GRR of `DihedralGroup n`. -/
theorem isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_add_eq_four_mul {n : ℕ}
    (hn_odd : Odd n) (hn_min : 5 < n.minFac) (hn7 : n ≠ 7) (hn13 : n ≠ 13) {r s t : ℤ}
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hrp : r < n.minFac) (hsp : s < n.minFac) (htp : t < n.minFac)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (hmod : 3 * r + s ≡ 4 * t [ZMOD (n : ℤ)]) :
    (SimpleGraph.mulCayley (dihedralTripleSet n r s t)).IsGRR (DihedralGroup n) := by
  obtain ⟨hn2, hmin7⟩ := odd_minFac_gt_five_info hn_min
  have hle_n : n.minFac ≤ n := Nat.minFac_le (by omega)
  exact isGRR_mulCayley_dihedralTripleSet_of_three_mul_add_eq_four_mul hn_odd (by omega) hn7 hn13
    (natAbs_sub_coprime_of_lt_minFac hr0 hs0 hrp hsp hrs)
    (natAbs_sub_coprime_of_lt_minFac hr0 ht0 hrp htp hrt)
    (natAbs_sub_coprime_of_lt_minFac hs0 ht0 hsp htp hst) hmod

/-- Positive cubic GRR witness at `n = 11` with `(r, s, t) = (1, 5, 2)` from Corollary 2.2.1. -/
theorem isGRR_mulCayley_dihedralTripleSet_eleven_one_five_two :
    (SimpleGraph.mulCayley (dihedralTripleSet 11 1 5 2)).IsGRR (DihedralGroup 11) :=
  isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_add_eq_four_mul (n := 11)
    (by decide) (by rw [minFac_eleven]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by rw [minFac_eleven]; decide) (by rw [minFac_eleven]; decide)
    (by rw [minFac_eleven]; decide) (by decide) (by decide) (by decide) (by decide)

/-- Positive composite-order cubic GRR witness at `n = 49` with `(r, s, t) = (1, 5, 2)` from
Corollary 2.2.1. -/
theorem isGRR_mulCayley_dihedralTripleSet_fortyNine_one_five_two :
    (SimpleGraph.mulCayley (dihedralTripleSet 49 1 5 2)).IsGRR (DihedralGroup 49) :=
  isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_add_eq_four_mul (n := 49)
    (by decide) (by rw [minFac_fortyNine]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by rw [minFac_fortyNine]; decide) (by rw [minFac_fortyNine]; decide)
    (by rw [minFac_fortyNine]; decide) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2401_02305

end
