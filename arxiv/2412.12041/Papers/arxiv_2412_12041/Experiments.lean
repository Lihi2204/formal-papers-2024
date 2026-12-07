module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Conjecture: the set of
   prime numbers is supernatural", arXiv:2412.12041 (v2), https://arxiv.org/abs/2412.12041v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2412_12041.NaturalFunctions
import Mathlib.FieldTheory.Finite.Basic

/-!
# Experimental Verifications of Natural Functions

This module formalizes all non-polynomial natural functions tested in Section 4 of Arnaud
Mayeux, *Conjecture: the set of prime numbers is supernatural*
(`arXiv:2412.12041v2`), covering:
- the 10 functions in `exp.png` (`expTableFunctions`), together with primality below the
  reported composite witness (hence exact minimality `IsLeast`);
- the prose example `n ↦ 3^(3^n) + 1` (`threeTowerAddOneFun`), composite at `n = 1`;
- the 59 shifted Fermat functions `2^(2^n) + 2k + 1` (`1 ≤ k ≤ 59`) in `Fermat.png` and
  the 20 shifted Fermat functions (`1250 ≤ k ≤ 1269`) in `Fermat2.png`, including exact
  minimality of every tabulated witness `n` and primality of `f_46(n)` and `f_1267(n)` for all
  `1 ≤ n < 7`;
- the full tested family `2^(2^n) + 2k + 1` for `0 ≤ k ≤ 1300` (`fermatShiftRangeFunctions`).

## Main declarations

- `Papers.arxiv_2412_12041.expTableFunctions`: the 10 experimental natural functions from
  the first table of Section 4 (`exp.png`).
- `Papers.arxiv_2412_12041.threeTowerAddOneFun`: the prose example `n ↦ 3^(3^n) + 1`.
- `Papers.arxiv_2412_12041.fermatShiftFun`: the family `n ↦ 2^(2^n) + (2k + 1)` for `k : ℕ`.
- `Papers.arxiv_2412_12041.fermatTableOneFunctions`: the 59 functions `fermatShiftFun k` for
  `1 ≤ k ≤ 59` (`Fermat.png`), including `fermatShiftFun 46` (`n ↦ 2^(2^n) + 93`).
- `Papers.arxiv_2412_12041.fermatTableTwoFunctions`: the 20 functions `fermatShiftFun (1250 + j)`
  for `0 ≤ j ≤ 19` (`Fermat2.png`), including `fermatShiftFun 1267` (`n ↦ 2^(2^n) + 2535`).
- `Papers.arxiv_2412_12041.fermatShiftRangeFunctions`: the full tested range
  `{fermatShiftFun k | 0 ≤ k ≤ 1300}` (`Mayeux_Hard_Conjecture.tex`, line 380).
- `Papers.arxiv_2412_12041.ExperimentalFunctions`: the union of all tested Section 4 functions,
  together with `experimentalFunctions_subset_naturalFunctions` and
  `experimentalFunctions_range_not_subset_prime`.

## Source correspondence

- `Mayeux_Hard_Conjecture.tex`: Section 2, Proposition 2.2(4) (line 316), and Section 4
  (lines 364–385, figures `exp.png`, `Fermat.png`, and `Fermat2.png`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_12041

private theorem not_prime_of_zmod_zero {m d : ℕ} (hd1 : 1 < d) (hdm : d < m)
    (hz : ((m : ℕ) : ZMod d) = 0) :
    ¬ m.Prime := by
  have hdvd : d ∣ m := (ZMod.natCast_eq_zero_iff m d).mp hz
  exact Nat.not_prime_of_dvd_of_lt hdvd hd1 hdm

private theorem not_prime_pow_add_of_zmod_zero {a e c d : ℕ}
    (hd1 : 1 < d) (hdm : d < a ^ e + c) (hz : ((a : ZMod d) ^ e + (c : ZMod d)) = 0) :
    ¬ (a ^ e + c).Prime := by
  have hdvd : d ∣ a ^ e + c := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hz
  exact Nat.not_prime_of_dvd_of_lt hdvd hd1 hdm

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private def powMod (a e m : ℕ) : ℕ :=
  powModFuel 70 a e m

private theorem powModFuel_cast :
    ∀ (fuel a e m : ℕ), e < 2 ^ fuel →
      ((powModFuel fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, a, e, m, h => by
    have he : e = 0 := by simpa using h
    subst he
    simp [powModFuel, ZMod.natCast_mod]
  | fuel + 1, a, e, m, h => by
    unfold powModFuel
    split_ifs with h0 h2
    · subst h0
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h
        omega
      have ih := powModFuel_cast fuel a (e / 2) m hlt
      have he : e = e / 2 + e / 2 := by omega
      push_cast [ZMod.natCast_mod]
      rw [ih, ← pow_add, ← he]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h
        omega
      have ih := powModFuel_cast fuel a (e / 2) m hlt
      have he : e = e / 2 + e / 2 + 1 := by omega
      push_cast [ZMod.natCast_mod]
      rw [ih, ← pow_add, ← pow_succ, ← he]

private theorem powMod_cast {a e m : ℕ} (he : e < 2 ^ 70) :
    ((powMod a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e :=
  powModFuel_cast 70 a e m he

private theorem pow_dvd_of_dvd_mul_not_dvd {q e M k : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    (hk_dvd : k ∣ q ^ e * M) (hk_ndvd : ¬ k ∣ q ^ (e - 1) * M) :
    q ^ e ∣ k := by
  induction e generalizing k with
  | zero => omega
  | succ e ih =>
    by_cases hqk : q ∣ k
    · obtain ⟨k', rfl⟩ := hqk
      have hk_dvd' : k' ∣ q ^ e * M := by
        rw [pow_succ', mul_assoc] at hk_dvd
        exact Nat.dvd_of_mul_dvd_mul_left hq.pos hk_dvd
      rcases Nat.eq_zero_or_pos e with rfl | he_pos
      · simp
      · have hk_ndvd' : ¬ k' ∣ q ^ (e - 1) * M := by
          intro h
          apply hk_ndvd
          have hpow : q ^ ((e + 1) - 1) * M = q * (q ^ (e - 1) * M) := by
            have he1 : (e + 1) - 1 = (e - 1) + 1 := by omega
            rw [he1, pow_succ', mul_assoc]
          rw [hpow]
          exact Nat.mul_dvd_mul_left q h
        have hdvd := ih he_pos hk_dvd' hk_ndvd'
        rw [pow_succ']
        exact Nat.mul_dvd_mul_left q hdvd
    · exfalso
      have hcop : Nat.Coprime k (q ^ (e + 1)) :=
        (hq.coprime_iff_not_dvd.mpr hqk).symm.pow_right (e + 1)
      have hkM : k ∣ M := hcop.dvd_of_dvd_mul_left hk_dvd
      exact hk_ndvd (dvd_mul_of_dvd_right hkM _)

private def noDivisorFrom (q d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if q ≤ d then true
    else (q % d != 0) && noDivisorFrom q (d + 1) fuel

private theorem noDivisorFrom_spec (q : ℕ) :
    ∀ (d fuel : ℕ), noDivisorFrom q d fuel = true →
      ∀ k : ℕ, d ≤ k → k < d + fuel → k < q → ¬ k ∣ q
  | _, 0, _, _, hk1, hk2, _ => by omega
  | d, fuel + 1, h, k, hk1, hk2, hkq => by
    unfold noDivisorFrom at h
    split_ifs at h with hqd
    · omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · intro hdvd
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDivisorFrom_spec q (d + 1) fuel h.2 k hlt (by omega) hkq

private def isSmallPrime (q : ℕ) : Bool :=
  decide (1 < q ∧ q ≤ 3000) && noDivisorFrom q 2 58

private theorem prime_of_isSmallPrime {q : ℕ} (hq : isSmallPrime q = true) :
    q.Prime := by
  simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with ⟨⟨hq1, hq3000⟩, hnodiv⟩
  by_contra hnp
  let m := q.minFac
  have hm_prime : m.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : m ∣ q := Nat.minFac_dvd q
  have hm_sq : m * m ≤ q := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : m < q := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm_dvd) ?_
    intro heq
    rw [← heq] at hnp
    exact hnp hm_prime
  have hm_ge2 : 2 ≤ m := hm_prime.two_le
  have hm_lt60 : m < 2 + 58 := by nlinarith
  exact noDivisorFrom_spec q 2 58 hnodiv m hm_ge2 hm_lt60 hm_lt hm_dvd

private def checkPocklingtonBranches (allPrimes : List ℕ) (n F : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => n < F * F
  | (q, e, a, u) :: rest =>
    let qe := q ^ e
    let m := n - 1
    let x := powMod a (m / q) n
    ((decide (q < n) && allPrimes.contains q) || isSmallPrime q) &&
      decide (1 ≤ e) &&
      (m % qe == 0) &&
      (powMod a m n == 1) &&
      (x != 0 && (u * (x - 1)) % n == 1) &&
      (F % q != 0) &&
      checkPocklingtonBranches allPrimes n (F * qe) rest

private theorem prime_of_checkPocklingtonBranches {allPrimes : List ℕ} {n : ℕ}
    (ihPrime : ∀ q ∈ allPrimes, q < n → q.Prime) (hn1 : 1 < n) (hn_bound : n < 2 ^ 70)
    {branches : List (ℕ × ℕ × ℕ × ℕ)}
    (hcheck : checkPocklingtonBranches allPrimes n 1 branches = true) :
    n.Prime := by
  by_contra hnp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hpsq : p * p ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.Prime := ⟨hp⟩
  suffices h : ∀ {F : ℕ} {bs : List (ℕ × ℕ × ℕ × ℕ)},
      F ∣ p - 1 → checkPocklingtonBranches allPrimes n F bs = true →
      ∃ F' : ℕ, n < F' * F' ∧ F' ∣ p - 1 by
    obtain ⟨F', hlt, hdvd⟩ := h (one_dvd _) hcheck
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hFle : F' ≤ p - 1 := Nat.le_of_dvd hp1 hdvd
    have hFp : F' < p := by omega
    have hmul : F' * F' < p * p := Nat.mul_self_lt_mul_self hFp
    omega
  intro F bs hFdvd hbs
  induction bs generalizing F with
  | nil =>
    simp only [checkPocklingtonBranches, decide_eq_true_eq] at hbs
    exact ⟨F, hbs, hFdvd⟩
  | cons hd rest ih =>
    rcases hd with ⟨q, e, a, uInv⟩
    simp only [checkPocklingtonBranches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, decide_eq_true_eq, List.contains_eq_mem] at hbs
    rcases hbs with ⟨⟨⟨⟨⟨⟨hq_mem, he⟩, hqe_mod⟩, hpow1⟩, ⟨hx0, hinv⟩⟩, hFq⟩, hrest⟩
    have hq : q.Prime := by
      rcases hq_mem with ⟨hq_lt, hq_in⟩ | hq_small
      · exact ihPrime q hq_in hq_lt
      · exact prime_of_isSmallPrime hq_small
    have hqe_dvd : q ^ e ∣ n - 1 := Nat.dvd_of_mod_eq_zero hqe_mod
    obtain ⟨M, hM⟩ := hqe_dvd
    have hm_bound : n - 1 < 2 ^ 70 := by omega
    have hpow_zmod_n : ((a : ZMod n) ^ (n - 1)) = 1 := by
      rw [← powMod_cast hm_bound, hpow1, Nat.cast_one]
    have hpow_mod_n : a ^ (n - 1) ≡ 1 [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using hpow_zmod_n
    have hpow_mod_p : a ^ (n - 1) ≡ 1 [MOD p] := hpow_mod_n.of_dvd hpn
    have hpow_zmod_p : ((a : ZMod p) ^ (n - 1)) = 1 := by
      rw [← ZMod.natCast_eq_natCast_iff] at hpow_mod_p
      simpa using hpow_mod_p
    have ha_ne_p : (a : ZMod p) ≠ 0 := by
      intro ha0
      have h0 : (0 : ZMod p) ^ (n - 1) = 1 := by simpa [ha0] using hpow_zmod_p
      have hm0 : n - 1 ≠ 0 := by omega
      rw [zero_pow hm0] at h0
      exact zero_ne_one h0
    let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne_p
    have hu_pow : u ^ (n - 1) = 1 := by
      apply Units.ext
      simpa [u] using hpow_zmod_p
    have hu_ord_dvd : orderOf u ∣ n - 1 := orderOf_dvd_iff_pow_eq_one.mpr hu_pow
    have hdiv_bound : (n - 1) / q < 2 ^ 70 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hm_bound
    have hx_cast : ((a : ZMod n) ^ ((n - 1) / q)) = (powMod a ((n - 1) / q) n : ZMod n) :=
      (powMod_cast hdiv_bound).symm
    have hx_ne_one_p : (u : ZMod p) ^ ((n - 1) / q) ≠ 1 := by
      intro huq1
      let x := powMod a ((n - 1) / q) n
      have hx_mod_n : a ^ ((n - 1) / q) ≡ x [MOD n] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa [x] using hx_cast
      have hx_mod_p : a ^ ((n - 1) / q) ≡ x [MOD p] := hx_mod_n.of_dvd hpn
      have hx_zmod_p : (x : ZMod p) = (a : ZMod p) ^ ((n - 1) / q) := by
        rw [← ZMod.natCast_eq_natCast_iff] at hx_mod_p
        simpa using hx_mod_p.symm
      have hx1_p : (x : ZMod p) = 1 := by
        rw [hx_zmod_p]
        simpa [u] using huq1
      have hdvd_x1 : p ∣ x - 1 := by
        have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx1, Nat.cast_one, sub_eq_zero]
        exact hx1_p
      have hdvd_mul : p ∣ uInv * (x - 1) := dvd_mul_of_dvd_right hdvd_x1 uInv
      have hmod_eq : ((uInv * (x - 1) : ℕ) : ZMod n) = 1 := by
        rw [← ZMod.natCast_mod, hinv, Nat.cast_one]
      have hpos : 1 ≤ uInv * (x - 1) := by
        by_contra hlt
        have h0 : uInv * (x - 1) = 0 := by omega
        rw [h0, Nat.cast_zero] at hmod_eq
        have hd : n ∣ 1 := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa using hmod_eq.symm
        have : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hd
        omega
      have hdvd_sub : n ∣ uInv * (x - 1) - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one, sub_eq_zero]
        exact hmod_eq
      have hp_sub : p ∣ uInv * (x - 1) - 1 := hpn.trans hdvd_sub
      have hp_one : p ∣ 1 := by
        have := Nat.dvd_sub hdvd_mul hp_sub
        rwa [Nat.sub_sub_self hpos] at this
      exact hp.not_dvd_one hp_one
    have hu_ord_ndvd : ¬ orderOf u ∣ (n - 1) / q := by
      intro hdvd
      exact hx_ne_one_p (by
        have := orderOf_dvd_iff_pow_eq_one.mp hdvd
        simpa using congrArg Units.val this)
    have hdiv_eq : (n - 1) / q = q ^ (e - 1) * M := by
      have hm_eq : n - 1 = q * (q ^ (e - 1) * M) := by
        have he1 : e = (e - 1) + 1 := by omega
        calc n - 1 = q ^ e * M := hM
          _ = q ^ ((e - 1) + 1) * M := by rw [← he1]
          _ = q * (q ^ (e - 1) * M) := by rw [pow_succ', mul_assoc]
      rw [hm_eq, Nat.mul_div_right _ hq.pos]
    have hqe_ord : q ^ e ∣ orderOf u := by
      apply pow_dvd_of_dvd_mul_not_dvd hq he
      · rwa [← hM]
      · rwa [← hdiv_eq]
    have hord_p : orderOf u ∣ p - 1 := by
      have hcard := orderOf_dvd_card (x := u)
      rwa [ZMod.card_units] at hcard
    have hqe_p : q ^ e ∣ p - 1 := hqe_ord.trans hord_p
    have hF_ndvd : ¬ q ∣ F := fun h ↦ hFq (Nat.mod_eq_zero_of_dvd h)
    have hcop : Nat.Coprime F (q ^ e) :=
      (hq.coprime_iff_not_dvd.mpr hF_ndvd).symm.pow_right e
    exact ih (hcop.mul_dvd_of_dvd_of_dvd hFdvd hqe_p) hrest

private def checkPocklingtonEntry (allPrimes : List ℕ) (entry : ℕ × List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (1 < entry.1 ∧ entry.1 < 2 ^ 70) &&
    checkPocklingtonBranches allPrimes entry.1 1 entry.2

private def verifiedPrimesList : List ℕ :=
  [7369, 19699, 19717, 32771, 43579, 65537, 65543, 65551, 65563, 65599,
   65629, 65633, 68071, 68351, 79769, 159539, 195581, 221071, 364289, 391163,
   2233547, 4096427, 12029777, 24578563, 38652541, 47721887, 194852881, 457131527,
   3117646097, 4294967311, 4294967389, 4294969831, 5525795279, 7625597485003,
   7625597485021, 122978293824730361, 18446744073709551709, 18446744073709554151]

private def pocklingtonPart1 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
  [(7369, [(307, 1, 2, 5027)]),
   (19699, [(67, 1, 2, 17987), (7, 2, 2, 15636)]),
   (19717, [(53, 1, 2, 4123), (31, 1, 2, 1846)]),
   (32771, [(113, 1, 2, 5056), (29, 1, 2, 15042)]),
   (43579, [(269, 1, 2, 18317)]),
   (65537, [(2, 16, 3, 32768)]),
   (65543, [(32771, 1, 2, 21848)]),
   (65551, [(5, 2, 2, 30453), (23, 1, 2, 7875)]),
   (65563, [(223, 1, 2, 61195), (7, 2, 2, 37858)]),
   (65599, [(29, 2, 2, 52990)])]

private def pocklingtonPart2 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
  [(65629, [(1823, 1, 2, 61309)]),
   (65633, [(293, 1, 2, 36948)]),
   (68071, [(2269, 1, 2, 28630)]),
   (68351, [(1367, 1, 2, 5644)]),
   (79769, [(13, 2, 2, 24201), (59, 1, 2, 64553)]),
   (159539, [(79769, 1, 2, 53180)]),
   (195581, [(127, 1, 2, 99321), (11, 1, 3, 32901)]),
   (221071, [(7369, 1, 2, 64479)]),
   (364289, [(1423, 1, 2, 92199)]),
   (391163, [(195581, 1, 2, 130388)])]

private def pocklingtonPart3 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
  [(2233547, [(159539, 1, 2, 372326)]),
   (4096427, [(43579, 1, 2, 230500)]),
   (12029777, [(68351, 1, 2, 9715469)]),
   (24578563, [(4096427, 1, 2, 14825165)]),
   (38652541, [(1291, 1, 2, 38079777), (499, 1, 2, 25843326)]),
   (47721887, [(391163, 1, 2, 26579926)]),
   (194852881, [(977, 1, 2, 51633226), (277, 1, 2, 61167575)]),
   (457131527, [(12029777, 1, 2, 166295769)]),
   (3117646097, [(194852881, 1, 2, 1491722418)])]

private def pocklingtonPart4 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
  [(4294967311, [(364289, 1, 2, 1765941567)]),
   (4294967389, [(221071, 1, 2, 3741030891)]),
   (4294969831, [(47721887, 1, 2, 1922887524)]),
   (5525795279, [(2233547, 1, 2, 5409274707)]),
   (7625597485003, [(24578563, 1, 2, 1283642880900)])]

private def pocklingtonPart5 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) :=
  [(7625597485021, [(5525795279, 1, 2, 4593813112974)]),
   (122978293824730361, [(3117646097, 1, 2, 7083492267854125)]),
   (18446744073709551709,
    [(457131527, 1, 2, 15887852735938678054),
     (38652541, 1, 2, 510323716058910128)]),
   (18446744073709554151, [(122978293824730361, 1, 2, 13346054946315091696)])]

private theorem pocklingtonPart1_valid :
    pocklingtonPart1.all (checkPocklingtonEntry verifiedPrimesList) = true := by
  decide +kernel

private theorem pocklingtonPart2_valid :
    pocklingtonPart2.all (checkPocklingtonEntry verifiedPrimesList) = true := by
  decide +kernel

private theorem pocklingtonPart3_valid :
    pocklingtonPart3.all (checkPocklingtonEntry verifiedPrimesList) = true := by
  decide +kernel

private theorem pocklingtonPart4_valid :
    pocklingtonPart4.all (checkPocklingtonEntry verifiedPrimesList) = true := by
  decide +kernel

private theorem pocklingtonPart5_valid :
    pocklingtonPart5.all (checkPocklingtonEntry verifiedPrimesList) = true := by
  decide +kernel

private theorem verifiedPrimesList_eq_parts :
    verifiedPrimesList =
      (pocklingtonPart1 ++ pocklingtonPart2 ++ pocklingtonPart3 ++
        pocklingtonPart4 ++ pocklingtonPart5).map Prod.fst := by
  decide

private theorem prime_of_mem_verifiedPrimesList {p : ℕ} (hp : p ∈ verifiedPrimesList) :
    p.Prime := by
  revert hp
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    have hp' : p ∈
        (pocklingtonPart1 ++ pocklingtonPart2 ++ pocklingtonPart3 ++
          pocklingtonPart4 ++ pocklingtonPart5).map Prod.fst := by
      rwa [← verifiedPrimesList_eq_parts]
    rw [List.mem_map] at hp'
    rcases hp' with ⟨⟨n, bs⟩, hmem, rfl⟩
    have hcheck : checkPocklingtonEntry verifiedPrimesList (n, bs) = true := by
      simp only [List.mem_append] at hmem
      rcases hmem with (((h1 | h2) | h3) | h4) | h5
      · exact List.all_eq_true.mp pocklingtonPart1_valid _ h1
      · exact List.all_eq_true.mp pocklingtonPart2_valid _ h2
      · exact List.all_eq_true.mp pocklingtonPart3_valid _ h3
      · exact List.all_eq_true.mp pocklingtonPart4_valid _ h4
      · exact List.all_eq_true.mp pocklingtonPart5_valid _ h5
    simp only [checkPocklingtonEntry, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact prime_of_checkPocklingtonBranches (fun q hq hqlt ↦ ih q hqlt hq)
      hcheck.1.1 hcheck.1.2 hcheck.2

private def isCertifiedPrime (p : ℕ) : Bool :=
  p ∈ verifiedPrimesList || isSmallPrime p

private theorem prime_of_isCertifiedPrime {p : ℕ} (hp : isCertifiedPrime p = true) :
    p.Prime := by
  simp only [isCertifiedPrime, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with hmem | hsmall
  · exact prime_of_mem_verifiedPrimesList hmem
  · exact prime_of_isSmallPrime hsmall

private theorem forall_pnat_lt_prime {f : ℕ+ → ℕ+} {g : ℕ → ℕ} {n₀ : ℕ+}
    (hfg : ∀ m : ℕ+, (f m : ℕ) = g (m : ℕ))
    (h : (List.range (n₀ : ℕ)).all (fun m ↦
      if m = 0 then true else isCertifiedPrime (g m)) = true) :
    ∀ m : ℕ+, m < n₀ → PNat.Prime (f m) := by
  intro m hm
  have hmem : (m : ℕ) ∈ List.range (n₀ : ℕ) := List.mem_range.mpr hm
  have hcheck := List.all_eq_true.mp h (m : ℕ) hmem
  have hm0 : (m : ℕ) ≠ 0 := m.pos.ne'
  simp only [hm0, ↓reduceIte] at hcheck
  change ((f m : ℕ+) : ℕ).Prime
  rw [hfg m]
  exact prime_of_isCertifiedPrime hcheck

section ExpTable

/-- First function in `exp.png`: `n ↦ 3^n + 2^(n+1)`. -/
def expFun1 (n : ℕ+) : ℕ+ :=
  pnatElev 3 n + pnatElev 2 (n + 1)

/-- Second function in `exp.png`: `n ↦ 2^(2^n) + 1`. -/
def expFun2 (n : ℕ+) : ℕ+ :=
  fermatNatFun n

theorem expFun2_eq_fermatNatFun : expFun2 = fermatNatFun := by
  unfold expFun2
  rfl

/-- Third function in `exp.png`: `n ↦ 2^(2^n) + 2^n + 47`. -/
def expFun3 (n : ℕ+) : ℕ+ :=
  pnatElev 2 (pnatElev 2 n) + pnatElev 2 n + 47

/-- Fourth function in `exp.png`: `n ↦ n^n + n + 11`. -/
def expFun4 (n : ℕ+) : ℕ+ :=
  pnatElev n n + n + 11

/-- Fifth function in `exp.png`: `n ↦ 5^n + 2^(n^2)`. -/
def expFun5 (n : ℕ+) : ℕ+ :=
  pnatElev 5 n + pnatElev 2 (n * n)

/-- Sixth function in `exp.png`: `n ↦ 2^(n+2) + 5^n`. -/
def expFun6 (n : ℕ+) : ℕ+ :=
  pnatElev 2 (n + 2) + pnatElev 5 n

/-- Seventh function in `exp.png`: `n ↦ 3^(3^n) + 16`. -/
def expFun7 (n : ℕ+) : ℕ+ :=
  pnatElev 3 (pnatElev 3 n) + 16

/-- Eighth function in `exp.png`: `n ↦ 3^(3^n) + 34`. -/
def expFun8 (n : ℕ+) : ℕ+ :=
  pnatElev 3 (pnatElev 3 n) + 34

/-- Ninth function in `exp.png`: `n ↦ 3^n + 2^(n+5)`. -/
def expFun9 (n : ℕ+) : ℕ+ :=
  pnatElev 3 n + pnatElev 2 (n + 5)

/-- Tenth function in `exp.png`: `n ↦ 3^n + 2^(n+3)`. -/
def expFun10 (n : ℕ+) : ℕ+ :=
  pnatElev 3 n + pnatElev 2 (n + 3)

private theorem const_pow_add_mem_naturalFunctions (a c : ℕ+) :
    (fun n : ℕ+ ↦ pnatElev a (n + c)) ∈ naturalFunctions :=
  elev_mem_naturalFunctions (const_mem_naturalFunctions a)
    (add_mem_naturalFunctions id_mem_naturalFunctions (const_mem_naturalFunctions c))

private theorem const_tower_add_mem_naturalFunctions (a c : ℕ+) :
    (fun n : ℕ+ ↦ pnatElev a (pnatElev a n) + c) ∈ naturalFunctions := by
  have han : (fun n : ℕ+ ↦ pnatElev a n) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions a) id_mem_naturalFunctions
  exact add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions a) han)
    (const_mem_naturalFunctions c)

theorem expFun1_mem_naturalFunctions : expFun1 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 3) id_mem_naturalFunctions)
    (const_pow_add_mem_naturalFunctions 2 1)

theorem expFun2_mem_naturalFunctions : expFun2 ∈ naturalFunctions :=
  fermatNatFun_mem_naturalFunctions

theorem expFun3_mem_naturalFunctions : expFun3 ∈ naturalFunctions := by
  have h2n : (fun n : ℕ+ ↦ pnatElev 2 n) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions 2) id_mem_naturalFunctions
  exact add_mem_naturalFunctions
    (add_mem_naturalFunctions (elev_mem_naturalFunctions (const_mem_naturalFunctions 2) h2n) h2n)
    (const_mem_naturalFunctions 47)

theorem expFun4_mem_naturalFunctions : expFun4 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (add_mem_naturalFunctions
      (elev_mem_naturalFunctions id_mem_naturalFunctions id_mem_naturalFunctions)
      id_mem_naturalFunctions)
    (const_mem_naturalFunctions 11)

theorem expFun5_mem_naturalFunctions : expFun5 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 5) id_mem_naturalFunctions)
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 2)
      (mul_mem_naturalFunctions id_mem_naturalFunctions id_mem_naturalFunctions))

theorem expFun6_mem_naturalFunctions : expFun6 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (const_pow_add_mem_naturalFunctions 2 2)
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 5) id_mem_naturalFunctions)

theorem expFun7_mem_naturalFunctions : expFun7 ∈ naturalFunctions :=
  const_tower_add_mem_naturalFunctions 3 16

theorem expFun8_mem_naturalFunctions : expFun8 ∈ naturalFunctions :=
  const_tower_add_mem_naturalFunctions 3 34

theorem expFun9_mem_naturalFunctions : expFun9 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 3) id_mem_naturalFunctions)
    (const_pow_add_mem_naturalFunctions 2 5)

theorem expFun10_mem_naturalFunctions : expFun10 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 3) id_mem_naturalFunctions)
    (const_pow_add_mem_naturalFunctions 2 3)

theorem expFun1_seven_not_prime : ¬ PNat.Prime (expFun1 7) := by
  apply not_prime_of_zmod_zero (d := 7) (by decide)
  · simp [expFun1]
  · simp only [expFun1, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun2_five_not_prime : ¬ PNat.Prime (expFun2 5) := by
  apply not_prime_of_zmod_zero (d := 641) (by decide)
  · simp [expFun2]
  · simp only [expFun2, fermatNatFun_apply, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun3_five_not_prime : ¬ PNat.Prime (expFun3 5) := by
  apply not_prime_of_zmod_zero (d := 5) (by decide)
  · simp [expFun3]
  · simp only [expFun3, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun4_five_not_prime : ¬ PNat.Prime (expFun4 5) := by
  apply not_prime_of_zmod_zero (d := 3) (by decide)
  · simp [expFun4]
  · simp only [expFun4, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun5_three_not_prime : ¬ PNat.Prime (expFun5 3) := by
  apply not_prime_of_zmod_zero (d := 7) (by decide)
  · simp [expFun5]
  · simp only [expFun5, PNat.add_coe, PNat.mul_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun6_four_not_prime : ¬ PNat.Prime (expFun6 4) := by
  apply not_prime_of_zmod_zero (d := 13) (by decide)
  · simp [expFun6]
  · simp only [expFun6, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun7_four_not_prime : ¬ PNat.Prime (expFun7 4) := by
  have heq : ((expFun7 4 : ℕ+) : ℕ) = 3 ^ 81 + 16 := by
    simp only [expFun7, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    rfl
  change ¬ ((expFun7 4 : ℕ+) : ℕ).Prime
  rw [heq]
  have hlt : 31 < 3 ^ 81 + 16 := by
    have hpow : 3 ^ 4 ≤ 3 ^ 81 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  exact not_prime_pow_add_of_zmod_zero (d := 31) (by decide) hlt (by decide)

theorem expFun8_four_not_prime : ¬ PNat.Prime (expFun8 4) := by
  have heq : ((expFun8 4 : ℕ+) : ℕ) = 3 ^ 81 + 34 := by
    simp only [expFun8, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    rfl
  change ¬ ((expFun8 4 : ℕ+) : ℕ).Prime
  rw [heq]
  have hlt : 23 < 3 ^ 81 + 34 := by
    have hpow : 3 ^ 4 ≤ 3 ^ 81 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  exact not_prime_pow_add_of_zmod_zero (d := 23) (by decide) hlt (by decide)

theorem expFun9_five_not_prime : ¬ PNat.Prime (expFun9 5) := by
  apply not_prime_of_zmod_zero (d := 7) (by decide)
  · simp [expFun9]
  · simp only [expFun9, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun10_three_not_prime : ¬ PNat.Prime (expFun10 3) := by
  apply not_prime_of_zmod_zero (d := 7) (by decide)
  · simp [expFun10]
  · simp only [expFun10, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

/-- The 10 experimental functions from the first table of Section 4 (`exp.png`). -/
def expTableFunctions : Set (ℕ+ → ℕ+) :=
  {expFun1, expFun2, expFun3, expFun4, expFun5,
   expFun6, expFun7, expFun8, expFun9, expFun10}

theorem expTableFunctions_subset_naturalFunctions :
    expTableFunctions ⊆ naturalFunctions := by
  intro f hf
  simp only [expTableFunctions, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact expFun1_mem_naturalFunctions
  · exact expFun2_mem_naturalFunctions
  · exact expFun3_mem_naturalFunctions
  · exact expFun4_mem_naturalFunctions
  · exact expFun5_mem_naturalFunctions
  · exact expFun6_mem_naturalFunctions
  · exact expFun7_mem_naturalFunctions
  · exact expFun8_mem_naturalFunctions
  · exact expFun9_mem_naturalFunctions
  · exact expFun10_mem_naturalFunctions

theorem expTableFunctions_range_not_subset_prime {f : ℕ+ → ℕ+} (hf : f ∈ expTableFunctions) :
    ¬ (Set.range f ⊆ {p : ℕ+ | PNat.Prime p}) := by
  intro hsub
  simp only [expTableFunctions, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact expFun1_seven_not_prime (hsub ⟨7, rfl⟩)
  · exact expFun2_five_not_prime (hsub ⟨5, rfl⟩)
  · exact expFun3_five_not_prime (hsub ⟨5, rfl⟩)
  · exact expFun4_five_not_prime (hsub ⟨5, rfl⟩)
  · exact expFun5_three_not_prime (hsub ⟨3, rfl⟩)
  · exact expFun6_four_not_prime (hsub ⟨4, rfl⟩)
  · exact expFun7_four_not_prime (hsub ⟨4, rfl⟩)
  · exact expFun8_four_not_prime (hsub ⟨4, rfl⟩)
  · exact expFun9_five_not_prime (hsub ⟨5, rfl⟩)
  · exact expFun10_three_not_prime (hsub ⟨3, rfl⟩)

theorem expFun1_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun1 n)} 7 :=
  ⟨expFun1_seven_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ 3 ^ m + 2 ^ (m + 1))
      (fun m ↦ by simp [expFun1]) (by decide +kernel) _ hlt)⟩

theorem expFun2_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun2 n)} 5 :=
  ⟨expFun2_five_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ 2 ^ (2 ^ m) + 1)
      (fun m ↦ by simp [expFun2, fermatNatFun_apply]) (by decide +kernel) _ hlt)⟩

theorem expFun3_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun3 n)} 5 :=
  ⟨expFun3_five_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ 2 ^ (2 ^ m) + 2 ^ m + 47)
      (fun m ↦ by simp [expFun3]) (by decide +kernel) _ hlt)⟩

theorem expFun4_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun4 n)} 5 :=
  ⟨expFun4_five_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ m ^ m + m + 11)
      (fun m ↦ by simp [expFun4]) (by decide +kernel) _ hlt)⟩

theorem expFun5_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun5 n)} 3 :=
  ⟨expFun5_three_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ 5 ^ m + 2 ^ (m * m))
      (fun m ↦ by simp [expFun5]) (by decide +kernel) _ hlt)⟩

theorem expFun6_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun6 n)} 4 :=
  ⟨expFun6_four_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ 2 ^ (m + 2) + 5 ^ m)
      (fun m ↦ by simp [expFun6]) (by decide +kernel) _ hlt)⟩

theorem expFun7_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun7 n)} 4 :=
  ⟨expFun7_four_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ 3 ^ (3 ^ m) + 16)
      (fun m ↦ by simp [expFun7]) (by decide +kernel) _ hlt)⟩

theorem expFun8_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun8 n)} 4 :=
  ⟨expFun8_four_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ 3 ^ (3 ^ m) + 34)
      (fun m ↦ by simp [expFun8]) (by decide +kernel) _ hlt)⟩

theorem expFun9_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun9 n)} 5 :=
  ⟨expFun9_five_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ 3 ^ m + 2 ^ (m + 5))
      (fun m ↦ by simp [expFun9]) (by decide +kernel) _ hlt)⟩

theorem expFun10_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (expFun10 n)} 3 :=
  ⟨expFun10_three_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (forall_pnat_lt_prime (g := fun m ↦ 3 ^ m + 2 ^ (m + 3))
      (fun m ↦ by simp [expFun10]) (by decide +kernel) _ hlt)⟩

/-- Prose example from Section 4 (`Mayeux_Hard_Conjecture.tex`, line 368): `n ↦ 3^(3^n) + 1`,
whose first value `3^3 + 1 = 28` is composite. -/
def threeTowerAddOneFun (n : ℕ+) : ℕ+ :=
  pnatElev 3 (pnatElev 3 n) + 1

theorem threeTowerAddOneFun_mem_naturalFunctions :
    threeTowerAddOneFun ∈ naturalFunctions :=
  const_tower_add_mem_naturalFunctions 3 1

theorem threeTowerAddOneFun_one_not_prime :
    ¬ PNat.Prime (threeTowerAddOneFun 1) := by
  apply not_prime_of_zmod_zero (d := 2) (by decide)
  · simp [threeTowerAddOneFun]
  · simp only [threeTowerAddOneFun, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem threeTowerAddOneFun_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (threeTowerAddOneFun n)} 1 :=
  ⟨threeTowerAddOneFun_one_not_prime, fun m _ ↦ m.pos⟩

theorem threeTowerAddOneFun_range_not_subset_prime :
    ¬ (Set.range threeTowerAddOneFun ⊆ {p : ℕ+ | PNat.Prime p}) :=
  fun hsub ↦ threeTowerAddOneFun_one_not_prime (hsub ⟨1, rfl⟩)

end ExpTable

section FermatTables

/-- Shifted Fermat function `f_k(n) = 2^(2^n) + 2k + 1` for `k : ℕ`. -/
def fermatShiftFun (k : ℕ) (n : ℕ+) : ℕ+ :=
  pnatElev 2 (pnatElev 2 n) + (2 * k).succPNat

theorem fermatShiftFun_mem_naturalFunctions (k : ℕ) :
    fermatShiftFun k ∈ naturalFunctions :=
  const_tower_add_mem_naturalFunctions 2 (2 * k).succPNat

private def fermatTableOneWitnesses : List (ℕ × ℕ × ℕ) :=
  [(1, 3, 7), (2, 1, 3), (3, 5, 11), (4, 2, 5), (5, 1, 3),
   (6, 4, 11), (7, 6, 31), (8, 1, 3), (9, 2, 5), (10, 1, 5),
   (11, 1, 3), (12, 4, 53), (13, 5, 31), (14, 1, 3), (15, 1, 5),
   (16, 2, 7), (17, 1, 3), (18, 4, 23), (19, 2, 5), (20, 1, 3),
   (21, 3, 13), (22, 1, 7), (23, 1, 3), (24, 2, 5), (25, 1, 5),
   (26, 1, 3), (27, 4, 107), (28, 4, 11), (29, 1, 3), (30, 1, 5),
   (31, 3, 11), (32, 1, 3), (33, 3, 17), (34, 2, 5), (35, 1, 3),
   (36, 1, 7), (37, 2, 7), (38, 1, 3), (39, 2, 5), (40, 1, 5),
   (41, 1, 3), (42, 3, 11), (43, 1, 7), (44, 1, 3), (45, 1, 5),
   (46, 7, 53), (47, 1, 3), (48, 5, 113), (49, 2, 5), (50, 1, 3),
   (51, 2, 7), (52, 2, 11), (53, 1, 3), (54, 2, 5), (55, 1, 5),
   (56, 1, 3), (57, 1, 7), (58, 1, 11), (59, 1, 3)]

private def fermatTableTwoWitnesses : List (ℕ × ℕ × ℕ) :=
  [(1250, 1, 3), (1251, 1, 23), (1252, 1, 13), (1253, 1, 3), (1254, 1, 7),
   (1255, 1, 5), (1256, 1, 3), (1257, 1, 11), (1258, 2, 17), (1259, 1, 3),
   (1260, 1, 5), (1261, 1, 7), (1262, 1, 3), (1263, 3, 11), (1264, 1, 17),
   (1265, 1, 3), (1266, 1, 43), (1267, 7, 1069), (1268, 1, 3), (1269, 2, 5)]

private def validFermatWitness (w : ℕ × ℕ × ℕ) : Bool :=
  let (k, n, d) := w
  decide (1 ≤ n ∧ n ≤ 7 ∧ 1 < d ∧ d ≤ 2 ^ (2 ^ n) + (2 * k + 1) - 1 ∧
    (((2 : ZMod d) ^ (2 ^ n) + ((2 * k + 1 : ℕ) : ZMod d)) == 0))

private theorem fermatTableOne_all_valid :
    fermatTableOneWitnesses.all validFermatWitness = true := by
  decide

private theorem fermatTableTwo_all_valid :
    fermatTableTwoWitnesses.all validFermatWitness = true := by
  decide

private theorem not_prime_of_validFermatWitness {k n d : ℕ}
    (hv : validFermatWitness (k, n, d) = true) :
    ¬ PNat.Prime (fermatShiftFun k ⟨n, by
      simp only [validFermatWitness, decide_eq_true_eq] at hv
      omega⟩) := by
  have hn_pos : 0 < n := by
    simp only [validFermatWitness, decide_eq_true_eq] at hv
    omega
  let nPos : ℕ+ := ⟨n, hn_pos⟩
  change ¬ (((fermatShiftFun k nPos : ℕ+) : ℕ)).Prime
  simp only [validFermatWitness, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨_, _, hd1, hdm, hz⟩
  have he : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hdm' : d < 2 ^ (2 ^ n) + (2 * k + 1) := by omega
  unfold fermatShiftFun
  rw [PNat.add_coe, coe_pnatElev, coe_pnatElev, PNat.val_ofNat, Nat.succPNat_coe]
  change ¬ (2 ^ (2 ^ n) + (2 * k + 1)).Prime
  apply not_prime_of_zmod_zero hd1 hdm'
  push_cast
  simpa using hz

/-- The 59 shifted Fermat functions `n ↦ 2^(2^n) + 2k + 1` (`1 ≤ k ≤ 59`) from `Fermat.png`. -/
def fermatTableOneFunctions : Set (ℕ+ → ℕ+) :=
  {f | ∃ k ∈ Finset.Icc 1 59, f = fermatShiftFun k}

/-- The 20 shifted Fermat functions `n ↦ 2^(2^n) + 2k + 1` (`1250 ≤ k ≤ 1269`, i.e., constants
`2501, 2503, ..., 2539`) from `Fermat2.png`. -/
def fermatTableTwoFunctions : Set (ℕ+ → ℕ+) :=
  {f | ∃ k ∈ Finset.Icc 1250 1269, f = fermatShiftFun k}

theorem fermatTableOneFunctions_range_not_subset_prime
    {f : ℕ+ → ℕ+} (hf : f ∈ fermatTableOneFunctions) :
    ¬ (Set.range f ⊆ {p : ℕ+ | PNat.Prime p}) := by
  rcases hf with ⟨k, hk, rfl⟩
  have hmem : k ∈ fermatTableOneWitnesses.map Prod.fst := by
    revert k hk
    decide
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨k', n, d⟩, hw, rfl⟩
  have hv : validFermatWitness (k', n, d) = true :=
    List.all_eq_true.mp fermatTableOne_all_valid _ hw
  intro hsub
  exact not_prime_of_validFermatWitness hv (hsub ⟨⟨n, _⟩, rfl⟩)

theorem fermatTableTwoFunctions_range_not_subset_prime
    {f : ℕ+ → ℕ+} (hf : f ∈ fermatTableTwoFunctions) :
    ¬ (Set.range f ⊆ {p : ℕ+ | PNat.Prime p}) := by
  rcases hf with ⟨k, hk, rfl⟩
  have hmem : k ∈ fermatTableTwoWitnesses.map Prod.fst := by
    revert k hk
    decide
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨k', n, d⟩, hw, rfl⟩
  have hv : validFermatWitness (k', n, d) = true :=
    List.all_eq_true.mp fermatTableTwo_all_valid _ hw
  intro hsub
  exact not_prime_of_validFermatWitness hv (hsub ⟨⟨n, _⟩, rfl⟩)

/-- Specifically for `f_{46}(n) = 2^(2^n) + 93`, `f_{46}(7)` is composite (`53 ∣ f_{46}(7)`). -/
theorem fermatShiftFun_46_seven_not_prime :
    ¬ PNat.Prime (fermatShiftFun 46 7) := by
  have hv : validFermatWitness (46, 7, 53) = true := by decide
  exact not_prime_of_validFermatWitness hv

/-- Specifically for `n ↦ 2^(2^n) + 2535` (`k = 1267`), the value at `n = 7` is composite
(`1069 ∣ 2^(2^7) + 2535`). -/
theorem fermatShiftFun_1267_seven_not_prime :
    ¬ PNat.Prime (fermatShiftFun 1267 7) := by
  have hv : validFermatWitness (1267, 7, 1069) = true := by decide
  exact not_prime_of_validFermatWitness hv

private def validMinFermatWitness (w : ℕ × ℕ × ℕ) : Bool :=
  let (k, n, d) := w
  validFermatWitness (k, n, d) &&
    (List.range n).all (fun m ↦
      match m with
      | 0 => true
      | m' + 1 => isCertifiedPrime (2 ^ (2 ^ (m' + 1)) + (2 * k + 1)))

private theorem fermatTableOne_all_min_valid :
    fermatTableOneWitnesses.all validMinFermatWitness = true := by
  decide +kernel

private theorem fermatTableTwo_all_min_valid :
    fermatTableTwoWitnesses.all validMinFermatWitness = true := by
  decide +kernel

private theorem isLeast_not_prime_of_validMinFermatWitness {k n d : ℕ}
    (hv : validMinFermatWitness (k, n, d) = true) :
    IsLeast {m : ℕ+ | ¬ PNat.Prime (fermatShiftFun k m)} ⟨n, by
      simp only [validMinFermatWitness, Bool.and_eq_true, validFermatWitness,
        decide_eq_true_eq] at hv
      omega⟩ := by
  have hv' := hv
  simp only [validMinFermatWitness, Bool.and_eq_true] at hv'
  refine ⟨not_prime_of_validFermatWitness hv'.1, fun m hm ↦ not_lt.mp fun hlt ↦ ?_⟩
  have hmem : (m : ℕ) ∈ List.range n := List.mem_range.mpr hlt
  have hcheck := List.all_eq_true.mp hv'.2 (m : ℕ) hmem
  cases hm_eq : (m : ℕ) with
  | zero => exact absurd hm_eq m.pos.ne'
  | succ m' =>
    simp only [hm_eq] at hcheck
    have hp : PNat.Prime (fermatShiftFun k m) := by
      change ((fermatShiftFun k m : ℕ+) : ℕ).Prime
      unfold fermatShiftFun
      rw [PNat.add_coe, coe_pnatElev, coe_pnatElev, PNat.val_ofNat, Nat.succPNat_coe, hm_eq]
      exact prime_of_isCertifiedPrime hcheck
    exact hm hp

/-- Specifically for `f_{46}(n) = 2^(2^n) + 93`, `f_{46}(n)` is prime for all `1 ≤ n < 7`. -/
theorem fermatShiftFun_46_prime_lt_seven :
    ∀ n : ℕ+, n < 7 → PNat.Prime (fermatShiftFun 46 n) :=
  forall_pnat_lt_prime (g := fun m ↦ 2 ^ (2 ^ m) + 93)
    (fun m ↦ by simp [fermatShiftFun]) (by decide +kernel)

/-- `n = 7` is the smallest `n ∈ ℕ+` such that `f_{46}(n) = 2^(2^n) + 93` is composite. -/
theorem fermatShiftFun_46_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (fermatShiftFun 46 n)} 7 :=
  ⟨fermatShiftFun_46_seven_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (fermatShiftFun_46_prime_lt_seven _ hlt)⟩

/-- Specifically for `n ↦ 2^(2^n) + 2535` (`k = 1267`), `f_{1267}(n)` is prime for all
`1 ≤ n < 7`. -/
theorem fermatShiftFun_1267_prime_lt_seven :
    ∀ n : ℕ+, n < 7 → PNat.Prime (fermatShiftFun 1267 n) :=
  forall_pnat_lt_prime (g := fun m ↦ 2 ^ (2 ^ m) + 2535)
    (fun m ↦ by simp [fermatShiftFun]) (by decide +kernel)

/-- `n = 7` is the smallest `n ∈ ℕ+` such that `2^(2^n) + 2535` is composite. -/
theorem fermatShiftFun_1267_isLeast_not_prime :
    IsLeast {n : ℕ+ | ¬ PNat.Prime (fermatShiftFun 1267 n)} 7 :=
  ⟨fermatShiftFun_1267_seven_not_prime, fun _ hm ↦ not_lt.mp fun hlt ↦
    hm (fermatShiftFun_1267_prime_lt_seven _ hlt)⟩

theorem fermatTableOneFunctions_isLeast_not_prime
    {f : ℕ+ → ℕ+} (hf : f ∈ fermatTableOneFunctions) :
    ∃ n : ℕ+, IsLeast {m : ℕ+ | ¬ PNat.Prime (f m)} n := by
  rcases hf with ⟨k, hk, rfl⟩
  have hmem : k ∈ fermatTableOneWitnesses.map Prod.fst := by
    revert k hk
    decide
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨k', n, d⟩, hw, rfl⟩
  have hv : validMinFermatWitness (k', n, d) = true :=
    List.all_eq_true.mp fermatTableOne_all_min_valid _ hw
  exact ⟨_, isLeast_not_prime_of_validMinFermatWitness hv⟩

theorem fermatTableTwoFunctions_isLeast_not_prime
    {f : ℕ+ → ℕ+} (hf : f ∈ fermatTableTwoFunctions) :
    ∃ n : ℕ+, IsLeast {m : ℕ+ | ¬ PNat.Prime (f m)} n := by
  rcases hf with ⟨k, hk, rfl⟩
  have hmem : k ∈ fermatTableTwoWitnesses.map Prod.fst := by
    revert k hk
    decide
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨k', n, d⟩, hw, rfl⟩
  have hv : validMinFermatWitness (k', n, d) = true :=
    List.all_eq_true.mp fermatTableTwo_all_min_valid _ hw
  exact ⟨_, isLeast_not_prime_of_validMinFermatWitness hv⟩

private def fermatRangePart1 : List (ℕ × ℕ) :=
  [(5, 641), (3, 7), (1, 3), (5, 11), (2, 5), (1, 3), (4, 11), (6, 31), (1, 3), (2, 5), (1, 5),
   (1, 3), (4, 53), (5, 31), (1, 3), (1, 5), (2, 7), (1, 3), (4, 23), (2, 5), (1, 3), (3, 13),
   (1, 7), (1, 3), (2, 5), (1, 5), (1, 3), (4, 107), (4, 11), (1, 3), (1, 5), (3, 11), (1, 3),
   (3, 17), (2, 5), (1, 3), (1, 7), (2, 7), (1, 3), (2, 5), (1, 5), (1, 3), (3, 11), (1, 7),
   (1, 3), (1, 5), (7, 53), (1, 3), (5, 113), (2, 5), (1, 3), (2, 7), (2, 11), (1, 3), (2, 5),
   (1, 5), (1, 3), (1, 7), (1, 11), (1, 3), (1, 5), (4, 11), (1, 3), (2, 11), (1, 7), (1, 3),
   (4, 97), (3, 17), (1, 3), (1, 11), (1, 5), (1, 3), (2, 7), (3, 13), (1, 3), (1, 5), (2, 13),
   (1, 3), (1, 7), (2, 5), (1, 3), (6, 47), (1, 13), (1, 3), (2, 5), (1, 5), (1, 3), (4, 23),
   (5, 22307), (1, 3), (1, 5), (1, 11), (1, 3), (2, 7), (2, 5), (1, 3), (2, 11), (3, 11), (1, 3),
   (1, 7), (1, 5), (1, 3), (1, 11), (4, 29), (1, 3), (1, 5), (1, 7), (1, 3), (1, 13), (2, 5),
   (1, 3), (4, 19), (3, 13), (1, 3), (2, 5), (1, 5), (1, 3), (4, 89), (2, 11), (1, 3), (1, 5),
   (1, 13), (1, 3), (4, 157), (1, 11), (1, 3), (6, 1831), (1, 7), (1, 3), (2, 5), (1, 5), (1, 3),
   (4, 29), (4, 23), (1, 3), (1, 5), (2, 17), (1, 3), (3, 13), (2, 5), (1, 3), (1, 7), (1, 17),
   (1, 3), (2, 5), (1, 5), (1, 3), (1, 13), (1, 7), (1, 3), (1, 5), (2, 11), (1, 3), (2, 17),
   (2, 5), (1, 3), (2, 7), (1, 11), (1, 3), (1, 17), (1, 5), (1, 3), (1, 7), (2, 7), (1, 3),
   (1, 5), (3, 19), (1, 3), (1, 11), (1, 7), (1, 3), (4, 11), (2, 19), (1, 3), (2, 5), (1, 5),
   (1, 3), (2, 7), (1, 19), (1, 3), (1, 5), (5, 37), (1, 3), (1, 7), (2, 5), (1, 3), (1, 13),
   (2, 17), (1, 3), (2, 5), (1, 5), (1, 3), (6, 23), (1, 17), (1, 3), (1, 5), (3, 11), (1, 3),
   (2, 7), (1, 13), (1, 3), (1, 11), (4, 23), (1, 3), (1, 7), (1, 5), (1, 3), (3, 11), (4, 101),
   (1, 3), (1, 5), (1, 7), (1, 3), (6, 3584017), (2, 5), (1, 3), (1, 19), (2, 11), (1, 3), (2, 5),
   (1, 5), (1, 3), (5, 4363), (1, 11), (1, 3), (1, 5), (2, 7), (1, 3), (2, 11), (2, 5), (1, 3),
   (4, 31), (1, 7), (1, 3), (1, 11), (1, 5), (1, 3), (3, 17), (1, 13), (1, 3), (1, 5), (4, 107),
   (1, 3), (4, 103), (1, 17), (1, 3), (1, 7), (2, 7), (1, 3), (2, 5), (1, 5), (1, 3), (5, 227),
   (1, 7), (1, 3), (1, 5), (1, 11), (1, 3), (2, 13), (2, 5), (1, 3)]

private def fermatRangePart2 : List (ℕ × ℕ) :=
  [(1, 17), (1, 23), (1, 3), (1, 13), (1, 5), (1, 3), (1, 7), (2, 7), (1, 3), (1, 5), (2, 13),
   (1, 3), (1, 19), (1, 7), (1, 3), (5, 61), (1, 13), (1, 3), (2, 5), (1, 5), (1, 3), (2, 7),
   (2, 11), (1, 3), (1, 5), (2, 19), (1, 3), (1, 7), (1, 11), (1, 3), (4, 37), (1, 19), (1, 3),
   (2, 5), (1, 5), (1, 3), (2, 13), (4, 41), (1, 3), (1, 5), (4, 19), (1, 3), (1, 13), (2, 5),
   (1, 3), (2, 17), (3, 13), (1, 3), (1, 7), (1, 5), (1, 3), (1, 17), (4, 109), (1, 3), (1, 5),
   (1, 7), (1, 3), (3, 19), (2, 5), (1, 3), (3, 29), (1, 11), (1, 3), (2, 5), (1, 5), (1, 3),
   (2, 11), (3, 11), (1, 3), (1, 5), (1, 23), (1, 3), (1, 11), (2, 5), (1, 3), (2, 13), (1, 7),
   (1, 3), (2, 5), (1, 5), (1, 3), (1, 13), (2, 19), (1, 3), (1, 5), (1, 17), (1, 3), (2, 23),
   (1, 19), (1, 3), (1, 7), (2, 7), (1, 3), (1, 23), (1, 5), (1, 3), (2, 17), (1, 7), (1, 3),
   (1, 5), (3, 11), (1, 3), (1, 17), (2, 5), (1, 3), (1, 11), (5, 19), (1, 3), (2, 5), (1, 5),
   (1, 3), (1, 7), (2, 7), (1, 3), (1, 5), (4, 151), (1, 3), (5, 47), (1, 7), (1, 3), (1, 13),
   (2, 11), (1, 3), (2, 5), (1, 5), (1, 3), (1, 19), (1, 11), (1, 3), (1, 5), (2, 17), (1, 3),
   (1, 7), (1, 13), (1, 3), (4, 19), (1, 17), (1, 3), (1, 11), (1, 5), (1, 3), (4, 11), (5, 37),
   (1, 3), (1, 5), (1, 19), (1, 3), (2, 7), (2, 5), (1, 3), (3, 13), (2, 29), (1, 3), (1, 7),
   (1, 5), (1, 3), (2, 23), (1, 29), (1, 3), (1, 5), (1, 7), (1, 3), (1, 23), (2, 5), (1, 3),
   (2, 11), (2, 13), (1, 3), (2, 5), (1, 5), (1, 3), (1, 11), (1, 13), (1, 3), (1, 5), (2, 7),
   (1, 3), (2, 19), (2, 5), (1, 3), (2, 29), (1, 7), (1, 3), (1, 19), (1, 5), (1, 3), (1, 29),
   (1, 17), (1, 3), (1, 5), (3, 19), (1, 3), (2, 13), (1, 11), (1, 3), (1, 7), (2, 7), (1, 3),
   (1, 13), (1, 5), (1, 3), (4, 41), (1, 7), (1, 3), (1, 5), (2, 13), (1, 3), (4, 11), (1, 23),
   (1, 3), (2, 7), (1, 13), (1, 3), (2, 5), (1, 5), (1, 3), (1, 7), (1, 31), (1, 3), (1, 5),
   (2, 11), (1, 3), (4, 73), (1, 7), (1, 3), (2, 23), (1, 11), (1, 3), (2, 5), (1, 5), (1, 3),
   (1, 23), (2, 17), (1, 3), (1, 5), (6, 47459), (1, 3), (1, 7), (1, 17), (1, 3), (1, 19),
   (3, 13), (1, 3), (2, 5), (1, 5), (1, 3), (3, 31), (3, 19), (1, 3), (1, 5), (1, 13), (1, 3),
   (2, 7), (2, 5), (1, 3), (1, 17), (6, 797), (1, 3), (1, 7), (1, 5)]

private def fermatRangePart3 : List (ℕ × ℕ) :=
  [(1, 3), (4, 139), (4, 11), (1, 3), (1, 5), (1, 7), (1, 3), (2, 29), (2, 5), (1, 3), (1, 11),
   (2, 23), (1, 3), (1, 29), (1, 5), (1, 3), (1, 13), (1, 23), (1, 3), (1, 5), (2, 7), (1, 3),
   (3, 17), (2, 5), (1, 3), (3, 19), (1, 7), (1, 3), (2, 5), (1, 5), (1, 3), (2, 19), (1, 11),
   (1, 3), (1, 5), (3, 37), (1, 3), (1, 19), (2, 5), (1, 3), (1, 7), (2, 7), (1, 3), (1, 11),
   (1, 5), (1, 3), (1, 17), (1, 7), (1, 3), (1, 5), (1, 31), (1, 3), (3, 23), (2, 5), (1, 3),
   (1, 13), (1, 19), (1, 3), (2, 5), (1, 5), (1, 3), (1, 7), (2, 7), (1, 3), (1, 5), (1, 11),
   (1, 3), (5, 37), (1, 7), (1, 3), (2, 11), (1, 29), (1, 3), (2, 5), (1, 5), (1, 3), (1, 11),
   (5, 15739), (1, 3), (1, 5), (1, 17), (1, 3), (1, 7), (2, 5), (1, 3), (3, 13), (1, 23), (1, 3),
   (2, 5), (1, 5), (1, 3), (2, 17), (2, 11), (1, 3), (1, 5), (4, 23), (1, 3), (1, 17), (1, 11),
   (1, 3), (1, 29), (2, 13), (1, 3), (1, 7), (1, 5), (1, 3), (2, 31), (1, 13), (1, 3), (1, 5),
   (1, 7), (1, 3), (1, 31), (1, 19), (1, 3), (3, 11), (4, 71), (1, 3), (2, 5), (1, 5), (1, 3),
   (3, 23), (4, 19), (1, 3), (1, 5), (2, 7), (1, 3), (2, 13), (2, 5), (1, 3), (4, 89), (1, 7),
   (1, 3), (1, 13), (1, 5), (1, 3), (2, 11), (2, 31), (1, 3), (1, 5), (2, 13), (1, 3), (1, 11),
   (1, 31), (1, 3), (1, 7), (1, 13), (1, 3), (1, 17), (1, 5), (1, 3), (1, 19), (1, 7), (1, 3),
   (1, 5), (1, 23), (1, 3), (4, 151), (1, 29), (1, 3), (2, 7), (1, 37), (1, 3), (2, 5), (1, 5),
   (1, 3), (1, 7), (2, 7), (1, 3), (1, 5), (1, 19), (1, 3), (1, 13), (1, 7), (1, 3), (1, 11),
   (2, 17), (1, 3), (1, 23), (1, 5), (1, 3), (2, 7), (1, 17), (1, 3), (1, 5), (1, 13), (1, 3),
   (1, 7), (2, 5), (1, 3), (3, 23), (2, 11), (1, 3), (2, 5), (1, 5), (1, 3), (3, 19), (1, 11),
   (1, 3), (1, 5), (4, 11), (1, 3), (2, 7), (2, 5), (1, 3), (1, 31), (3, 29), (1, 3), (1, 7),
   (1, 5), (1, 3), (1, 13), (5, 23833), (1, 3), (1, 5), (1, 7), (1, 3), (4, 19), (2, 5), (1, 3),
   (3, 37), (2, 19), (1, 3), (2, 5), (1, 5), (1, 3), (3, 17), (1, 19), (1, 3), (1, 5), (1, 11),
   (1, 3), (3, 41), (1, 17), (1, 3), (1, 37), (1, 7), (1, 3), (2, 5), (1, 5), (1, 3), (1, 11),
   (4, 199), (1, 3), (1, 5), (1, 29), (1, 3), (1, 23), (2, 5), (1, 3), (1, 7), (2, 7), (1, 3),
   (2, 5), (1, 5), (1, 3), (4, 23), (1, 7), (1, 3), (1, 5)]

private def fermatRangePart4 : List (ℕ × ℕ) :=
  [(3, 17), (1, 3), (5, 269), (1, 11), (1, 3), (1, 19), (2, 37), (1, 3), (2, 5), (1, 5), (1, 3),
   (1, 7), (1, 37), (1, 3), (1, 5), (3, 43), (1, 3), (3, 17), (1, 7), (1, 3), (3, 11), (5, 19483),
   (1, 3), (2, 5), (1, 5), (1, 3), (2, 7), (2, 23), (1, 3), (1, 5), (2, 11), (1, 3), (1, 7),
   (1, 23), (1, 3), (2, 17), (1, 11), (1, 3), (1, 31), (1, 5), (1, 3), (1, 17), (1, 13), (1, 3),
   (1, 5), (3, 23), (1, 3), (1, 11), (2, 5), (1, 3), (2, 23), (2, 41), (1, 3), (1, 7), (1, 5),
   (1, 3), (1, 23), (1, 41), (1, 3), (1, 5), (1, 7), (1, 3), (1, 19), (2, 5), (1, 3), (4, 23),
   (2, 29), (1, 3), (1, 13), (1, 5), (1, 3), (3, 37), (1, 29), (1, 3), (1, 5), (1, 17), (1, 3),
   (4, 109), (2, 5), (1, 3), (1, 11), (1, 7), (1, 3), (2, 5), (1, 5), (1, 3), (1, 37), (5, 463),
   (1, 3), (1, 5), (4, 19), (1, 3), (1, 17), (2, 5), (1, 3), (1, 7), (2, 7), (1, 3), (1, 41),
   (1, 5), (1, 3), (1, 29), (1, 7), (1, 3), (1, 5), (4, 11), (1, 3), (1, 13), (2, 5), (1, 3),
   (2, 7), (3, 13), (1, 3), (1, 11), (1, 5), (1, 3), (1, 7), (2, 7), (1, 3), (1, 5), (1, 13),
   (1, 3), (5, 173), (1, 7), (1, 3), (1, 23), (1, 17), (1, 3), (2, 5), (1, 5), (1, 3), (1, 31),
   (2, 19), (1, 3), (1, 5), (1, 11), (1, 3), (1, 7), (1, 19), (1, 3), (2, 11), (1, 43), (1, 3),
   (1, 17), (1, 5), (1, 3), (1, 11), (4, 19), (1, 3), (1, 5), (3, 13), (1, 3), (2, 7), (2, 5),
   (1, 3), (5, 3559), (2, 31), (1, 3), (1, 7), (1, 5), (1, 3), (5, 47), (1, 31), (1, 3), (1, 5),
   (1, 7), (1, 3), (5, 23), (1, 11), (1, 3), (2, 19), (1, 23), (1, 3), (2, 5), (1, 5), (1, 3),
   (1, 19), (1, 17), (1, 3), (1, 5), (1, 41), (1, 3), (2, 29), (2, 5), (1, 3), (1, 13), (1, 7),
   (1, 3), (1, 29), (1, 5), (1, 3), (2, 37), (2, 13), (1, 3), (1, 5), (1, 19), (1, 3), (1, 37),
   (1, 13), (1, 3), (1, 7), (1, 11), (1, 3), (2, 5), (1, 5), (1, 3), (2, 11), (1, 7), (1, 3),
   (1, 5), (4, 251), (1, 3), (1, 11), (2, 5), (1, 3), (2, 7), (5, 2713), (1, 3), (2, 5), (1, 5),
   (1, 3), (1, 7), (2, 7), (1, 3), (1, 5), (4, 31), (1, 3), (1, 43), (1, 7), (1, 3), (3, 43),
   (2, 13), (1, 3), (1, 19), (1, 5), (1, 3), (2, 7), (1, 13), (1, 3), (1, 5), (1, 23), (1, 3),
   (1, 7), (2, 5), (1, 3), (1, 11), (1, 29), (1, 3), (2, 5), (1, 5), (1, 3), (3, 11), (1, 19),
   (1, 3), (1, 5), (1, 31), (1, 3), (2, 7), (2, 5), (1, 3)]

private def fermatRangePart5 : List (ℕ × ℕ) :=
  [(5, 79), (2, 11), (1, 3), (1, 7), (1, 5), (1, 3), (5, 41), (1, 11), (1, 3), (1, 5), (1, 7),
   (1, 3), (2, 11), (2, 5), (1, 3), (1, 29), (1, 13), (1, 3), (1, 11), (1, 5), (1, 3), (4, 11),
   (4, 71), (1, 3), (1, 5), (2, 7), (1, 3), (4, 31), (2, 5), (1, 3), (1, 19), (1, 7), (1, 3),
   (2, 5), (1, 5), (1, 3), (1, 17), (2, 41), (1, 3), (1, 5), (1, 11), (1, 3), (1, 13), (1, 41),
   (1, 3), (1, 7), (2, 7), (1, 3), (1, 37), (1, 5), (1, 3), (1, 11), (1, 7), (1, 3), (1, 5),
   (1, 13), (1, 3), (1, 31), (2, 5), (1, 3), (2, 7), (1, 47), (1, 3), (2, 5), (1, 5), (1, 3),
   (1, 7), (2, 7), (1, 3), (1, 5), (1, 17), (1, 3), (1, 23), (1, 7), (1, 3), (2, 13), (3, 47),
   (1, 3), (2, 5), (1, 5), (1, 3), (1, 13), (2, 31), (1, 3), (1, 5), (1, 37), (1, 3), (1, 7),
   (1, 31), (1, 3), (2, 43), (5, 23), (1, 3), (2, 5), (1, 5), (1, 3), (1, 43), (3, 17), (1, 3),
   (1, 5), (2, 11), (1, 3), (1, 29), (2, 5), (1, 3), (5, 19), (1, 11), (1, 3), (1, 7), (1, 5),
   (1, 3), (2, 11), (2, 23), (1, 3), (1, 5), (1, 7), (1, 3), (1, 11), (1, 23), (1, 3), (1, 13),
   (1, 17), (1, 3), (2, 5), (1, 5), (1, 3), (4, 67), (2, 13), (1, 3), (1, 5), (2, 7), (1, 3),
   (2, 17), (1, 13), (1, 3), (2, 23), (1, 7), (1, 3), (1, 17), (1, 5), (1, 3), (1, 23), (3, 43),
   (1, 3), (1, 5), (3, 11), (1, 3), (4, 113), (2, 5), (1, 3), (1, 7), (2, 7), (1, 3), (2, 5),
   (1, 5), (1, 3), (3, 11), (1, 7), (1, 3), (1, 5), (1, 29), (1, 3), (5, 19), (1, 19), (1, 3),
   (2, 7), (1, 41), (1, 3), (2, 5), (1, 5), (1, 3), (1, 7), (1, 11), (1, 3), (1, 5), (2, 31),
   (1, 3), (2, 11), (1, 7), (1, 3), (6, 443), (1, 31), (1, 3), (1, 11), (1, 5), (1, 3), (2, 7),
   (1, 23), (1, 3), (1, 5), (2, 37), (1, 3), (1, 7), (2, 5), (1, 3), (2, 19), (1, 37), (1, 3),
   (1, 13), (1, 5), (1, 3), (1, 19), (1, 47), (1, 3), (1, 5), (1, 11), (1, 3), (1, 41), (2, 5),
   (1, 3), (1, 23), (1, 13), (1, 3), (1, 7), (1, 5), (1, 3), (1, 11), (2, 17), (1, 3), (1, 5),
   (1, 7), (1, 3), (3, 11), (1, 17), (1, 3), (1, 43), (7, 1069), (1, 3), (2, 5), (1, 5), (1, 3),
   (2, 13), (2, 11), (1, 3), (1, 5), (2, 7), (1, 3), (1, 13), (1, 11), (1, 3), (1, 17), (1, 7),
   (1, 3), (1, 31), (1, 5), (1, 3), (3, 19), (1, 29), (1, 3), (1, 5), (1, 13), (1, 3), (2, 19),
   (2, 5), (1, 3), (1, 7), (1, 23), (1, 3), (1, 19), (1, 5)]

private def fermatRangeWitnesses : List (ℕ × ℕ) :=
  fermatRangePart1 ++ fermatRangePart2 ++ fermatRangePart3 ++
    fermatRangePart4 ++ fermatRangePart5

private def validFermatRangeEntry (k : ℕ) (w : ℕ × ℕ) : Bool :=
  let (n, d) := w
  decide (1 ≤ n ∧ n ≤ 7 ∧ 1 < d) &&
    decide (if n ≤ 4 then d < 2 ^ (2 ^ n) + (2 * k + 1) else d < 2 ^ 32) &&
    ((powMod 2 (2 ^ n) d + (2 * k + 1)) % d == 0)

private def allIndexed (P : ℕ → ℕ × ℕ → Bool) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | k, x :: xs => P k x && allIndexed P (k + 1) xs

private theorem allIndexed_getElem {P : ℕ → ℕ × ℕ → Bool} {L : List (ℕ × ℕ)} {k₀ : ℕ}
    (h : allIndexed P k₀ L = true) {i : ℕ} (hi : i < L.length) :
    P (k₀ + i) L[i] = true := by
  induction L generalizing k₀ i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [allIndexed, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih h.2 hi'

private theorem allIndexed_append {P : ℕ → ℕ × ℕ → Bool} {L₁ L₂ : List (ℕ × ℕ)} {k₀ : ℕ}
    (h₁ : allIndexed P k₀ L₁ = true) (h₂ : allIndexed P (k₀ + L₁.length) L₂ = true) :
    allIndexed P k₀ (L₁ ++ L₂) = true := by
  induction L₁ generalizing k₀ with
  | nil => simpa using h₂
  | cons x xs ih =>
    simp only [allIndexed, Bool.and_eq_true, List.cons_append] at h₁ ⊢
    refine ⟨h₁.1, ih h₁.2 ?_⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length] using h₂

private theorem fermatRangePart1_length : fermatRangePart1.length = 261 := by decide +kernel
private theorem fermatRangePart2_length : fermatRangePart2.length = 260 := by decide +kernel
private theorem fermatRangePart3_length : fermatRangePart3.length = 260 := by decide +kernel
private theorem fermatRangePart4_length : fermatRangePart4.length = 260 := by decide +kernel
private theorem fermatRangePart5_length : fermatRangePart5.length = 260 := by decide +kernel

private theorem fermatRangePart1_valid :
    allIndexed validFermatRangeEntry 0 fermatRangePart1 = true := by
  decide +kernel

private theorem fermatRangePart2_valid :
    allIndexed validFermatRangeEntry 261 fermatRangePart2 = true := by
  decide +kernel

private theorem fermatRangePart3_valid :
    allIndexed validFermatRangeEntry 521 fermatRangePart3 = true := by
  decide +kernel

private theorem fermatRangePart4_valid :
    allIndexed validFermatRangeEntry 781 fermatRangePart4 = true := by
  decide +kernel

private theorem fermatRangePart5_valid :
    allIndexed validFermatRangeEntry 1041 fermatRangePart5 = true := by
  decide +kernel

private theorem fermatRangeWitnesses_length : fermatRangeWitnesses.length = 1301 := by
  simp only [fermatRangeWitnesses, List.length_append, fermatRangePart1_length,
    fermatRangePart2_length, fermatRangePart3_length, fermatRangePart4_length,
    fermatRangePart5_length]

private theorem fermatRangeWitnesses_all_valid :
    allIndexed validFermatRangeEntry 0 fermatRangeWitnesses = true := by
  unfold fermatRangeWitnesses
  refine allIndexed_append
    (allIndexed_append
      (allIndexed_append
        (allIndexed_append fermatRangePart1_valid ?_) ?_) ?_) ?_
  · simpa [fermatRangePart1_length] using fermatRangePart2_valid
  · simpa [List.length_append, fermatRangePart1_length, fermatRangePart2_length] using
      fermatRangePart3_valid
  · simpa [List.length_append, fermatRangePart1_length, fermatRangePart2_length,
      fermatRangePart3_length] using fermatRangePart4_valid
  · simpa [List.length_append, fermatRangePart1_length, fermatRangePart2_length,
      fermatRangePart3_length, fermatRangePart4_length] using fermatRangePart5_valid

private theorem not_prime_of_validFermatRangeEntry {k n d : ℕ}
    (hv : validFermatRangeEntry k (n, d) = true) :
    ¬ PNat.Prime (fermatShiftFun k ⟨n, by
      simp only [validFermatRangeEntry, Bool.and_eq_true, decide_eq_true_eq] at hv
      omega⟩) := by
  simp only [validFermatRangeEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨hn1, hn7, hd1⟩, hdm⟩, hz⟩
  have hdm' : d < 2 ^ (2 ^ n) + (2 * k + 1) := by
    split_ifs at hdm with hn4
    · exact hdm
    · have h32 : 32 ≤ 2 ^ n := by
        have : (32 : ℕ) = 2 ^ 5 := by decide
        rw [this]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ 32 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h32
      omega
  have he : 2 ^ n < 2 ^ 70 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hzmod : ((2 : ZMod d) ^ (2 ^ n) + ((2 * k + 1 : ℕ) : ZMod d)) = 0 := by
    have h0 : (((powMod 2 (2 ^ n) d + (2 * k + 1) : ℕ) : ZMod d)) = 0 := by
      rw [← ZMod.natCast_mod, hz, Nat.cast_zero]
    rw [Nat.cast_add, powMod_cast he] at h0
    exact h0
  let nPos : ℕ+ := ⟨n, by omega⟩
  change ¬ (((fermatShiftFun k nPos : ℕ+) : ℕ)).Prime
  unfold fermatShiftFun
  rw [PNat.add_coe, coe_pnatElev, coe_pnatElev, PNat.val_ofNat, Nat.succPNat_coe]
  change ¬ (2 ^ (2 ^ n) + (2 * k + 1)).Prime
  exact not_prime_pow_add_of_zmod_zero hd1 hdm' hzmod

/-- The full family of shifted Fermat functions `n ↦ 2^(2^n) + 2k + 1` for `0 ≤ k ≤ 1300`
tested in Section 4 (`Mayeux_Hard_Conjecture.tex`, line 380). -/
def fermatShiftRangeFunctions : Set (ℕ+ → ℕ+) :=
  {f | ∃ k ∈ Finset.Icc 0 1300, f = fermatShiftFun k}

theorem fermatShiftRangeFunctions_subset_naturalFunctions :
    fermatShiftRangeFunctions ⊆ naturalFunctions := by
  rintro _ ⟨k, _, rfl⟩
  exact fermatShiftFun_mem_naturalFunctions k

theorem fermatTableOneFunctions_subset_fermatShiftRangeFunctions :
    fermatTableOneFunctions ⊆ fermatShiftRangeFunctions := by
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by
    have := (Finset.mem_Icc.mp hk).2; omega⟩, rfl⟩

theorem fermatTableTwoFunctions_subset_fermatShiftRangeFunctions :
    fermatTableTwoFunctions ⊆ fermatShiftRangeFunctions := by
  rintro _ ⟨k, hk, rfl⟩
  have hk' := Finset.mem_Icc.mp hk
  exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

theorem fermatShiftRangeFunctions_range_not_subset_prime
    {f : ℕ+ → ℕ+} (hf : f ∈ fermatShiftRangeFunctions) :
    ¬ (Set.range f ⊆ {p : ℕ+ | PNat.Prime p}) := by
  rcases hf with ⟨k, hk, rfl⟩
  have hk_lt : k < fermatRangeWitnesses.length := by
    have hk' := (Finset.mem_Icc.mp hk).2
    have hlen := fermatRangeWitnesses_length
    omega
  have hv := allIndexed_getElem fermatRangeWitnesses_all_valid hk_lt
  rw [zero_add] at hv
  intro hsub
  exact not_prime_of_validFermatRangeEntry hv (hsub ⟨⟨_, _⟩, rfl⟩)

end FermatTables

/-- The combined set of all experimental natural functions considered in Section 4
(`exp.png`, the prose example `n ↦ 3^(3^n) + 1`, `Fermat.png`, `Fermat2.png`, and the full
shifted Fermat range `0 ≤ k ≤ 1300`). -/
def ExperimentalFunctions : Set (ℕ+ → ℕ+) :=
  expTableFunctions ∪ {threeTowerAddOneFun} ∪ fermatShiftRangeFunctions

theorem expTableFunctions_subset_experimentalFunctions :
    expTableFunctions ⊆ ExperimentalFunctions :=
  fun _ hf ↦ Or.inl (Or.inl hf)

theorem threeTowerAddOneFun_mem_experimentalFunctions :
    threeTowerAddOneFun ∈ ExperimentalFunctions :=
  Or.inl (Or.inr rfl)

theorem fermatShiftRangeFunctions_subset_experimentalFunctions :
    fermatShiftRangeFunctions ⊆ ExperimentalFunctions :=
  fun _ hf ↦ Or.inr hf

theorem fermatTableOneFunctions_subset_experimentalFunctions :
    fermatTableOneFunctions ⊆ ExperimentalFunctions :=
  fermatTableOneFunctions_subset_fermatShiftRangeFunctions.trans
    fermatShiftRangeFunctions_subset_experimentalFunctions

theorem fermatTableTwoFunctions_subset_experimentalFunctions :
    fermatTableTwoFunctions ⊆ ExperimentalFunctions :=
  fermatTableTwoFunctions_subset_fermatShiftRangeFunctions.trans
    fermatShiftRangeFunctions_subset_experimentalFunctions

theorem experimentalFunctions_subset_naturalFunctions :
    ExperimentalFunctions ⊆ naturalFunctions := by
  rintro f ((hf | rfl) | hf)
  · exact expTableFunctions_subset_naturalFunctions hf
  · exact threeTowerAddOneFun_mem_naturalFunctions
  · exact fermatShiftRangeFunctions_subset_naturalFunctions hf

theorem experimentalFunctions_range_not_subset_prime
    {f : ℕ+ → ℕ+} (hf : f ∈ ExperimentalFunctions) :
    ¬ (Set.range f ⊆ {p : ℕ+ | PNat.Prime p}) := by
  rcases hf with (hf | rfl) | hf
  · exact expTableFunctions_range_not_subset_prime hf
  · exact threeTowerAddOneFun_range_not_subset_prime
  · exact fermatShiftRangeFunctions_range_not_subset_prime hf

end Papers.arxiv_2412_12041
