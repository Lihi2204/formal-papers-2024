module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Angel Lopez, "A Complete Congruence
   System for the Erdos-Straus Conjecture", arXiv:2404.01508, https://arxiv.org/abs/2404.01508.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Defs
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.JacobiObstruction
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.SolutionTypes
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2404_01508.Defs
public import Papers.arxiv_2404_01508.TypeA
public import Papers.arxiv_2404_01508.TypeB

import PaperLib.NumberTheory.Diophantine.EgyptianFraction.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type C Solutions, Theorem 9, Corollary 3, Conjecture 2, and Infinite Pairs

Formalization of Appendix I of Miguel Ángel López, *A Complete Congruence System for the
Erdős–Straus Conjecture* (`arXiv:2404.01508`, lines 296–335): Type C solutions
$(u v, u w n, v w n)$, their Type II classification for primes, divisibility/modular
characterization $4 d m - 1 \mid n + 4 d^2$, Theorem 9 for $n = 4 k + 1$, Corollary 3 (necessary
conditions, prime repair, and composite counterexamples), reduction of `Nat.ErdosStrausConjecture`
to `PaperConjectureTwo`, and infinite $4 s$-spaced Type B / Type C pairs. Proved under standard
Lean axioms.

## Main declarations

- `IsTypeCTriple.isErdosStrausTypeIISol`, `HasTypeC.hasErdosStrausTypeII`,
  `isTypeCTriple_of_dvd_add_four_sq`, `hasTypeC_of_dvd_add_four_sq`,
  `hasTypeC_iff_exists_dvd`, `hasTypeC_iff_exists_intModEq`, `not_hasTypeC_sq`.
- `t9_ii_of_i`, `t9_iii_of_ii`, `t9_iv_of_iii`, `t9_i_of_iv`, `t9_ii_iff_intModEq`,
  `t9_equivalences`, `t9_witness_five`, `t9_witness_2521`.
- `cor3_necessary_of_hasTypeC`, `cor3_prime_modulus`, `cor3_prime_modulus_dvd`,
  `cor3_counterexample_no_roots`, `cor3_counterexample_four_roots`.
- `paperConjectureTwo_hasTypeA_or_hasTypeB_or_hasTypeC`,
  `paperConjectureTwo_hasThreeTermEgyptianRep`, `paperConjectureTwo_imp_erdosStrausConjecture`,
  `paperConjectureOne_imp_erdosStrausConjecture_via_two`.
- `polyP_one_succ_pos`, `polyS_one_succ_pos`, `hasTypeB_toNat_polyP_one_succ`,
  `hasTypeC_toNat_polyS_one_succ`, `infinite_four_mul_pairs`.

## Source correspondence

- `main.tex` (Appendix I, lines 296–335):
  - Theorem 9 (`\label{T9}`, lines 300–323): `t9_ii_of_i`, `t9_iii_of_ii`, `t9_iv_of_iii`,
    `t9_i_of_iv`, `t9_ii_iff_intModEq`, `t9_equivalences`, `t9_witness_five`, `t9_witness_2521`.
  - Corollary 3 (lines 325–327): `cor3_necessary_of_hasTypeC`, `cor3_prime_modulus`,
    `cor3_prime_modulus_dvd`, `cor3_counterexample_no_roots`, `cor3_counterexample_four_roots`.
  - Conjecture 2 (lines 331–333): `paperConjectureTwo_hasTypeA_or_hasTypeB_or_hasTypeC`,
    `paperConjectureTwo_hasThreeTermEgyptianRep`, `paperConjectureTwo_imp_erdosStrausConjecture`.
  - Infinite $4 s$-spaced pairs (line 335): `polyP_one_succ_pos`, `polyS_one_succ_pos`,
    `hasTypeB_toNat_polyP_one_succ`, `hasTypeC_toNat_polyS_one_succ`, `infinite_four_mul_pairs`.

## Formalization Notes

- **Appendix I, Corollary 3 (`main.tex`, lines 325–327,
  `arXiv:2404.01508`)**: Claims that if $n = 4 k + 1$ is a non-square modulo $4 u - 1$, then
  $-n \equiv x^2 \pmod{4 u - 1}$ admits two solutions $\{x_0, 4 u - 1 - x_0\}$ with the even half
  dividing $u$ whenever a Type C solution exists. Both claims require primality of $4 u - 1$
  (repaired in `cor3_prime_modulus`): for $u = 4$ ($4 u - 1 = 15$), prime $n = 13$ is coprime to
  $15$ and a non-square in `ZMod 15` yet `-13` has zero roots (`cor3_counterexample_no_roots`),
  while prime $n = 29$ has Type C triple `(2, 4, 2)` (`2 * 2 = 4`) yet $x^2 \equiv -29 \pmod{15}$
  has four roots `{1, 4, 11, 14}` and `¬ (14 / 2 ∣ 4)` (`cor3_counterexample_four_roots`).
-/

public section

namespace Papers.arxiv_2404_01508

open Nat PaperLib

private lemma dvd_add_four_sq_iff_intModEq (n d m : ℕ) :
    4 * d * m - 1 ∣ n + 4 * d ^ 2 ↔
      (-(n : ℤ)) ≡ 4 * (d : ℤ) ^ 2 [ZMOD ((4 * d * m - 1 : ℕ) : ℤ)] := by
  rw [← Int.natCast_dvd_natCast, Int.modEq_iff_dvd]
  have heq : 4 * (d : ℤ) ^ 2 - -(n : ℤ) = ((n + 4 * d ^ 2 : ℕ) : ℤ) := by push_cast; ring
  rw [heq]

private lemma coprime_four_mul_sub_one_of_dvd_add_four_sq {n d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdvd : 4 * d * m - 1 ∣ n + 4 * d ^ 2) :
    IsCoprime (n : ℤ) ((4 * d * m - 1 : ℕ) : ℤ) := by
  set M := 4 * d * m - 1
  have hM_add : M + 1 = 4 * d * m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hcop_dm : M.Coprime (4 * d) := Nat.dvd_one.mp
    ((Nat.dvd_add_right (Nat.gcd_dvd_left M (4 * d))).mp
      (hM_add ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right M (4 * d)) m))
  have hcop_sq : M.Coprime (4 * d ^ 2) := (hcop_dm.pow_right 2).coprime_dvd_right ⟨4, by ring⟩
  have hcop_n : M.Coprime n := Nat.dvd_one.mp (hcop_sq.gcd_eq_one ▸ Nat.dvd_gcd
    (Nat.gcd_dvd_left M n) ((Nat.dvd_add_right (Nat.gcd_dvd_right M n)).mp
      ((Nat.gcd_dvd_left M n).trans hdvd)))
  exact Int.isCoprime_iff_gcd_eq_one.mpr hcop_n.symm

private lemma dvd_add_four_sq_of_isTypeCTriple {n d v m : ℕ} (hct : IsTypeCTriple n d v m) :
    4 * d * m - 1 ∣ n + 4 * d ^ 2 := by
  obtain ⟨_, hd, _, hm, heq⟩ := isTypeCTriple_iff_eq.mp hct
  set M := 4 * d * m - 1
  have hM_add : M + 1 = 4 * d * m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hv_M : v * M = d + n * m := Nat.add_right_cancel (by
    calc v * M + v = v * (M + 1) := by ring
      _ = 4 * d * v * m := by rw [hM_add]; ring
      _ = (d + n * m) + v := by rw [heq]; ring)
  have hsum : (n + 4 * d ^ 2) + n * M = (4 * d * v) * M := by
    calc (n + 4 * d ^ 2) + n * M = n * (M + 1) + 4 * d ^ 2 := by ring
      _ = 4 * d * (d + n * m) := by rw [hM_add]; ring
      _ = (4 * d * v) * M := by rw [← hv_M]; ring
  exact (Nat.dvd_add_left (dvd_mul_left M n)).mp (hsum.symm ▸ dvd_mul_left M _)

private lemma two_mul_sq_zmod_eq_neg_of_dvd {n d M : ℕ} (hdvd : M ∣ n + 4 * d ^ 2) :
    ((2 * d : ℕ) : ZMod M) ^ 2 = -(n : ZMod M) := by
  have hcast : ((n + 4 * d ^ 2 : ℕ) : ZMod M) = 0 :=
    (ZMod.natCast_eq_zero_iff (n + 4 * d ^ 2) M).mpr hdvd
  calc ((2 * d : ℕ) : ZMod M) ^ 2
      = ((n + 4 * d ^ 2 : ℕ) : ZMod M) - (n : ZMod M) := by push_cast; ring
    _ = -(n : ZMod M) := by rw [hcast, zero_sub]

/-! ### 1. Type C Classification and Divisibility Characterization -/

/-- Every Type C triple `(u, v, w)` for a prime `p` produces a Type II Erdős–Straus solution
`(u * v, u * w * p, v * w * p)`. -/
theorem IsTypeCTriple.isErdosStrausTypeIISol {p u v w : ℕ} (hp : p.Prime)
    (h : IsTypeCTriple p u v w) :
    Nat.IsErdosStrausTypeIISol p (u * v) (u * w * p) (v * w * p) := by
  have hnot : ¬ p ∣ u * v := fun hpx ↦
    h.sol.not_all_dvd ⟨hpx, dvd_mul_left p (u * w), dvd_mul_left p (v * w)⟩
  exact Nat.isErdosStrausTypeIISol_iff.mpr ⟨h.sol, hp.coprime_iff_not_dvd.mpr hnot,
    Nat.gcd_eq_left (dvd_mul_left p (u * w)), Nat.gcd_eq_left (dvd_mul_left p (v * w))⟩

/-- Every prime admitting a Type C solution admits a sorted Type II Erdős–Straus solution. -/
theorem HasTypeC.hasErdosStrausTypeII {p : ℕ} (hp : p.Prime) (h : HasTypeC p) :
    Nat.HasErdosStrausTypeII p := by
  obtain ⟨u, v, w, hct⟩ := hasTypeC_iff.mp h
  rcases le_total u v with huv | hvu
  · have hII := hct.isErdosStrausTypeIISol hp
    exact Nat.hasErdosStrausTypeII_iff.mpr ⟨u * v, u * w * p, v * w * p, hII.lt_y.le,
      Nat.mul_le_mul_right p (Nat.mul_le_mul_right w huv), hII⟩
  · have hII := hct.swap_uv.isErdosStrausTypeIISol hp
    exact Nat.hasErdosStrausTypeII_iff.mpr ⟨v * u, v * w * p, u * w * p, hII.lt_y.le,
      Nat.mul_le_mul_right p (Nat.mul_le_mul_right w hvu), hII⟩

/-- Constructive Type C witness from `4 * d * m - 1 ∣ n + 4 * d ^ 2` for any `n > 0`. -/
theorem isTypeCTriple_of_dvd_add_four_sq {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (hdvd : 4 * d * m - 1 ∣ n + 4 * d ^ 2) :
    IsTypeCTriple n d ((d + n * m) / (4 * d * m - 1)) m := by
  set M := 4 * d * m - 1
  have hM_add : M + 1 = 4 * d * m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hsum : (d + n * m) + d * M = m * (n + 4 * d ^ 2) := by
    calc (d + n * m) + d * M = d * (M + 1) + n * m := by ring
      _ = m * (n + 4 * d ^ 2) := by rw [hM_add]; ring
  have hM_dvd : M ∣ d + n * m :=
    (Nat.dvd_add_left (dvd_mul_left M d)).mp (hsum.symm ▸ hdvd.mul_left m)
  set v := (d + n * m) / M
  have hv_mul : v * M = d + n * m := Nat.div_mul_cancel hM_dvd
  have hv_pos : 0 < v := Nat.pos_of_mul_pos_right (hv_mul.symm ▸ Nat.add_pos_left hd (n * m))
  have heq : 4 * d * v * m = d + v + n * m := by
    calc 4 * d * v * m = v * (M + 1) := by rw [hM_add]; ring
      _ = d + v + n * m := by rw [mul_add, mul_one, hv_mul]; ring
  exact isTypeCTriple_iff_eq.mpr ⟨hn, hd, hv_pos, hm, heq⟩

/-- Constructive `HasTypeC` witness from `4 * d * m - 1 ∣ n + 4 * d ^ 2` for any `n > 0`. -/
theorem hasTypeC_of_dvd_add_four_sq {n d m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (hdvd : 4 * d * m - 1 ∣ n + 4 * d ^ 2) : HasTypeC n :=
  (isTypeCTriple_of_dvd_add_four_sq hn hd hm hdvd).hasTypeC

/-- Divisibility characterization of `HasTypeC n` for every `n > 0`. -/
theorem hasTypeC_iff_exists_dvd {n : ℕ} (hn : 0 < n) :
    HasTypeC n ↔ ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ 4 * d * m - 1 ∣ n + 4 * d ^ 2 := by
  rw [hasTypeC_iff]
  exact ⟨fun ⟨d, _, m, hct⟩ ↦ ⟨d, m, hct.pos_u, hct.pos_w, dvd_add_four_sq_of_isTypeCTriple hct⟩,
    fun ⟨d, m, hd, hm, hdvd⟩ ↦
      ⟨d, (d + n * m) / (4 * d * m - 1), m, isTypeCTriple_of_dvd_add_four_sq hn hd hm hdvd⟩⟩

/-- Congruence characterization of `HasTypeC n` modulo `4 * d * m - 1` for every `n > 0`. -/
theorem hasTypeC_iff_exists_intModEq {n : ℕ} (hn : 0 < n) :
    HasTypeC n ↔
      ∃ d m : ℕ, 0 < d ∧ 0 < m ∧
        (-(n : ℤ)) ≡ 4 * (d : ℤ) ^ 2 [ZMOD ((4 * d * m - 1 : ℕ) : ℤ)] := by
  rw [hasTypeC_iff_exists_dvd hn]
  exact exists₂_congr fun d m ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    dvd_add_four_sq_iff_intModEq n d m

/-- No perfect square `s ^ 2` admits a Type C solution. -/
theorem not_hasTypeC_sq (s : ℕ) : ¬ HasTypeC (s ^ 2) := by
  intro h
  obtain ⟨d, m, hd, hm, hdvd⟩ := (hasTypeC_iff_exists_dvd h.pos).mp h
  have hcop := coprime_four_mul_sub_one_of_dvd_add_four_sq hd hm hdvd
  have h2d_sq := two_mul_sq_zmod_eq_neg_of_dvd hdvd
  have hneg_sq : IsSquare ((-((s ^ 2 : ℕ) : ℤ) : ℤ) : ZMod (4 * d * m - 1)) :=
    ⟨((2 * d : ℕ) : ZMod (4 * d * m - 1)),
      by simpa only [Int.cast_neg, Int.cast_natCast, sq] using h2d_sq.symm⟩
  have hsq : IsSquare (((s ^ 2 : ℕ) : ℤ) : ZMod (4 * d * m - 1)) :=
    ⟨(s : ZMod (4 * d * m - 1)), by push_cast; ring⟩
  have hdm : 4 * d * m - 1 = 4 * (d * m) - 1 := by ring
  rw [hdm] at hcop hneg_sq hsq
  exact Nat.not_isSquare_zmod_four_mul_sub_one_of_neg_isSquare (Nat.mul_pos hd hm) hcop hneg_sq hsq

/-! ### 2. Theorem 9: Four-Way Equivalence for `n = 4 * k + 1` -/

/-- Theorem 9 `(i) → (ii)`: any polynomial representation `4 * k + 1 = R(x₀, 1, t₀, z₀)` with
`x₀, z₀, t₀ ≥ 0` yields `d, m > 0` satisfying `4 * d * m - 1 ∣ (4 * k + 1) + 4 * d ^ 2`. -/
theorem t9_ii_of_i (k : ℕ) :
    (∃ x₀ z₀ t₀ : ℤ, 0 ≤ x₀ ∧ 0 ≤ z₀ ∧ 0 ≤ t₀ ∧ (4 * k + 1 : ℤ) = polyR x₀ 1 t₀ z₀) →
      ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ 4 * d * m - 1 ∣ (4 * k + 1) + 4 * d ^ 2 := by
  rintro ⟨x₀, z₀, t₀, hx₀, hz₀, ht₀, hR⟩
  have ⟨hx_pos, _, hz_pos⟩ := pos_of_polyR_pos (hR ▸ by positivity) hx₀ zero_le_one ht₀ hz₀
  set d := x₀.toNat; set m := z₀.toNat
  have h1 : 1 ≤ 4 * d * m :=
    Nat.one_le_iff_ne_zero.mpr (by positivity [Int.lt_toNat.mpr hx_pos, Int.lt_toNat.mpr hz_pos])
  have hdvd_Z : ((4 * d * m - 1 : ℕ) : ℤ) ∣ (((4 * k + 1) + 4 * d ^ 2 : ℕ) : ℤ) := by
    refine ⟨3 + 4 * t₀, ?_⟩
    rw [polyR_def] at hR; rw [Int.ofNat_sub h1]; push_cast
    rw [Int.toNat_of_nonneg hx₀, Int.toNat_of_nonneg hz₀]; linarith
  exact ⟨d, m, Int.lt_toNat.mpr hx_pos, Int.lt_toNat.mpr hz_pos, Int.natCast_dvd_natCast.mp hdvd_Z⟩

/-- Theorem 9 `(ii) → (iii)`: divisibility `4 * d * m - 1 ∣ (4 * k + 1) + 4 * d ^ 2` produces a
Type C solution for `4 * k + 1`. -/
theorem t9_iii_of_ii (k : ℕ) :
    (∃ d m : ℕ, 0 < d ∧ 0 < m ∧ 4 * d * m - 1 ∣ (4 * k + 1) + 4 * d ^ 2) →
      HasTypeC (4 * k + 1) :=
  fun ⟨_, _, hd, hm, hdvd⟩ ↦ hasTypeC_of_dvd_add_four_sq (Nat.succ_pos (4 * k)) hd hm hdvd

/-- Theorem 9 `(iii) → (iv)`: any Type C solution for `4 * k + 1` produces `t ≥ 0` and positive
`a, b` with `a * b = k + 1 + t` and `3 + 4 * t ∣ a + b`. -/
theorem t9_iv_of_iii (k : ℕ) :
    HasTypeC (4 * k + 1) →
      ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = k + 1 + t ∧ 3 + 4 * t ∣ a + b := by
  intro h
  obtain ⟨u, v, w, hct⟩ := hasTypeC_iff.mp h
  obtain ⟨_, hu, _, hw, heq⟩ := isTypeCTriple_iff_eq.mp hct
  have heq_Z : 4 * (u : ℤ) * v * w = u + v + (4 * k + 1) * w := by exact_mod_cast heq
  have hd_mul_Z : ((u : ℤ) * v - k) * (4 * (u : ℤ) * w - 1) = (k : ℤ) + (u : ℤ) ^ 2 + u * w :=
    calc ((u : ℤ) * v - k) * (4 * (u : ℤ) * w - 1)
        = u * (4 * (u : ℤ) * v * w) - u * v - 4 * k * u * w + k := by ring
      _ = (k : ℤ) + (u : ℤ) ^ 2 + u * w := by rw [heq_Z]; ring
  have hM_pos_Z : (0 : ℤ) < 4 * (u : ℤ) * w - 1 :=
    by linarith [show (1 : ℤ) ≤ u * w by exact_mod_cast Nat.mul_pos hu hw]
  have hd_pos_Z : (0 : ℤ) < (u : ℤ) * v - k := by
    by_contra hle
    have hnp := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hM_pos_Z.le
    have hrhs : (0 : ℤ) < (k : ℤ) + (u : ℤ) ^ 2 + u * w := by positivity
    linarith
  have hk_lt_uv : k < u * v := by exact_mod_cast (sub_pos.mp hd_pos_Z)
  set t := u * v - k - 1
  have ht_Z : (t : ℤ) + 1 = (u : ℤ) * v - k := by omega
  have hid_Z : (u : ℤ) * ((w : ℤ) * (3 + 4 * t) - u) = (k : ℤ) + 1 + t :=
    calc (u : ℤ) * ((w : ℤ) * (3 + 4 * t) - u)
        = (t + 1) * (4 * (u : ℤ) * w - 1) + (t + 1) - u * w - u ^ 2 := by ring
      _ = (k + (u : ℤ) ^ 2 + u * w) + (t + 1) - u * w - u ^ 2 := by rw [ht_Z, hd_mul_Z]
      _ = (k : ℤ) + 1 + t := by ring
  have hb_pos_Z : (0 : ℤ) < (w : ℤ) * (3 + 4 * t) - u := by
    by_contra hle
    have hnp := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg u) (not_lt.mp hle)
    have hrhs : (0 : ℤ) < (k : ℤ) + 1 + t := by positivity
    linarith
  have hlt_uw : u < w * (3 + 4 * t) :=
    by exact_mod_cast (show (u : ℤ) < (w : ℤ) * (3 + 4 * (t : ℤ)) by linarith)
  set b := w * (3 + 4 * t) - u
  have hb_Z : (b : ℤ) = (w : ℤ) * (3 + 4 * t) - u := by
    have hZ : (b : ℤ) + u = (w : ℤ) * (3 + 4 * t) := by exact_mod_cast Nat.sub_add_cancel hlt_uw.le
    linarith
  have hab_mul : u * b = k + 1 + t :=
    by exact_mod_cast (show (u : ℤ) * b = (k : ℤ) + 1 + t by rw [hb_Z]; exact hid_Z)
  exact ⟨t, u, b, hu, by omega, hab_mul, ⟨w, by rw [Nat.add_sub_of_le hlt_uw.le, Nat.mul_comm]⟩⟩

/-- Theorem 9 `(iv) → (i)`: any `t ≥ 0` and positive `a, b` with `a * b = k + 1 + t` and
`3 + 4 * t ∣ a + b` yield nonnegative integers `(x₀, z₀, t₀)` with
`(4 * k + 1 : ℤ) = polyR x₀ 1 t₀ z₀`. -/
theorem t9_i_of_iv (k : ℕ) :
    (∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = k + 1 + t ∧ 3 + 4 * t ∣ a + b) →
      ∃ x₀ z₀ t₀ : ℤ, 0 ≤ x₀ ∧ 0 ≤ z₀ ∧ 0 ≤ t₀ ∧ (4 * k + 1 : ℤ) = polyR x₀ 1 t₀ z₀ := by
  rintro ⟨t, a, b, -, -, hab_mul, hab_dvd⟩
  set w := (a + b) / (3 + 4 * t)
  have hw_Z : (w : ℤ) * (3 + 4 * t) = a + b := by exact_mod_cast Nat.div_mul_cancel hab_dvd
  have hab_Z : (a : ℤ) * b = k + 1 + t := by exact_mod_cast hab_mul
  refine ⟨(a : ℤ), (w : ℤ), (t : ℤ), Int.natCast_nonneg a, Int.natCast_nonneg w,
    Int.natCast_nonneg t, ?_⟩
  rw [polyR_def]
  calc (4 * (k : ℤ) + 1 : ℤ) = 4 * ((a : ℤ) * b) - (3 + 4 * t) := by rw [hab_Z]; ring
    _ = 4 * (a : ℤ) * (w * (3 + 4 * t)) - (3 + 4 * t) - 4 * a ^ 2 := by rw [hw_Z]; ring
    _ = (4 * (a : ℤ) * 1 * w - 1) * (3 + 4 * t) - 4 * a ^ 2 * 1 := by ring

/-- Equivalence between the divisibility form and integer-congruence form of Theorem 9 `(ii)`. -/
theorem t9_ii_iff_intModEq (k : ℕ) :
    (∃ d m : ℕ, 0 < d ∧ 0 < m ∧ 4 * d * m - 1 ∣ (4 * k + 1) + 4 * d ^ 2) ↔
      ∃ d m : ℕ, 0 < d ∧ 0 < m ∧
        (-(4 * k + 1 : ℤ)) ≡ 4 * (d : ℤ) ^ 2 [ZMOD ((4 * d * m - 1 : ℕ) : ℤ)] :=
  exists₂_congr fun d m ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    by simpa using dvd_add_four_sq_iff_intModEq (4 * k + 1) d m

/-- Full four-way equivalence of Theorem 9 (`(i)`–`(iv)`) for every `k : ℕ` (`n = 4 * k + 1`). -/
theorem t9_equivalences (k : ℕ) :
    let P1 := ∃ x₀ z₀ t₀ : ℤ, 0 ≤ x₀ ∧ 0 ≤ z₀ ∧ 0 ≤ t₀ ∧ (4 * k + 1 : ℤ) = polyR x₀ 1 t₀ z₀
    let P2 := ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ 4 * d * m - 1 ∣ (4 * k + 1) + 4 * d ^ 2
    let P3 := HasTypeC (4 * k + 1)
    let P4 := ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = k + 1 + t ∧ 3 + 4 * t ∣ a + b
    (P1 ↔ P2) ∧ (P2 ↔ P3) ∧ (P3 ↔ P4) ∧ (P1 ↔ P3) ∧ (P1 ↔ P4) ∧ (P2 ↔ P4) := by
  intro P1 P2 P3 P4
  have e12 : P1 ↔ P2 := ⟨t9_ii_of_i k, fun h ↦ t9_i_of_iv k (t9_iv_of_iii k (t9_iii_of_ii k h))⟩
  have e23 : P2 ↔ P3 := ⟨t9_iii_of_ii k, fun h ↦ t9_ii_of_i k (t9_i_of_iv k (t9_iv_of_iii k h))⟩
  have e34 : P3 ↔ P4 := ⟨t9_iv_of_iii k, fun h ↦ t9_iii_of_ii k (t9_ii_of_i k (t9_i_of_iv k h))⟩
  exact ⟨e12, e23, e34, e12.trans e23, e12.trans (e23.trans e34), e23.trans e34⟩

/-- Joint non-vacuity witness for Theorem 9 at `n = 5` (`k = 1`). -/
theorem t9_witness_five :
    polyS 1 1 0 = 5 ∧ (5 : ℤ) = polyR 1 1 0 1 ∧
      4 * 1 * 1 - 1 ∣ 5 + 4 * 1 ^ 2 ∧
      (-(5 : ℤ)) ≡ 4 * (1 : ℤ) ^ 2 [ZMOD ((4 * 1 * 1 - 1 : ℕ) : ℤ)] ∧
      IsTypeCTriple 5 1 2 1 ∧ 1 * 2 = 1 + 1 + 0 ∧ 3 + 4 * 0 ∣ 1 + 2 :=
  ⟨by rw [polyS_eq]; norm_num, by rw [polyR_def]; norm_num, ⟨3, by norm_num⟩,
    Int.modEq_iff_dvd.mpr ⟨3, by norm_num⟩, isTypeCTriple_five, rfl, ⟨1, by norm_num⟩⟩

/-- Joint non-vacuity witness for Theorem 9 at `n = 2521` (`k = 630`, `d = 4`, `m = 3`). -/
theorem t9_witness_2521 :
    4 * 630 + 1 = 2521 ∧ polyS 4 3 13 = 2521 ∧ (2521 : ℤ) = polyR 4 1 13 3 ∧
      4 * 4 * 3 - 1 ∣ 2521 + 4 * 4 ^ 2 ∧
      (-(2521 : ℤ)) ≡ 4 * (4 : ℤ) ^ 2 [ZMOD ((4 * 4 * 3 - 1 : ℕ) : ℤ)] ∧
      IsTypeCTriple 2521 4 161 3 ∧ HasTypeC 2521 ∧
      4 * 161 = 630 + 1 + 13 ∧ 3 + 4 * 13 ∣ 4 + 161 := by
  have htriple : IsTypeCTriple 2521 4 161 3 := by rw [isTypeCTriple_iff_eq]; decide
  exact ⟨rfl, by rw [polyS_eq]; norm_num, by rw [polyR_def]; norm_num, ⟨55, by norm_num⟩,
    Int.modEq_iff_dvd.mpr ⟨55, by norm_num⟩, htriple, htriple.hasTypeC, rfl, ⟨3, by norm_num⟩⟩

/-! ### 3. Corollary 3: Necessary Conditions, Prime Repair, and Composite Counterexamples -/

/-- Necessary conditions of Corollary 3 derived from `HasTypeC (4 * k + 1)`: taking `u = d * m`
and `x₀ = 2 * d` gives `jacobiSym (-1) (4 * u - 1) = -1`, coprimality, nonsquareness of
`4 * k + 1`, squareness of `-(4 * k + 1)`, complementary roots `x₀` and `4 * u - 1 - x₀` of
opposite parity, and `(x₀ / 2) ∣ u`. -/
theorem cor3_necessary_of_hasTypeC {k : ℕ} (h : HasTypeC (4 * k + 1)) :
    ∃ u : ℕ, 0 < u ∧
      jacobiSym (-1) (4 * u - 1) = -1 ∧
      IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * u - 1 : ℕ) : ℤ) ∧
      ¬ IsSquare ((4 * k + 1 : ℕ) : ZMod (4 * u - 1)) ∧
      IsSquare (-((4 * k + 1 : ℕ) : ZMod (4 * u - 1))) ∧
      ∃ x₀ : ℕ, 0 < x₀ ∧ x₀ < 4 * u - 1 ∧
        ((x₀ : ZMod (4 * u - 1)) ^ 2 = -((4 * k + 1 : ℕ) : ZMod (4 * u - 1))) ∧
        (((4 * u - 1 - x₀ : ℕ) : ZMod (4 * u - 1)) ^ 2 =
          -((4 * k + 1 : ℕ) : ZMod (4 * u - 1))) ∧
        Even x₀ ∧ Odd (4 * u - 1 - x₀) ∧ (x₀ / 2) ∣ u := by
  obtain ⟨d, m, hd, hm, hdvd⟩ := (hasTypeC_iff_exists_dvd (Nat.succ_pos (4 * k))).mp h
  set u := d * m
  have hu : 0 < u := Nat.mul_pos hd hm
  have h4dm : 4 * d * m - 1 = 4 * u - 1 := by dsimp only [u]; ring
  rw [h4dm] at hdvd
  have hcop : IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * u - 1 : ℕ) : ℤ) :=
    h4dm ▸ coprime_four_mul_sub_one_of_dvd_add_four_sq hd hm (h4dm ▸ hdvd)
  have hx₀_sq := two_mul_sq_zmod_eq_neg_of_dvd hdvd
  have hneg_sq : IsSquare (-((4 * k + 1 : ℕ) : ZMod (4 * u - 1))) :=
    ⟨((2 * d : ℕ) : ZMod (4 * u - 1)), by rw [← hx₀_sq, sq]⟩
  have hnsq : ¬ IsSquare ((4 * k + 1 : ℕ) : ZMod (4 * u - 1)) := by
    have hneg_int : IsSquare ((-((4 * k + 1 : ℕ) : ℤ) : ℤ) : ZMod (4 * u - 1)) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using hneg_sq
    simpa only [Int.cast_natCast] using
      Nat.not_isSquare_zmod_four_mul_sub_one_of_neg_isSquare hu hcop hneg_int
  have hdm : d ≤ u := Nat.le_mul_of_pos_right d hm
  have hx₀_lt : 2 * d < 4 * u - 1 := by omega
  have hcomp_sq : ((4 * u - 1 - 2 * d : ℕ) : ZMod (4 * u - 1)) ^ 2 =
      -((4 * k + 1 : ℕ) : ZMod (4 * u - 1)) := by
    rw [Nat.cast_sub hx₀_lt.le, ZMod.natCast_self, zero_sub, neg_sq, hx₀_sq]
  have hcomp_odd : Odd (4 * u - 1 - 2 * d) := by
    have hM_odd := Nat.odd_four_mul_sub_one hu
    rw [Nat.odd_iff] at hM_odd ⊢; omega
  exact ⟨u, hu, Nat.jacobiSym_neg_one_four_mul_sub_one hu, hcop, hnsq, hneg_sq,
    2 * d, by omega, hx₀_lt, hx₀_sq, hcomp_sq, ⟨d, by ring⟩, hcomp_odd,
    ⟨m, by rw [Nat.mul_div_right d (by decide : 0 < 2)]⟩⟩

/-- Prime-modulus repair of Corollary 3: when `(4 * u - 1).Prime` and
`¬ IsSquare (n : ZMod (4 * u - 1))`, `-n` is a square modulo `4 * u - 1` with exactly two
complementary solutions `{x₀, 4 * u - 1 - x₀}` (`Even x₀`, `Odd (4 * u - 1 - x₀)`) in
`[0, 4 * u - 2]`, and for any `IsTypeCTriple n d v m` with `u = d * m`, every even root `y`
satisfies `(y / 2) ∣ u`. -/
theorem cor3_prime_modulus {n u : ℕ} (hp : (4 * u - 1).Prime)
    (hnsq : ¬ IsSquare ((n : ℕ) : ZMod (4 * u - 1))) :
    IsSquare (-(n : ZMod (4 * u - 1))) ∧
      (∃ x₀ : ℕ, 0 < x₀ ∧ x₀ < 4 * u - 1 ∧ Even x₀ ∧ Odd (4 * u - 1 - x₀) ∧
        (x₀ : ZMod (4 * u - 1)) ^ 2 = -(n : ZMod (4 * u - 1)) ∧
        ((4 * u - 1 - x₀ : ℕ) : ZMod (4 * u - 1)) ^ 2 = -(n : ZMod (4 * u - 1)) ∧
        (∀ y : ℕ, y < 4 * u - 1 →
          (y : ZMod (4 * u - 1)) ^ 2 = -(n : ZMod (4 * u - 1)) →
          y = x₀ ∨ y = 4 * u - 1 - x₀)) ∧
      (∀ d v m : ℕ, u = d * m → IsTypeCTriple n d v m →
        ∀ y : ℕ, y < 4 * u - 1 → (y : ZMod (4 * u - 1)) ^ 2 = -(n : ZMod (4 * u - 1)) →
          Even y → y / 2 ∣ u) := by
  have hu : 0 < u := by
    by_contra hu0; obtain rfl : u = 0 := by omega
    exact hp.ne_zero (by decide)
  set q := 4 * u - 1
  have hfact : Fact q.Prime := ⟨hp⟩
  have hq_odd : Odd q := Nat.odd_four_mul_sub_one hu
  have hn_ne : (n : ZMod q) ≠ 0 := fun h0 ↦ hnsq ⟨0, by rw [h0, mul_zero]⟩
  have hneg_ne : ((-(n : ℤ) : ℤ) : ZMod q) ≠ 0 := by push_cast; exact neg_ne_zero.mpr hn_ne
  have hleg_n : legendreSym q (n : ℤ) = -1 :=
    (legendreSym.eq_neg_one_iff q).mpr (by simpa using hnsq)
  have hleg_neg1 : legendreSym q (-1 : ℤ) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, Nat.jacobiSym_neg_one_four_mul_sub_one hu]
  have hleg_neg : legendreSym q (-(n : ℤ)) = 1 := by
    rw [show (-(n : ℤ)) = (-1 : ℤ) * (n : ℤ) by ring, legendreSym.mul, hleg_neg1, hleg_n]
    norm_num
  have hsq_neg : IsSquare (-(n : ZMod q)) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using (legendreSym.eq_one_iff q hneg_ne).mp hleg_neg
  obtain ⟨r, hr⟩ := hsq_neg
  set x₁ := r.val
  have hx₁_lt : x₁ < q := ZMod.val_lt r
  have hx₁_sq : (x₁ : ZMod q) ^ 2 = -(n : ZMod q) := by rw [ZMod.natCast_zmod_val r, sq, ← hr]
  have hx₁_pos : 0 < x₁ := by
    by_contra hx0; have hx_eq : x₁ = 0 := by omega
    rw [hx_eq, Nat.cast_zero, zero_pow (by decide)] at hx₁_sq
    exact hn_ne (neg_eq_zero.mp hx₁_sq.symm)
  have hpair_eq : ∀ x₀ : ℕ, x₀ < q → (x₀ : ZMod q) ^ 2 = -(n : ZMod q) →
      ∀ y : ℕ, y < q → (y : ZMod q) ^ 2 = -(n : ZMod q) → y = x₀ ∨ y = q - x₀ := by
    intro x₀ hx₀_lt hx₀_sq y hy_lt hy_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy_sq.trans hx₀_sq.symm) with heq | hneg
    · left; have hv := congr_arg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hy_lt, ZMod.val_natCast_of_lt hx₀_lt] at hv
    · right
      have hcomp_lt : q - x₀ < q := by
        by_contra hx0; obtain rfl : x₀ = 0 := by omega
        rw [Nat.cast_zero, zero_pow (by decide)] at hx₀_sq
        exact hn_ne (neg_eq_zero.mp hx₀_sq.symm)
      have hcomp_cast : ((q - x₀ : ℕ) : ZMod q) = -(x₀ : ZMod q) := by
        rw [Nat.cast_sub hx₀_lt.le, ZMod.natCast_self, zero_sub]
      rw [← hcomp_cast] at hneg
      have hv := congr_arg ZMod.val hneg
      rwa [ZMod.val_natCast_of_lt hy_lt, ZMod.val_natCast_of_lt hcomp_lt] at hv
  have hroot_exists : ∃ x₀ : ℕ, 0 < x₀ ∧ x₀ < q ∧ Even x₀ ∧ Odd (q - x₀) ∧
      (x₀ : ZMod q) ^ 2 = -(n : ZMod q) ∧
      ((q - x₀ : ℕ) : ZMod q) ^ 2 = -(n : ZMod q) ∧
      (∀ y : ℕ, y < q → (y : ZMod q) ^ 2 = -(n : ZMod q) → y = x₀ ∨ y = q - x₀) := by
    have hcomp_sq : ((q - x₁ : ℕ) : ZMod q) ^ 2 = -(n : ZMod q) := by
      rw [Nat.cast_sub hx₁_lt.le, ZMod.natCast_self, zero_sub, neg_sq, hx₁_sq]
    rcases Nat.even_or_odd x₁ with hx₁_even | hx₁_odd
    · have hcomp_odd : Odd (q - x₁) := by
        rw [Nat.odd_iff] at hq_odd ⊢; rw [Nat.even_iff] at hx₁_even; omega
      exact ⟨x₁, hx₁_pos, hx₁_lt, hx₁_even, hcomp_odd, hx₁_sq, hcomp_sq,
        hpair_eq x₁ hx₁_lt hx₁_sq⟩
    · have hx₂_even : Even (q - x₁) := by
        rw [Nat.odd_iff] at hq_odd hx₁_odd; rw [Nat.even_iff]; omega
      exact ⟨q - x₁, by omega, by omega, hx₂_even,
        by rwa [Nat.sub_sub_self hx₁_lt.le], hcomp_sq,
        by rwa [Nat.sub_sub_self hx₁_lt.le], hpair_eq (q - x₁) (by omega) hcomp_sq⟩
  refine ⟨⟨r, hr⟩, hroot_exists, ?_⟩
  rintro d v m rfl hct y hy_lt hy_sq hy_even
  have hd := hct.pos_u; have hm := hct.pos_w
  have hdvd : 4 * (d * m) - 1 ∣ n + 4 * d ^ 2 :=
    (show 4 * (d * m) - 1 = 4 * d * m - 1 by ring) ▸ dvd_add_four_sq_of_isTypeCTriple hct
  have h2d_sq := two_mul_sq_zmod_eq_neg_of_dvd hdvd
  have hdm : d ≤ d * m := Nat.le_mul_of_pos_right d hm
  have h2d_lt : 2 * d < q := by dsimp only [q]; omega
  obtain ⟨x₀, _, _, _, hcomp_odd, _, _, huniq⟩ := hroot_exists
  have h2d_eq : 2 * d = x₀ := (huniq (2 * d) h2d_lt h2d_sq).resolve_right fun h2 ↦
    (Nat.not_odd_iff_even.mpr (h2 ▸ (⟨d, by ring⟩ : Even (2 * d)))) hcomp_odd
  have hy_eq : y = x₀ := (huniq y hy_lt hy_sq).resolve_right fun h2 ↦
    (Nat.not_odd_iff_even.mpr (h2 ▸ hy_even)) hcomp_odd
  rw [hy_eq, ← h2d_eq, Nat.mul_div_right d (by decide : 0 < 2)]
  exact dvd_mul_right d m

/-- Direct divisibility conclusion of Corollary 3 when `4 * (d * m) - 1` is prime and
`IsTypeCTriple n d v m` holds (without assuming `¬ IsSquare (n : ZMod (4 * u - 1))`). -/
theorem cor3_prime_modulus_dvd {n d v m y : ℕ} (hp : (4 * (d * m) - 1).Prime)
    (hct : IsTypeCTriple n d v m) (hy_lt : y < 4 * (d * m) - 1)
    (hy_sq : (y : ZMod (4 * (d * m) - 1)) ^ 2 = -(n : ZMod (4 * (d * m) - 1)))
    (hy_even : Even y) : y / 2 ∣ d * m := by
  have hcop : IsCoprime (n : ℤ) ((4 * (d * m) - 1 : ℕ) : ℤ) := by
    rw [show 4 * (d * m) - 1 = 4 * d * m - 1 by ring]
    exact coprime_four_mul_sub_one_of_dvd_add_four_sq hct.pos_u hct.pos_w
      (dvd_add_four_sq_of_isTypeCTriple hct)
  have hnsq : ¬ IsSquare ((n : ℕ) : ZMod (4 * (d * m) - 1)) := by
    have hsq_neg : IsSquare ((-((n : ℕ) : ℤ) : ℤ) : ZMod (4 * (d * m) - 1)) :=
      ⟨(y : ZMod (4 * (d * m) - 1)),
        by simpa only [Int.cast_neg, Int.cast_natCast, sq] using hy_sq.symm⟩
    simpa only [Int.cast_natCast] using Nat.not_isSquare_zmod_four_mul_sub_one_of_neg_isSquare
      (Nat.mul_pos hct.pos_u hct.pos_w) hcop hsq_neg
  exact (cor3_prime_modulus hp hnsq).2.2 d v m rfl hct y hy_lt hy_sq hy_even

/-- Composite counterexample (`n = 13`, `u = 4`, `4 * u - 1 = 15`) refuting Corollary 3's claim
that `¬ IsSquare (n : ZMod (4 * u - 1))` always yields roots for `x ^ 2 ≡ -n [MOD 4 * u - 1]`. -/
theorem cor3_counterexample_no_roots :
    (13 : ℕ).Prime ∧ 13 = 4 * 3 + 1 ∧ 4 * 4 - 1 = 15 ∧ ¬ Nat.Prime 15 ∧
      IsCoprime (13 : ℤ) 15 ∧ ¬ IsSquare (13 : ZMod 15) ∧ ¬ IsSquare (-(13 : ZMod 15)) :=
  ⟨by decide, rfl, rfl, by decide, ⟨7, -6, by norm_num⟩, by decide, by decide⟩

/-- Composite counterexample (`n = 29`, `u = 4`, `d = 2`, `m = 2`, `4 * u - 1 = 15`) refuting
Corollary 3's two-root uniqueness and unconditional half-root divisibility for composite moduli:
`29` has a Type C triple with `u = 4`, yet `x ^ 2 ≡ -29 [MOD 15]` has four roots `{1, 4, 11, 14}`
and the even root `14` in the pair `{1, 14}` fails `(14 / 2) ∣ 4`. -/
theorem cor3_counterexample_four_roots :
    (29 : ℕ).Prime ∧ 29 = 4 * 7 + 1 ∧ 4 * 4 - 1 = 15 ∧ ¬ Nat.Prime 15 ∧
      IsTypeCTriple 29 2 4 2 ∧ HasTypeC 29 ∧ ¬ IsSquare (29 : ZMod 15) ∧
      (∀ y : ℕ, y < 15 →
        ((y : ZMod 15) ^ 2 = -(29 : ZMod 15) ↔ y = 1 ∨ y = 4 ∨ y = 11 ∨ y = 14)) ∧
      Even 14 ∧ ¬ (14 / 2 ∣ 4) := by
  have htriple : IsTypeCTriple 29 2 4 2 := by rw [isTypeCTriple_iff_eq]; decide
  have hroots : ∀ y : Fin 15,
      ((y.1 : ZMod 15) ^ 2 = -(29 : ZMod 15) ↔ y.1 = 1 ∨ y.1 = 4 ∨ y.1 = 11 ∨ y.1 = 14) := by
    decide
  refine ⟨by decide, rfl, rfl, by decide, htriple, htriple.hasTypeC, by decide,
    fun y hy ↦ hroots ⟨y, hy⟩, ⟨7, rfl⟩, by decide⟩

/-! ### 4. Conjecture 2 Bridge to the Erdős–Straus Conjecture -/

/-- Every prime satisfying `PaperConjectureTwo` admits a Type A, Type B, or Type C solution. -/
theorem paperConjectureTwo_hasTypeA_or_hasTypeB_or_hasTypeC (h : PaperConjectureTwo)
    {p : ℕ} (hp : p.Prime) : HasTypeA p ∨ HasTypeB p ∨ HasTypeC p := by
  obtain ⟨d, n, hd, hn, h1 | h2 | h3⟩ := (paperConjectureTwo_iff.mp h) p hp
  · exact Or.inl (hasTypeA_of_dvd_add_four_mul hp.pos hd hn h1)
  · exact Or.inr (Or.inl (isTypeBTriple_of_dvd_add hp.pos hd hn h2).hasTypeB)
  · exact Or.inr (Or.inr (hasTypeC_of_dvd_add_four_sq hp.pos hd hn h3))

/-- If `PaperConjectureTwo` holds, then every prime `p` admits `Nat.HasThreeTermEgyptianRep 4 p`. -/
theorem paperConjectureTwo_hasThreeTermEgyptianRep (h : PaperConjectureTwo)
    {p : ℕ} (hp : p.Prime) : Nat.HasThreeTermEgyptianRep 4 p :=
  (paperConjectureTwo_hasTypeA_or_hasTypeB_or_hasTypeC h hp).elim HasTypeA.hasThreeTermEgyptianRep
    (Or.elim · HasTypeB.hasThreeTermEgyptianRep HasTypeC.hasThreeTermEgyptianRep)

/-- `PaperConjectureTwo` implies the Erdős–Straus conjecture `Nat.ErdosStrausConjecture`. -/
theorem paperConjectureTwo_imp_erdosStrausConjecture :
    PaperConjectureTwo → Nat.ErdosStrausConjecture :=
  fun h ↦ Nat.erdosStrausConjecture_iff_prime_hasThreeTermEgyptianRep.mpr
    fun _ hp ↦ paperConjectureTwo_hasThreeTermEgyptianRep h hp

/-- `PaperConjectureOne` implies `Nat.ErdosStrausConjecture` via `PaperConjectureTwo`. -/
theorem paperConjectureOne_imp_erdosStrausConjecture_via_two :
    PaperConjectureOne → Nat.ErdosStrausConjecture :=
  fun h ↦ paperConjectureTwo_imp_erdosStrausConjecture h.paperConjectureTwo

/-! ### 5. Infinite `4 * s`-Spaced Pairs -/

/-- Positivity of `polyP 1 (s + 1 : ℤ) t` for all natural numbers `s, t : ℕ`. -/
theorem polyP_one_succ_pos (s t : ℕ) : 0 < polyP 1 (s + 1 : ℤ) t := by
  rw [polyP_def]; nlinarith [Int.natCast_nonneg s, Int.natCast_nonneg t]

/-- Positivity of `polyS 1 (s + 1 : ℤ) t` for all natural numbers `s, t : ℕ`. -/
theorem polyS_one_succ_pos (s t : ℕ) : 0 < polyS 1 (s + 1 : ℤ) t := by
  have := polyS_sub_polyP 1 (s + 1 : ℤ) t
  linarith [polyP_one_succ_pos s t, Int.natCast_nonneg s]

/-- Every value `(polyP 1 (s + 1 : ℤ) t).toNat` admits a Type B solution. -/
theorem hasTypeB_toNat_polyP_one_succ (s t : ℕ) :
    HasTypeB (polyP 1 (s + 1 : ℤ) t).toNat := by
  set n' := (polyP 1 (s + 1 : ℤ) t).toNat
  have hP := polyP_one_succ_pos s t
  have hn'_Z : (n' : ℤ) = polyP 1 (s + 1 : ℤ) t := Int.toNat_of_nonneg hP.le
  have hdvd_Z : ((4 * (s + 1) * 1 - 1 : ℕ) : ℤ) ∣ ((n' + 1 : ℕ) : ℤ) :=
    ⟨2 + 4 * t, by rw [Int.ofNat_sub (by omega)]; push_cast; rw [hn'_Z, polyP_def]; ring⟩
  exact (isTypeBTriple_of_dvd_add (Int.lt_toNat.mpr hP) (Nat.succ_pos s) Nat.one_pos
    (Int.natCast_dvd_natCast.mp hdvd_Z)).hasTypeB

/-- Every value `(polyS 1 (s + 1 : ℤ) t).toNat` admits a Type C solution. -/
theorem hasTypeC_toNat_polyS_one_succ (s t : ℕ) :
    HasTypeC (polyS 1 (s + 1 : ℤ) t).toNat := by
  set n := (polyS 1 (s + 1 : ℤ) t).toNat
  have hS := polyS_one_succ_pos s t
  have hn_Z : (n : ℤ) = polyS 1 (s + 1 : ℤ) t := Int.toNat_of_nonneg hS.le
  have hdvd_Z : ((4 * 1 * (s + 1) - 1 : ℕ) : ℤ) ∣ ((n + 4 * 1 ^ 2 : ℕ) : ℤ) :=
    ⟨3 + 4 * t, by rw [Int.ofNat_sub (by omega)]; push_cast; rw [hn_Z, polyS_eq]; ring⟩
  exact hasTypeC_of_dvd_add_four_sq (Int.lt_toNat.mpr hS) Nat.one_pos (Nat.succ_pos s)
    (Int.natCast_dvd_natCast.mp hdvd_Z)

/-- For every `s ≥ 1` and threshold `N : ℕ`, there exist integers `n', n ≥ N` with `n' < n`,
`n' % 4 = 1`, `n % 4 = 1`, `n - n' = 4 * s`, `HasTypeB n'`, `HasTypeC n`, and three-term
Egyptian fraction representations for both `4 / n'` and `4 / n`. -/
theorem infinite_four_mul_pairs {s : ℕ} (hs : 0 < s) (N : ℕ) :
    ∃ n' n : ℕ, N ≤ n' ∧ n' < n ∧ n' % 4 = 1 ∧ n % 4 = 1 ∧ n - n' = 4 * s ∧
      HasTypeB n' ∧ HasTypeC n ∧
      Nat.HasThreeTermEgyptianRep 4 n' ∧ Nat.HasThreeTermEgyptianRep 4 n := by
  set n' := (polyP 1 (s + 1 : ℤ) N).toNat
  set n := (polyS 1 (s + 1 : ℤ) N).toNat
  have hn'_Z : (n' : ℤ) = polyP 1 (s + 1 : ℤ) N := Int.toNat_of_nonneg (polyP_one_succ_pos s N).le
  have hn_Z : (n : ℤ) = polyS 1 (s + 1 : ℤ) N := Int.toNat_of_nonneg (polyS_one_succ_pos s N).le
  have hn'_ge : N ≤ n' := by
    have hlb : (N : ℤ) ≤ polyP 1 (s + 1 : ℤ) N := by
      rw [polyP_def]; nlinarith [Int.natCast_nonneg s, Int.natCast_nonneg N]
    omega
  have hsub : n - n' = 4 * s := by
    have h := polyS_sub_polyP 1 (s + 1 : ℤ) N; rw [← hn_Z, ← hn'_Z] at h; omega
  have hmod_P : n' % 4 = 1 := by
    have h := polyP_emod_four 1 (s + 1 : ℤ) N; rw [← hn'_Z] at h; omega
  have hmod_S : n % 4 = 1 := by
    have h := polyS_emod_four 1 (s + 1 : ℤ) N; rw [← hn_Z] at h; omega
  have hB := hasTypeB_toNat_polyP_one_succ s N
  have hC := hasTypeC_toNat_polyS_one_succ s N
  exact ⟨n', n, hn'_ge, by omega, hmod_P, hmod_S, hsub, hB, hC,
    hB.hasThreeTermEgyptianRep, hC.hasThreeTermEgyptianRep⟩

end Papers.arxiv_2404_01508
