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

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.SolutionTypes
public import Papers.arxiv_2404_01508.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type A Erdős–Straus Solution Characterizations and Examples for arXiv:2404.01508

Formalization of the Type A solution theorems and concrete witnesses from Miguel Ángel López,
*A Complete Congruence System for the Erdős–Straus Conjecture* (`arXiv:2404.01508`). All
declarations in this module are proved under standard Lean axioms.

## Main declarations

- `IsTypeATriple.coprime_uv`, `IsTypeATriple.dvd_v_of_le`,
  `IsTypeATriple.isErdosStrausTypeIISol_of_le`,
  `IsTypeATriple.isErdosStrausTypeIISol_four_mul_add_one`, `HasTypeA.hasErdosStrausTypeII`:
  coprimality of `(u, v)`, prime divisibility `p ∣ v` when `u ≤ v`, and Type II classification of
  every Type A solution for a prime `p`.
- `isTypeATriple_of_dvd_add_four_mul`, `coprime_of_dvd_add_four_mul`,
  `hasTypeA_of_dvd_add_four_mul`, `IsTypeATriple.exists_dvd_add_four_mul_of_prime`,
  `exists_isTypeATriple_iff_exists_dvd_of_prime`, `hasTypeA_iff_exists_dvd_of_prime`,
  `hasTypeA_iff_intModEq_of_prime`: constructive divisibility/congruence parametrization for
  positive `a` and full equivalence `p ≡ -4d (mod 4dn - 1)` for prime `p`.
- `isTypeATriple_of_dvd_modEq`, `u_eq_w_of_dvd_modEq`, `coprime_w_of_dvd_modEq`,
  `isTypeATriple_w_of_dvd_modEq`, `hasTypeA_of_dvd_modEq`,
  `hasTypeA_four_mul_add_one_iff_of_prime`, `hasTypeA_four_mul_add_one_iff_intModEq_of_prime`:
  constructive and prime-iff characterization of Type A solutions for `4k + 1` via divisors
  `w ∣ k + 1 + t` with `3 + 4t ∣ w + 1`.
- `hasTypeA_of_dvd_mod_three_eq_two`, `exists_prime_dvd_mod_three_eq_two`,
  `exists_prime_dvd_of_dvd_mod_three_eq_two`, `exists_dvd_mod_three_eq_two_iff_prime`,
  `isTypeATriple_two`, `isTypeATriple_four_mul_add_three`,
  `hasTypeA_of_prime_mod_twenty_four_ne_one`: the `t = 0` corollary, prime-candidate reduction
  for `w ≡ 2 (mod 3)`, and full Type A coverage of primes `p ≢ 1 (mod 24)`.
- `hasTypeA_twenty_five`, `not_exists_typeA_param_twenty_five`, `not_hasTypeA_193`,
  `not_hasTypeA_2521`: composite failure of the `4k + 1` parameter converse at `25`, and prime
  nonexistence witnesses at `193` and `2521`.

## Source correspondence

- `main.tex`:
  - Theorem 2 (`\label{T2}`, lines 72–83): `IsTypeATriple.coprime_uv`,
    `IsTypeATriple.dvd_v_of_le`, `IsTypeATriple.isErdosStrausTypeIISol_of_le`,
    `IsTypeATriple.isErdosStrausTypeIISol_four_mul_add_one`, `HasTypeA.hasErdosStrausTypeII`,
    `isTypeATriple_two`, `isTypeATriple_four_mul_add_three`.
  - Theorem 7 (`\label{T7}`, lines 169–172): `isTypeATriple_of_dvd_add_four_mul`,
    `coprime_of_dvd_add_four_mul`, `hasTypeA_of_dvd_add_four_mul`,
    `IsTypeATriple.exists_dvd_add_four_mul_of_prime`,
    `exists_isTypeATriple_iff_exists_dvd_of_prime`, `hasTypeA_iff_exists_dvd_of_prime`,
    `hasTypeA_iff_intModEq_of_prime`.
  - Theorem 1 (`\label{T1}`, lines 63–72, 91, 106): `isTypeATriple_of_dvd_modEq`,
    `u_eq_w_of_dvd_modEq`, `coprime_w_of_dvd_modEq`, `isTypeATriple_w_of_dvd_modEq`,
    `hasTypeA_of_dvd_modEq`, `hasTypeA_four_mul_add_one_iff_of_prime`,
    `hasTypeA_of_dvd_mod_three_eq_two`, `exists_prime_dvd_mod_three_eq_two`,
    `exists_prime_dvd_of_dvd_mod_three_eq_two`, `exists_dvd_mod_three_eq_two_iff_prime`,
    `hasTypeA_of_prime_mod_twenty_four_ne_one`.
  - Concrete examples (lines 106, 108, 184): `hasTypeA_twenty_five`,
    `not_exists_typeA_param_twenty_five`, `not_hasTypeA_193`, `not_hasTypeA_2521`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01508

open Nat PaperLib

/-! ### 1. Structural Properties and Type II Classification -/

/-- For a prime `p`, the parameters `u` and `v` of any Type A triple `(d, u, v)` for `p` are
coprime. -/
theorem IsTypeATriple.coprime_uv {p d u v : ℕ} (hp : p.Prime) (h : IsTypeATriple p d u v) :
    u.Coprime v := by
  have heq : 4 * d * u * v = p * (1 + u + v) := (isTypeATriple_iff_eq.mp h).2.2.2.2
  by_contra hnc
  set g := u.gcd v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v h.pos_u
  have hg_ne : g ≠ 1 := hnc
  set q := g.minFac
  have hq_prime : q.Prime := Nat.minFac_prime hg_ne
  have hq_dvd_g : q ∣ g := Nat.minFac_dvd g
  have hqu : q ∣ u := hq_dvd_g.trans (Nat.gcd_dvd_left u v)
  have hqv : q ∣ v := hq_dvd_g.trans (Nat.gcd_dvd_right u v)
  have hq_prod : q ∣ p * (1 + u + v) := heq ▸ ((hqu.mul_left (4 * d)).mul_right v)
  have hq_not_sum : ¬ q ∣ 1 + u + v := by
    intro hqs
    have hq_uv : q ∣ u + v := Nat.dvd_add hqu hqv
    have hq1 : q ∣ 1 := (Nat.dvd_add_left hq_uv).mp (by simpa only [add_assoc] using hqs)
    exact hq_prime.not_dvd_one hq1
  have hqp : q ∣ p := (hq_prime.dvd_mul.mp hq_prod).resolve_right hq_not_sum
  obtain rfl : q = p := ((Nat.dvd_prime hp).mp hqp).resolve_left hq_prime.ne_one
  exact h.sol.not_all_dvd ⟨hqu.mul_left d, hqv.mul_left d, (hqu.mul_left d).mul_right v⟩

/-- For any prime `p` and any Type A triple `(d, u, v)` for `p` with `u ≤ v`, the sorted triple
`(d * u, d * v, d * u * v)` is a Type II Erdős–Straus solution for `p`. -/
theorem IsTypeATriple.isErdosStrausTypeIISol_of_le {p d u v : ℕ} (hp : p.Prime)
    (h : IsTypeATriple p d u v) (huv : u ≤ v) :
    Nat.IsErdosStrausTypeIISol p (d * u) (d * v) (d * u * v) := by
  have hd : 0 < d := h.pos_d
  have hu : 0 < u := h.pos_u
  have hxy : d * u ≤ d * v := Nat.mul_le_mul_left d huv
  have hyz : d * v ≤ d * u * v := by
    calc d * v = d * 1 * v := by ring
      _ ≤ d * u * v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left d hu)
  rcases h.sol.typeI_or_typeII_of_sorted_prime hp hxy hyz with hI | hII
  · exfalso
    have hpdv_prod : p ∣ (d * u) * v := by simpa only [Nat.mul_assoc] using hI.dvd_z
    have hcop_x : p.Coprime (d * u) := hI.gcd_x
    have hpv : p ∣ v := hcop_x.dvd_of_dvd_mul_left hpdv_prod
    have hpdv : p ∣ d * v := hpv.mul_left d
    have hp_gcd : p ∣ p.gcd (d * v) := Nat.dvd_gcd dvd_rfl hpdv
    rw [hI.gcd_y] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  · exact hII

/-- For any prime `p` and any Type A triple `(d, u, v)` for `p` with `u ≤ v`, `p` divides `v`. -/
theorem IsTypeATriple.dvd_v_of_le {p d u v : ℕ} (hp : p.Prime) (h : IsTypeATriple p d u v)
    (huv : u ≤ v) : p ∣ v := by
  have hII := h.isErdosStrausTypeIISol_of_le hp huv
  have hnpd : ¬ p ∣ d := fun hpd ↦ by
    have hgcd : p ∣ p.gcd (d * u) := Nat.dvd_gcd dvd_rfl (hpd.mul_right u)
    rw [hII.gcd_x] at hgcd
    exact hp.not_dvd_one hgcd
  exact (hp.dvd_mul.mp hII.dvd_y).resolve_left hnpd

/-- Specialization of Type II classification to primes of the form `4 * k + 1`. -/
theorem IsTypeATriple.isErdosStrausTypeIISol_four_mul_add_one {k d u v : ℕ}
    (hp : (4 * k + 1).Prime) (h : IsTypeATriple (4 * k + 1) d u v) (huv : u ≤ v) :
    Nat.IsErdosStrausTypeIISol (4 * k + 1) (d * u) (d * v) (d * u * v) :=
  h.isErdosStrausTypeIISol_of_le hp huv

/-- Every prime admitting a Type A solution admits a sorted Type II Erdős–Straus solution. -/
theorem HasTypeA.hasErdosStrausTypeII {p : ℕ} (hp : p.Prime) (h : HasTypeA p) :
    Nat.HasErdosStrausTypeII p := by
  obtain ⟨d, u, v, ht⟩ := hasTypeA_iff.mp h
  rcases le_total u v with huv | hvu
  · refine Nat.hasErdosStrausTypeII_iff.mpr ⟨d * u, d * v, d * u * v, ?_, ?_,
        ht.isErdosStrausTypeIISol_of_le hp huv⟩
    · exact Nat.mul_le_mul_left d huv
    · calc d * v = d * 1 * v := by ring
        _ ≤ d * u * v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left d ht.pos_u)
  · refine Nat.hasErdosStrausTypeII_iff.mpr ⟨d * v, d * u, d * v * u, ?_, ?_,
        ht.swap_uv.isErdosStrausTypeIISol_of_le hp hvu⟩
    · exact Nat.mul_le_mul_left d hvu
    · calc d * u = d * 1 * u := by ring
        _ ≤ d * v * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left d ht.pos_v)

/-! ### 2. Congruence Parametrization `p ≡ -4d (mod 4dn - 1)` -/

private lemma dvd_one_add_mul_of_dvd_add_four_mul {a d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hdvd : 4 * d * n - 1 ∣ a + 4 * d) : 4 * d * n - 1 ∣ 1 + n * a := by
  have hdn : 1 ≤ 4 * d * n := by nlinarith
  have hid : (4 * d * n - 1) + (1 + n * a) = n * (a + 4 * d) := by
    calc (4 * d * n - 1) + (1 + n * a) = ((4 * d * n - 1) + 1) + n * a := by ring
      _ = 4 * d * n + n * a := by rw [Nat.sub_add_cancel hdn]
      _ = n * (a + 4 * d) := by ring
  have hdvd_n : 4 * d * n - 1 ∣ n * (a + 4 * d) := hdvd.mul_left n
  rw [← hid] at hdvd_n
  exact (Nat.dvd_add_right dvd_rfl).mp hdvd_n

/-- Constructive divisibility criterion for Type A solutions: for any positive `a, d, n` with
`4 * d * n - 1 ∣ a + 4 * d`, the triple `(d, (1 + n * a) / (4 * d * n - 1), n * a)` is a Type A
triple for `a`. -/
theorem isTypeATriple_of_dvd_add_four_mul {a d n : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n)
    (hdvd : 4 * d * n - 1 ∣ a + 4 * d) :
    IsTypeATriple a d ((1 + n * a) / (4 * d * n - 1)) (n * a) := by
  have hdn : 1 ≤ 4 * d * n := by nlinarith
  have h4dn : 4 ≤ 4 * d * n := by nlinarith
  have hM_pos' : 0 < 4 * d * n - 1 := by omega
  set M := 4 * d * n - 1
  have hM_pos : 0 < M := hM_pos'
  have hM_add : M + 1 = 4 * d * n := Nat.sub_add_cancel hdn
  have hM_dvd : M ∣ 1 + n * a := dvd_one_add_mul_of_dvd_add_four_mul hd hn hdvd
  set u := (1 + n * a) / M
  have hMu : M * u = 1 + n * a := Nat.mul_div_cancel' hM_dvd
  have hMu_pos : 0 < M * u := by rw [hMu]; positivity
  have hu_pos : 0 < u := Nat.pos_of_mul_pos_left hMu_pos
  have hv_pos : 0 < n * a := Nat.mul_pos hn ha
  refine isTypeATriple_iff_eq.mpr ⟨ha, hd, hu_pos, hv_pos, Nat.eq_of_mul_eq_mul_left hM_pos ?_⟩
  calc M * (4 * d * u * (n * a)) = 4 * d * n * a * (M * u) := by ring
    _ = (M + 1) * a * (1 + n * a) := by rw [hM_add, hMu]
    _ = a * (M * (1 + n * a) + (1 + n * a)) := by ring
    _ = a * (M + (1 + n * a) + M * (n * a)) := by ring
    _ = M * (a * (1 + u + n * a)) := by rw [← hMu]; ring

/-- Coprimality of `(1 + n * a) / (4 * d * n - 1)` and `n * a` in the divisibility construction
for Type A solutions. -/
theorem coprime_of_dvd_add_four_mul {a d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hdvd : 4 * d * n - 1 ∣ a + 4 * d) :
    ((1 + n * a) / (4 * d * n - 1)).Coprime (n * a) := by
  set M := 4 * d * n - 1
  set u := (1 + n * a) / M
  have hMu : M * u = 1 + n * a :=
    Nat.mul_div_cancel' (dvd_one_add_mul_of_dvd_add_four_mul hd hn hdvd)
  rw [Nat.Coprime]
  have hgd_sum : u.gcd (n * a) ∣ 1 + n * a := hMu ▸ (Nat.gcd_dvd_left u (n * a)).mul_left M
  have hgd_one : u.gcd (n * a) ∣ 1 :=
    (Nat.dvd_add_left (Nat.gcd_dvd_right u (n * a))).mp (by simpa only [add_comm] using hgd_sum)
  exact Nat.dvd_one.mp hgd_one

/-- Constructive `HasTypeA` witness from `4 * d * n - 1 ∣ a + 4 * d`. -/
theorem hasTypeA_of_dvd_add_four_mul {a d n : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n)
    (hdvd : 4 * d * n - 1 ∣ a + 4 * d) : HasTypeA a :=
  (isTypeATriple_of_dvd_add_four_mul ha hd hn hdvd).hasTypeA

private lemma exists_dvd_add_four_mul_of_prime_le {p d u v : ℕ} (hp : p.Prime)
    (h : IsTypeATriple p d u v) (huv : u ≤ v) :
    ∃ n : ℕ, 0 < n ∧ 4 * d * n - 1 ∣ p + 4 * d := by
  have hd_pos : 0 < d := h.pos_d
  obtain ⟨n, hv_eq⟩ := h.dvd_v_of_le hp huv
  have hv_pos : 0 < p * n := by rw [← hv_eq]; exact h.pos_v
  have hn_pos : 0 < n := Nat.pos_of_mul_pos_left hv_pos
  have heq : 4 * d * u * v = p * (1 + u + v) := (isTypeATriple_iff_eq.mp h).2.2.2.2
  have heq' : 4 * d * u * n = 1 + u + p * n :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by
      calc p * (4 * d * u * n) = 4 * d * u * (p * n) := by ring
        _ = 4 * d * u * v := by rw [← hv_eq]
        _ = p * (1 + u + v) := heq
        _ = p * (1 + u + p * n) := by rw [hv_eq])
  have hdn : 1 ≤ 4 * d * n := by nlinarith
  have hM_mul : u * (4 * d * n - 1) = 1 + n * p := by
    have hassoc : u * (4 * d * n) = 4 * d * u * n := by ring
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hassoc, heq', Nat.mul_comm p n]
    omega
  have hM_dvd_prod : 4 * d * n - 1 ∣ n * (p + 4 * d) := by
    refine ⟨u + 1, ?_⟩
    calc n * (p + 4 * d) = 4 * d * n + n * p := by ring
      _ = ((4 * d * n - 1) + 1) + n * p := by rw [Nat.sub_add_cancel hdn]
      _ = (1 + n * p) + (4 * d * n - 1) := by ring
      _ = u * (4 * d * n - 1) + (4 * d * n - 1) := by rw [hM_mul]
      _ = (4 * d * n - 1) * (u + 1) := by ring
  have hcop : (4 * d * n - 1).Coprime n := (Nat.coprime_four_mul_sub_one_right hd_pos hn_pos).symm
  exact ⟨n, hn_pos, hcop.dvd_of_dvd_mul_left hM_dvd_prod⟩

/-- For a prime `p`, every Type A triple `(d, u, v)` for `p` yields `n > 0` with the same `d`
satisfying `4 * d * n - 1 ∣ p + 4 * d`. -/
theorem IsTypeATriple.exists_dvd_add_four_mul_of_prime {p d u v : ℕ} (hp : p.Prime)
    (h : IsTypeATriple p d u v) : ∃ n : ℕ, 0 < n ∧ 4 * d * n - 1 ∣ p + 4 * d := by
  rcases le_total u v with huv | hvu
  · exact exists_dvd_add_four_mul_of_prime_le hp h huv
  · exact exists_dvd_add_four_mul_of_prime_le hp h.swap_uv hvu

/-- Fixed-`d` equivalence between Type A triples `(d, u, v)` for prime `p` and divisors
`4 * d * n - 1 ∣ p + 4 * d`. -/
theorem exists_isTypeATriple_iff_exists_dvd_of_prime {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    (∃ u v : ℕ, IsTypeATriple p d u v) ↔ ∃ n : ℕ, 0 < n ∧ 4 * d * n - 1 ∣ p + 4 * d :=
  ⟨fun ⟨_, _, h⟩ ↦ h.exists_dvd_add_four_mul_of_prime hp,
    fun ⟨_, hn, hdvd⟩ ↦ ⟨_, _, isTypeATriple_of_dvd_add_four_mul hp.pos hd hn hdvd⟩⟩

/-- Existence of a Type A solution for a prime `p` is equivalent to the divisibility condition
`4 * d * n - 1 ∣ p + 4 * d` for some `d, n > 0`. -/
theorem hasTypeA_iff_exists_dvd_of_prime {p : ℕ} (hp : p.Prime) :
    HasTypeA p ↔ ∃ d n : ℕ, 0 < d ∧ 0 < n ∧ 4 * d * n - 1 ∣ p + 4 * d := by
  rw [hasTypeA_iff]
  refine ⟨fun ⟨d, u, v, h⟩ ↦ ?_, fun ⟨d, n, hd, hn, hdvd⟩ ↦
      ⟨d, _, _, isTypeATriple_of_dvd_add_four_mul hp.pos hd hn hdvd⟩⟩
  obtain ⟨n, hn, hdvd⟩ := h.exists_dvd_add_four_mul_of_prime hp
  exact ⟨d, n, h.pos_d, hn, hdvd⟩

private lemma dvd_add_four_mul_iff_intModEq (p d n : ℕ) :
    4 * d * n - 1 ∣ p + 4 * d ↔
      (p : ℤ) ≡ -(4 * d : ℤ) [ZMOD ((4 * d * n - 1 : ℕ) : ℤ)] := by
  rw [← Int.natCast_dvd_natCast, Int.modEq_iff_dvd]
  have heq : -(4 * (d : ℤ)) - (p : ℤ) = -((p + 4 * d : ℕ) : ℤ) := by push_cast; ring
  rw [heq, dvd_neg]

/-- Existence of a Type A solution for a prime `p` is equivalent to the modular congruence
`(p : ℤ) ≡ -(4 * d : ℤ) [ZMOD (4 * d * n - 1)]` for some `d, n > 0`. -/
theorem hasTypeA_iff_intModEq_of_prime {p : ℕ} (hp : p.Prime) :
    HasTypeA p ↔
      ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
        (p : ℤ) ≡ -(4 * d : ℤ) [ZMOD ((4 * d * n - 1 : ℕ) : ℤ)] := by
  rw [hasTypeA_iff_exists_dvd_of_prime hp]
  exact exists₂_congr fun d n ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    dvd_add_four_mul_iff_intModEq p d n

/-! ### 3. Characterization of Type A Solutions for `4 * k + 1` -/

private lemma dvd_add_four_mul_of_dvd_modEq {k t w : ℕ} (hw_pos : 0 < w)
    (hw_dvd : w ∣ k + 1 + t) (hw_mod : 3 + 4 * t ∣ w + 1) :
    let d := (k + 1 + t) / w
    let n := (w + 1) / (3 + 4 * t)
    0 < d ∧ 0 < n ∧ 4 * d * n - 1 ∣ (4 * k + 1) + 4 * d := by
  intro d n
  have hd_mul : w * d = k + 1 + t := Nat.mul_div_cancel' hw_dvd
  have hd_pos' : 0 < w * d := by rw [hd_mul]; omega
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left hd_pos'
  have hn_mul : (3 + 4 * t) * n = w + 1 := Nat.mul_div_cancel' hw_mod
  have hn_pos' : 0 < (3 + 4 * t) * n := by rw [hn_mul]; omega
  have hn_pos : 0 < n := Nat.pos_of_mul_pos_left hn_pos'
  have hdn_pos : 0 < 4 * d * n := by positivity
  refine ⟨hd_pos, hn_pos, ⟨3 + 4 * t, ?_⟩⟩
  have hsum : (4 * d * n - 1) * (3 + 4 * t) + (3 + 4 * t) = (4 * k + 1) + 4 * d + (3 + 4 * t) := by
    calc (4 * d * n - 1) * (3 + 4 * t) + (3 + 4 * t) = 4 * d * n * (3 + 4 * t) := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel
              (Nat.le_mul_of_pos_left (3 + 4 * t) hdn_pos)]
      _ = 4 * d * ((3 + 4 * t) * n) := by ring
      _ = 4 * d * (w + 1) := by rw [hn_mul]
      _ = 4 * (w * d) + 4 * d := by ring
      _ = 4 * (k + 1 + t) + 4 * d := by rw [hd_mul]
      _ = (4 * k + 1) + 4 * d + (3 + 4 * t) := by ring
  exact Nat.add_right_cancel hsum.symm

/-- Constructive Type A triple for `4 * k + 1` from a positive divisor `w ∣ k + 1 + t` with
`3 + 4 * t ∣ w + 1`. -/
theorem isTypeATriple_of_dvd_modEq {k t w : ℕ} (hw_pos : 0 < w) (hw_dvd : w ∣ k + 1 + t)
    (hw_mod : 3 + 4 * t ∣ w + 1) :
    IsTypeATriple (4 * k + 1) ((k + 1 + t) / w)
      ((1 + ((w + 1) / (3 + 4 * t)) * (4 * k + 1)) /
        (4 * ((k + 1 + t) / w) * ((w + 1) / (3 + 4 * t)) - 1))
      (((w + 1) / (3 + 4 * t)) * (4 * k + 1)) := by
  obtain ⟨hd_pos, hn_pos, hdvd⟩ := dvd_add_four_mul_of_dvd_modEq hw_pos hw_dvd hw_mod
  exact isTypeATriple_of_dvd_add_four_mul (Nat.succ_pos (4 * k)) hd_pos hn_pos hdvd

/-- Simplification of the `u`-coordinate in `isTypeATriple_of_dvd_modEq` to `w`. -/
theorem u_eq_w_of_dvd_modEq {k t w : ℕ} (hw_pos : 0 < w) (hw_dvd : w ∣ k + 1 + t)
    (hw_mod : 3 + 4 * t ∣ w + 1) :
    (1 + ((w + 1) / (3 + 4 * t)) * (4 * k + 1)) /
      (4 * ((k + 1 + t) / w) * ((w + 1) / (3 + 4 * t)) - 1) = w := by
  set d := (k + 1 + t) / w
  set n := (w + 1) / (3 + 4 * t)
  have hd_mul : w * d = k + 1 + t := Nat.mul_div_cancel' hw_dvd
  have hd_pos' : 0 < w * d := by rw [hd_mul]; omega
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left hd_pos'
  have hn_mul : (3 + 4 * t) * n = w + 1 := Nat.mul_div_cancel' hw_mod
  have hn_pos' : 0 < (3 + 4 * t) * n := by rw [hn_mul]; omega
  have hn_pos : 0 < n := Nat.pos_of_mul_pos_left hn_pos'
  have hdn_pos : 0 < 4 * d * n := by positivity
  have h4dn : 4 ≤ 4 * d * n := by nlinarith
  have hM_pos : 0 < 4 * d * n - 1 := by omega
  have hMw_add : (4 * d * n - 1) * w + w = (1 + n * (4 * k + 1)) + w := by
    calc (4 * d * n - 1) * w + w = 4 * d * n * w := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left w hdn_pos)]
      _ = 4 * n * (w * d) := by ring
      _ = 4 * n * (k + 1 + t) := by rw [hd_mul]
      _ = n * (4 * k + 1) + (3 + 4 * t) * n := by ring
      _ = (1 + n * (4 * k + 1)) + w := by rw [hn_mul]; ring
  have hMw : 1 + n * (4 * k + 1) = (4 * d * n - 1) * w := (Nat.add_right_cancel hMw_add).symm
  rw [hMw, Nat.mul_div_right w hM_pos]

/-- Coprimality of `w` and `((w + 1) / (3 + 4 * t)) * (4 * k + 1)` in the `4 * k + 1`
construction. -/
theorem coprime_w_of_dvd_modEq {k t w : ℕ} (hw_pos : 0 < w) (hw_dvd : w ∣ k + 1 + t)
    (hw_mod : 3 + 4 * t ∣ w + 1) :
    w.Coprime (((w + 1) / (3 + 4 * t)) * (4 * k + 1)) := by
  obtain ⟨hd_pos, hn_pos, hdvd⟩ := dvd_add_four_mul_of_dvd_modEq hw_pos hw_dvd hw_mod
  conv_lhs => rw [← u_eq_w_of_dvd_modEq hw_pos hw_dvd hw_mod]
  exact coprime_of_dvd_add_four_mul hd_pos hn_pos hdvd

/-- Simplified Type A triple `(d, w, n * (4 * k + 1))` for `4 * k + 1` from
`w ∣ k + 1 + t` and `3 + 4 * t ∣ w + 1`. -/
theorem isTypeATriple_w_of_dvd_modEq {k t w : ℕ} (hw_pos : 0 < w) (hw_dvd : w ∣ k + 1 + t)
    (hw_mod : 3 + 4 * t ∣ w + 1) :
    IsTypeATriple (4 * k + 1) ((k + 1 + t) / w) w (((w + 1) / (3 + 4 * t)) * (4 * k + 1)) := by
  have h := isTypeATriple_of_dvd_modEq hw_pos hw_dvd hw_mod
  rwa [u_eq_w_of_dvd_modEq hw_pos hw_dvd hw_mod] at h

/-- Constructive `HasTypeA (4 * k + 1)` from `w ∣ k + 1 + t` and `3 + 4 * t ∣ w + 1`. -/
theorem hasTypeA_of_dvd_modEq {k t w : ℕ} (hw_pos : 0 < w) (hw_dvd : w ∣ k + 1 + t)
    (hw_mod : 3 + 4 * t ∣ w + 1) : HasTypeA (4 * k + 1) :=
  (isTypeATriple_of_dvd_modEq hw_pos hw_dvd hw_mod).hasTypeA

private lemma exists_dvd_modEq_of_dvd_add_four_mul {k d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hdvd : 4 * d * n - 1 ∣ (4 * k + 1) + 4 * d) :
    ∃ t w : ℕ, 0 < w ∧ w ∣ k + 1 + t ∧ 3 + 4 * t ∣ w + 1 := by
  obtain ⟨m, hm⟩ := hdvd
  have hdn_pos : 0 < 4 * d * n := by positivity
  have hm_eq : (4 * k + 1) + 4 * d + m = 4 * d * n * m := by
    calc (4 * k + 1) + 4 * d + m = (4 * d * n - 1) * m + m := by rw [hm]
      _ = 4 * d * n * m := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hdn_pos)]
  have hm_mod : m % 4 = 3 := by
    have h4 : (4 * k + 1 + 4 * d + m) % 4 = (4 * (d * n * m)) % 4 := by
      rw [show 4 * (d * n * m) = 4 * d * n * m by ring, hm_eq]
    omega
  set t := (m - 3) / 4
  have hm_val : m = 3 + 4 * t := by omega
  have heq4 : 4 * (k + 1 + t) + 4 * d = 4 * (d * (n * (3 + 4 * t))) := by
    rw [hm_val] at hm_eq
    linarith
  have heq : k + 1 + t + d = d * (n * (3 + 4 * t)) :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) (by linarith)
  have hn3_ge : 3 ≤ n * (3 + 4 * t) := by nlinarith
  have hn3_one : 1 ≤ n * (3 + 4 * t) := by omega
  have hw_pos : 0 < n * (3 + 4 * t) - 1 := by omega
  set w := n * (3 + 4 * t) - 1
  refine ⟨t, w, hw_pos, ⟨d, ?_⟩, ⟨n, ?_⟩⟩
  · have hdw : d * w + d = d * (n * (3 + 4 * t)) := by
      calc d * w + d = d * (w + 1) := by ring
        _ = d * (n * (3 + 4 * t)) := by rw [Nat.sub_add_cancel hn3_one]
    have hcomm : w * d = k + 1 + t := by linarith
    exact hcomm.symm
  · exact (Nat.sub_add_cancel hn3_one).trans (Nat.mul_comm n (3 + 4 * t))

/-- Full equivalence for primes of the form `4 * k + 1`: `HasTypeA (4 * k + 1)` holds if and only
if there exist `t` and `w > 0` such that `w ∣ k + 1 + t` and `3 + 4 * t ∣ w + 1`. -/
theorem hasTypeA_four_mul_add_one_iff_of_prime {k : ℕ} (hp : (4 * k + 1).Prime) :
    HasTypeA (4 * k + 1) ↔ ∃ t w : ℕ, 0 < w ∧ w ∣ k + 1 + t ∧ 3 + 4 * t ∣ w + 1 := by
  constructor
  · intro h
    obtain ⟨d, n, hd, hn, hdvd⟩ := (hasTypeA_iff_exists_dvd_of_prime hp).mp h
    exact exists_dvd_modEq_of_dvd_add_four_mul hd hn hdvd
  · rintro ⟨t, w, hw_pos, hw_dvd, hw_mod⟩
    exact hasTypeA_of_dvd_modEq hw_pos hw_dvd hw_mod

/-- Congruence-notation variant of the `4 * k + 1` prime Type A characterization:
`HasTypeA (4 * k + 1)` holds if and only if there exist `t` and `w > 0` with `w ∣ k + 1 + t` and
`(w : ℤ) ≡ -1 [ZMOD (3 + 4 * t)]`. -/
theorem hasTypeA_four_mul_add_one_iff_intModEq_of_prime {k : ℕ} (hp : (4 * k + 1).Prime) :
    HasTypeA (4 * k + 1) ↔
      ∃ t w : ℕ, 0 < w ∧ w ∣ k + 1 + t ∧ (w : ℤ) ≡ -1 [ZMOD ((3 + 4 * t : ℕ) : ℤ)] := by
  rw [hasTypeA_four_mul_add_one_iff_of_prime hp]
  refine exists₂_congr fun t w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Int.natCast_dvd_natCast, Int.modEq_iff_dvd]
  have heq : (-1 : ℤ) - (w : ℤ) = -((w + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [heq, dvd_neg]

/-- The `t = 0` corollary: if `k + 1` has a divisor `w ≡ 2 [MOD 3]`, then `4 * k + 1` has a
Type A solution. -/
theorem hasTypeA_of_dvd_mod_three_eq_two {k w : ℕ} (hw_dvd : w ∣ k + 1) (hw_mod : w % 3 = 2) :
    HasTypeA (4 * k + 1) := by
  have hw_pos : 0 < w := by omega
  exact hasTypeA_of_dvd_modEq (t := 0) hw_pos (by simpa only [add_zero] using hw_dvd)
    ⟨(w + 1) / 3, by omega⟩

/-- Every natural number `w` with `w % 3 = 2` has a prime divisor `q` with `q % 3 = 2`. -/
theorem exists_prime_dvd_mod_three_eq_two {w : ℕ} (hw : w % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ w ∧ q % 3 = 2 := by
  have hw1 : w ≠ 1 := by omega
  set q := w.minFac
  have hq_prime : q.Prime := Nat.minFac_prime hw1
  have hq_dvd : q ∣ w := Nat.minFac_dvd w
  obtain ⟨r, hwr⟩ := hq_dvd
  have hq3_ne : q % 3 ≠ 0 := fun h0 ↦ by
    have hd3 : 3 ∣ w := (Nat.dvd_of_mod_eq_zero h0).trans ⟨r, hwr⟩
    omega
  rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with hq1 | hq2
  · have hr_lt : r < w := by
      have hw_pos : 0 < w := by omega
      have hq_gt : 1 < q := hq_prime.one_lt
      nlinarith
    have hr2 : r % 3 = 2 := by
      have hmul : (q * r) % 3 = 2 := hwr ▸ hw
      rw [Nat.mul_mod, hq1, one_mul, Nat.mod_mod] at hmul
      exact hmul
    obtain ⟨p, hp_prime, hp_dvd, hp2⟩ := exists_prime_dvd_mod_three_eq_two hr2
    exact ⟨p, hp_prime, hp_dvd.trans ⟨q, by rw [hwr, mul_comm]⟩, hp2⟩
  · exact ⟨q, hq_prime, ⟨r, hwr⟩, hq2⟩
termination_by w

/-- If `m` admits a divisor `w` with `w % 3 = 2`, then `m` admits a prime divisor `q` with
`q % 3 = 2`. -/
theorem exists_prime_dvd_of_dvd_mod_three_eq_two {m w : ℕ} (hw_dvd : w ∣ m)
    (hw_mod : w % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  obtain ⟨q, hq_prime, hqw, hq_mod⟩ := exists_prime_dvd_mod_three_eq_two hw_mod
  exact ⟨q, hq_prime, hqw.trans hw_dvd, hq_mod⟩

/-- The search for divisors `w ∣ m` with `w % 3 = 2` reduces strictly to prime divisors. -/
theorem exists_dvd_mod_three_eq_two_iff_prime {m : ℕ} :
    (∃ w : ℕ, w ∣ m ∧ w % 3 = 2) ↔ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 :=
  ⟨fun ⟨_, hwd, hwm⟩ ↦ exists_prime_dvd_of_dvd_mod_three_eq_two hwd hwm,
    fun ⟨q, _, hqd, hqm⟩ ↦ ⟨q, hqd, hqm⟩⟩

/-- Explicit Type A triple `(1, 1, 2)` for `2`. -/
theorem isTypeATriple_two : IsTypeATriple 2 1 1 2 := by
  rw [isTypeATriple_iff_eq]; decide

/-- Explicit Type A triple `(k + 1, 1, 2 * (4 * k + 3))` for `4 * k + 3`. -/
theorem isTypeATriple_four_mul_add_three (k : ℕ) :
    IsTypeATriple (4 * k + 3) (k + 1) 1 (2 * (4 * k + 3)) :=
  isTypeATriple_iff_eq.mpr ⟨by omega, by omega, Nat.one_pos, by omega, by ring⟩

/-- Every prime `p` with `p % 24 ≠ 1` admits a Type A solution. -/
theorem hasTypeA_of_prime_mod_twenty_four_ne_one {p : ℕ} (hp : p.Prime) (h24 : p % 24 ≠ 1) :
    HasTypeA p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact isTypeATriple_two.hasTypeA
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
  · set k := p / 4
    have hk_eq : 4 * k + 1 = p := by omega
    have hp_ge5 : 5 ≤ p := by omega
    have h3 : p % 3 ≠ 0 := fun h0 ↦ by
      have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hp).mp hd3 with h | h <;> omega
    rw [← hk_eq]
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hp31 | hp32
    · have hk_odd : 2 ∣ k + 1 := ⟨(k + 1) / 2, by omega⟩
      exact hasTypeA_of_dvd_mod_three_eq_two hk_odd rfl
    · have hk32 : (k + 1) % 3 = 2 := by omega
      exact hasTypeA_of_dvd_mod_three_eq_two dvd_rfl hk32
  · have hk_eq : 4 * (p / 4) + 3 = p := by omega
    exact hk_eq ▸ (isTypeATriple_four_mul_add_three (p / 4)).hasTypeA

/-! ### 4. Concrete Examples (`25`, `193`, and `2521`) -/

/-- `25` admits a Type A solution (`4 / 25 = 1 / 10 + 1 / 25 + 1 / 50`), inherited from `5`. -/
theorem hasTypeA_twenty_five : HasTypeA 25 :=
  hasTypeA_five.mul_left (by decide : 0 < 5)

/-- The composite `25 = 4 * 6 + 1` has no `(t, w)` parameters satisfying `w > 0`,
`w ∣ 6 + 1 + t`, and `3 + 4 * t ∣ w + 1`, showing primality is necessary in the `4 * k + 1`
equivalence. -/
theorem not_exists_typeA_param_twenty_five :
    ¬ ∃ t w : ℕ, 0 < w ∧ w ∣ 6 + 1 + t ∧ 3 + 4 * t ∣ w + 1 := by
  rintro ⟨t, w, hw_pos, hw_dvd, hw_mod⟩
  have hw_le : w ≤ 7 + t := Nat.le_of_dvd (by omega) hw_dvd
  have hmod_le : 3 + 4 * t ≤ w + 1 := Nat.le_of_dvd (by omega) hw_mod
  have ht_le : t ≤ 1 := by omega
  have hw_lt : w ≤ 8 := by omega
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · obtain ⟨m, hm⟩ := hw_mod
    have hm_le : m ≤ 2 := by nlinarith
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · omega
    · have hw_eq : w = 2 := by omega
      subst hw_eq
      obtain ⟨a, ha⟩ := hw_dvd
      omega
    · have hw_eq : w = 5 := by omega
      subst hw_eq
      obtain ⟨a, ha⟩ := hw_dvd
      omega
  · obtain ⟨m, hm⟩ := hw_mod
    have hm_le : m ≤ 1 := by nlinarith
    have hw_eq : w = 6 := by omega
    subst hw_eq
    omega

private def noTypeAParamN (k t : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => ((k + 1 + t) % ((n + 1) * (3 + 4 * t) - 1) != 0) && noTypeAParamN k t n

private def noTypeAParamUpTo (k : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | t, m + 1 =>
      noTypeAParamN k t ((k + 2 + t) / (3 + 4 * t)) && noTypeAParamUpTo k (t + 1) m

private lemma noTypeAParamN_iff (k t N : ℕ) :
    noTypeAParamN k t N = true ↔
      ∀ n : ℕ, 1 ≤ n → n ≤ N → (k + 1 + t) % (n * (3 + 4 * t) - 1) ≠ 0 := by
  induction N with
  | zero => simp only [noTypeAParamN, true_iff]; intro n hn1 hn0; omega
  | succ N ih =>
      simp only [noTypeAParamN, Bool.and_eq_true, bne_iff_ne, ne_eq, ih]
      refine ⟨fun ⟨hhead, htail⟩ n hn1 hnN ↦ ?_,
        fun h ↦ ⟨h (N + 1) (by omega) le_rfl, fun n hn1 hnN ↦ h n hn1 (by omega)⟩⟩
      rcases eq_or_lt_of_le hnN with rfl | hlt
      · exact hhead
      · exact htail n hn1 (Nat.lt_succ_iff.mp hlt)

private lemma noTypeAParamUpTo_iff (k t₀ count : ℕ) :
    noTypeAParamUpTo k t₀ count = true ↔
      ∀ t : ℕ, t₀ ≤ t → t < t₀ + count →
        ∀ n : ℕ, 1 ≤ n → n ≤ (k + 2 + t) / (3 + 4 * t) →
          (k + 1 + t) % (n * (3 + 4 * t) - 1) ≠ 0 := by
  induction count generalizing t₀ with
  | zero =>
      simp only [noTypeAParamUpTo, add_zero, true_iff]
      intro t ht1 ht2; omega
  | succ count ih =>
      simp only [noTypeAParamUpTo, Bool.and_eq_true, noTypeAParamN_iff, ih]
      refine ⟨fun ⟨hhead, htail⟩ t ht1 ht2 n hn1 hnN ↦ ?_, fun h ↦
        ⟨h t₀ le_rfl (by omega), fun t ht1 ht2 n hn1 hnN ↦ h t (by omega) (by omega) n hn1 hnN⟩⟩
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · exact hhead n hn1 hnN
      · exact htail t hlt (by omega) n hn1 hnN

private lemma not_hasTypeA_of_prime_of_check {k T : ℕ} (hp : (4 * k + 1).Prime)
    (hbound : ∀ t n : ℕ, 0 < n → n * (3 + 4 * t) - 1 ∣ k + 1 + t →
      n * (3 + 4 * t) ≤ k + 2 + t → t < T)
    (hcheck : ∀ t : ℕ, t < T → ∀ n : ℕ, 1 ≤ n → n ≤ (k + 2 + t) / (3 + 4 * t) →
      (k + 1 + t) % (n * (3 + 4 * t) - 1) ≠ 0) :
    ¬ HasTypeA (4 * k + 1) := by
  intro h
  obtain ⟨t, w, hw_pos, hw_dvd, hw_mod⟩ := (hasTypeA_four_mul_add_one_iff_of_prime hp).mp h
  obtain ⟨n, hn_eq⟩ := hw_mod
  have hmul_pos : 0 < (3 + 4 * t) * n := by rw [← hn_eq]; omega
  have hn_pos : 0 < n := Nat.pos_of_mul_pos_left hmul_pos
  have hw_eq : w = n * (3 + 4 * t) - 1 := by
    rw [Nat.mul_comm] at hn_eq
    omega
  have hw_le : w ≤ k + 1 + t := Nat.le_of_dvd (by omega) hw_dvd
  have hmul_le : n * (3 + 4 * t) ≤ k + 2 + t := by omega
  have htT : t < T := hbound t n hn_pos (hw_eq ▸ hw_dvd) hmul_le
  have hn_le : n ≤ (k + 2 + t) / (3 + 4 * t) :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 3 + 4 * t)).mpr hmul_le
  have hmod0 : (k + 1 + t) % (n * (3 + 4 * t) - 1) = 0 :=
    Nat.mod_eq_zero_of_dvd (hw_eq ▸ hw_dvd)
  exact hcheck t htT n hn_pos hn_le hmod0

/-- The prime `193` admits no Type A solution. -/
theorem not_hasTypeA_193 : ¬ HasTypeA 193 := by
  change ¬ HasTypeA (4 * 48 + 1)
  have hp : (4 * 48 + 1).Prime := by norm_num
  have hchk : noTypeAParamUpTo 48 0 16 = true := by decide
  refine not_hasTypeA_of_prime_of_check hp (fun t n hn _ hmul ↦ ?_)
    (fun t ht n hn1 hn_le ↦ (noTypeAParamUpTo_iff 48 0 16).mp hchk t (Nat.zero_le t) ht n hn1
      hn_le)
  have h34 : 3 + 4 * t ≤ n * (3 + 4 * t) := Nat.le_mul_of_pos_left (3 + 4 * t) hn
  omega

/-- The prime `2521` admits no Type A solution. -/
theorem not_hasTypeA_2521 : ¬ HasTypeA 2521 := by
  change ¬ HasTypeA (4 * 630 + 1)
  have hp : (4 * 630 + 1).Prime := by norm_num
  have hc0 : noTypeAParamUpTo 630 0 1 = true := by decide
  have hc1 : noTypeAParamUpTo 630 1 4 = true := by decide
  have hc2 : noTypeAParamUpTo 630 5 15 = true := by decide
  have hc3 : noTypeAParamUpTo 630 20 70 = true := by decide
  refine not_hasTypeA_of_prime_of_check (T := 90) hp (fun t n hn hdvd hmul ↦ ?_)
    (fun t ht n hn1 hn_le ↦ ?_)
  · by_contra ht90
    have ht_ge : 90 ≤ t := by omega
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · rw [one_mul] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | hq2
      · simp at hq
      · omega
      · have h2q : (3 + 4 * t - 1) * 2 ≤ (3 + 4 * t - 1) * q :=
          Nat.mul_le_mul_left (3 + 4 * t - 1) hq2
        rw [← hq] at h2q
        omega
    · have : 2 * (3 + 4 * t) ≤ n * (3 + 4 * t) := Nat.mul_le_mul_right (3 + 4 * t) hn2
      omega
  · rcases (by omega : t < 1 ∨ (1 ≤ t ∧ t < 5) ∨ (5 ≤ t ∧ t < 20) ∨ (20 ≤ t ∧ t < 90)) with
        h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
    · exact (noTypeAParamUpTo_iff 630 0 1).mp hc0 t (Nat.zero_le t) h0 n hn1 hn_le
    · exact (noTypeAParamUpTo_iff 630 1 4).mp hc1 t h1a h1b n hn1 hn_le
    · exact (noTypeAParamUpTo_iff 630 5 15).mp hc2 t h2a h2b n hn1 hn_le
    · exact (noTypeAParamUpTo_iff 630 20 70).mp hc3 t h3a h3b n hn1 hn_le

end Papers.arxiv_2404_01508
