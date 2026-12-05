module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, Anwar Irmatov, "On the
   matching arrangement of a graph, improper weight function problem and its application",
   arXiv:2411.19351, https://arxiv.org/abs/2411.19351. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19351.Defs
public import Papers.arxiv_2411_19351.AltWeightedPathNP

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Easy `K_m` Peeling Algorithm, Bolotnikov–Irmatov Cryptosystem, and Figure 7 (`§4`)

Formalizes the remaining content of Section 4 of Bolotnikov and Irmatov, *"On the matching
arrangement of a graph, improper weight function problem and its application"* (`arXiv:2411.19351`,
lines 895--1038; Figure 7 `crypt_simple.eps.png`):

- **Easy `K_m` peeling solver (`bolotnikov_irmatov.tex:895-965`, `Case-1 Erratum #2`)**:
  uniqueness and completeness of `peelingStep` and `peelingLoop` for `m ≥ 2` and prime
  `p > 2 * 3^(m - 2)` (hence also under the paper's `p > 2 * 3^(m - 1)`), together with the
  literal index-shift disproof `literalPeelingFormula_mismatch`.
- **Cryptosystem correctness & even-path disambiguation (`bolotnikov_irmatov.tex:966-1025`)**:
  `cryptosystem_decrypt_eq`, `encrypt_reverse_eq_of_odd`, `encrypt_rotate_two_eq`,
  `encrypt_reverse_eq_neg_of_even`, and `encrypt_reverse_ne_of_even`.
- **Figure 7 concrete cryptosystem (`crypt_simple.eps.png`, `Case-1 Erratum #3`)**:
  disproof of the printed `M[3,3] = 29` entry (`fig7PrintedMat_mul_a_ne`,
  `fig7PrintedMat_peel_NO_eq_none`) and full verification of the repaired `M[3,3] = 19`
  cryptosystem (`fig7Cryptosystem`, decryption of `"NO"`, and reversal disambiguation).

## Source correspondence

`bolotnikov_irmatov.tex` (`arXiv:2411.19351`, `§4`, lines
895--1038; Figure 7 `crypt_simple.eps.png`).

## Formalization Notes

- **Case-1 Erratum #2 (`bolotnikov_irmatov.tex:903-914, 934-950`)**: while lines `900-903`
  already define `W` with `3^(r - q - 1)`, the lookup set `{3^(i-1), p-3^(i-1)} ∪ {3^j - 3^i,
  p-3^j+3^i}` (`1 ≤ i < j ≤ m`) omits `3^1 - 3^0 = 2` and breaks `|...| = m(m+1)` via `3^3 - 3^1 ≡
  3^0 (mod 23)`, lines `934-939` allow `b = m - 1` (`v_{m+1}`), and step 1 (`945-950`) writes
  `(v_1, v_i)` instead of `(v_1, v_{i+2})`; witnessed by `literalPeelingFormula_mismatch`. Works
  sharply for `p > 2 * 3^(m - 2)`.
- **Case-1 Erratum #3 (`crypt_simple.eps.png`)**: entry `(4, 4)` printed as `29` gives
  `M_29 W(a) = (1, 1, 0, 11) ≠ (1, 1, 0, 0)` and `peelingLoop 4 23 (M_29 (W(c) - W(e))) = none`
  (`fig7PrintedMat_mul_a_ne`, `fig7PrintedMat_peel_NO_eq_none`). Repaired to `19` in
  `fig7Cryptosystem`.
-/

public section

namespace Papers.arxiv_2411_19351

open SimpleGraph

/-! ### 1. Superincreasing Base-3 Uniqueness and Peeling Helpers (`§4`) -/

section PeelingSolver

private lemma three_pow_add_ne_three_pow (a b c : ℕ) : 3 ^ a + 3 ^ b ≠ 3 ^ c := by
  intro h
  wlog hab : a ≤ b generalizing a b
  · exact this b a (by omega) (by omega)
  have hpow : 3 ^ a ∣ 3 ^ b := Nat.pow_dvd_pow 3 hab
  obtain ⟨q, hq⟩ := hpow
  have hc_ge : a ≤ c := by
    by_contra hlt
    have hd1 : 3 ^ (c + 1) ∣ 3 ^ a := Nat.pow_dvd_pow 3 (Nat.lt_of_not_ge hlt)
    have hd2 : 3 ^ (c + 1) ∣ 3 ^ b := Nat.pow_dvd_pow 3 (by omega)
    have hle : 3 ^ (c + 1) ≤ 3 ^ c := Nat.le_of_dvd (by positivity) (h ▸ Nat.dvd_add hd1 hd2)
    have hgt : 3 ^ c < 3 ^ (c + 1) := by
      rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) (by decide)
    omega
  obtain ⟨r, hr⟩ := Nat.pow_dvd_pow 3 hc_ge
  have hpos : 0 < 3 ^ a := by positivity
  have h2 : 1 + q = r := Nat.eq_of_mul_eq_mul_left hpos (by nlinarith)
  by_cases ha_b : a = b
  · subst ha_b
    have hq1 : q = 1 := by nlinarith
    subst hq1
    have hc_gt : c > a := by
      by_contra hle
      have : r ≤ 1 := by
        nlinarith [Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.le_of_not_lt hle)]
      omega
    have hd3 : 3 ∣ r := (Nat.mul_dvd_mul_iff_left hpos).mp
      (hr ▸ (pow_succ 3 a ▸ Nat.pow_dvd_pow 3 hc_gt))
    omega
  · have hq3 : 3 ∣ q := (Nat.mul_dvd_mul_iff_left hpos).mp
      (hq ▸ (pow_succ 3 a ▸ Nat.pow_dvd_pow 3 (by omega : a + 1 ≤ b)))
    have hq_pos : 0 < q := by
      have : 3 ^ a < 3 ^ b := Nat.pow_lt_pow_right (by decide) (by omega)
      nlinarith
    have hc_gt : a < c := by
      by_contra hle; have hca : c = a := by omega
      subst hca; nlinarith
    have hr3 : 3 ∣ r := (Nat.mul_dvd_mul_iff_left hpos).mp
      (hr ▸ (pow_succ 3 a ▸ Nat.pow_dvd_pow 3 hc_gt))
    omega

private lemma three_pow_add_eq_add_iff (a b c d : ℕ) :
    3 ^ a + 3 ^ d = 3 ^ b + 3 ^ c ↔ (a = b ∧ d = c) ∨ (a = c ∧ d = b) := by
  constructor
  · intro h
    wlog had : a ≤ d generalizing a d
    · exact ((this d a (by omega) (by omega)).symm).imp And.symm And.symm
    wlog hbc : b ≤ c generalizing b c
    · exact (this c b (by omega) (by omega)).symm
    rcases lt_trichotomy a b with hab | rfl | hba
    · exfalso
      have hpa : 0 < 3 ^ a := by positivity
      obtain ⟨qb, hqb⟩ := Nat.pow_dvd_pow 3 hab.le
      obtain ⟨qc, hqc⟩ := Nat.pow_dvd_pow 3 (by omega : a ≤ c)
      obtain ⟨qd, hqd⟩ := Nat.pow_dvd_pow 3 had
      have hsum : 1 + qd = qb + qc := Nat.eq_of_mul_eq_mul_left hpa (by nlinarith)
      have hqb3 : 3 ∣ qb := (Nat.mul_dvd_mul_iff_left hpa).mp
        (hqb ▸ (pow_succ 3 a ▸ Nat.pow_dvd_pow 3 hab))
      have hqc3 : 3 ∣ qc := (Nat.mul_dvd_mul_iff_left hpa).mp
        (hqc ▸ (pow_succ 3 a ▸ Nat.pow_dvd_pow 3 (by omega : a + 1 ≤ c)))
      by_cases had' : a = d
      · subst had'; have hqd1 : qd = 1 := by nlinarith
        omega
      · have hqd3 : 3 ∣ qd := (Nat.mul_dvd_mul_iff_left hpa).mp
          (hqd ▸ (pow_succ 3 a ▸ Nat.pow_dvd_pow 3 (by omega : a + 1 ≤ d)))
        omega
    · have hdc : 3 ^ d = 3 ^ c := by omega
      exact Or.inl ⟨rfl, Nat.pow_right_injective (by decide : 1 < 3) hdc⟩
    · exfalso
      have hpb : 0 < 3 ^ b := by positivity
      obtain ⟨qa, hqa⟩ := Nat.pow_dvd_pow 3 hba.le
      obtain ⟨qd, hqd⟩ := Nat.pow_dvd_pow 3 (by omega : b ≤ d)
      obtain ⟨qc, hqc⟩ := Nat.pow_dvd_pow 3 hbc
      have hsum : qa + qd = 1 + qc := Nat.eq_of_mul_eq_mul_left hpb (by nlinarith)
      have hqa3 : 3 ∣ qa := (Nat.mul_dvd_mul_iff_left hpb).mp
        (hqa ▸ (pow_succ 3 b ▸ Nat.pow_dvd_pow 3 hba))
      have hqd3 : 3 ∣ qd := (Nat.mul_dvd_mul_iff_left hpb).mp
        (hqd ▸ (pow_succ 3 b ▸ Nat.pow_dvd_pow 3 (by omega : b + 1 ≤ d)))
      by_cases hbc' : b = c
      · subst hbc'; have hqc1 : qc = 1 := by nlinarith
        omega
      · have hqc3 : 3 ∣ qc := (Nat.mul_dvd_mul_iff_left hpb).mp
          (hqc ▸ (pow_succ 3 b ▸ Nat.pow_dvd_pow 3 (by omega : b + 1 ≤ c)))
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

private lemma zmod_eq_of_bound {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : x.natAbs ≤ (p - 1) / 2) (hy : y.natAbs ≤ (p - 1) / 2)
    (heq : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have hsub : ((x - y : ℤ) : ZMod p) = 0 := by push_cast; exact sub_eq_zero.mpr heq
  have hdvd : (p : ℤ) ∣ (x - y) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
  have hdvd_nat : p ∣ (x - y).natAbs := Int.natCast_dvd.mp hdvd
  have hlt : (x - y).natAbs < p := by
    have hp2 : 2 ≤ p := hp.two_le
    have htri : (x - y).natAbs ≤ x.natAbs + y.natAbs := by
      have := Int.natAbs_add_le x (-y)
      simpa [sub_eq_add_neg, Int.natAbs_neg] using this
    omega
  have hz : (x - y).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)

private lemma three_pow_le_half_pred {m p a : ℕ} (hp_gt : 2 * 3 ^ (m - 2) < p)
    (ha : a ≤ m - 2) : (3 ^ a : ℤ).natAbs ≤ (p - 1) / 2 := by
  have h1 : 3 ^ a ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) ha
  have h2 : 2 * 3 ^ a ≤ p - 1 := by omega
  change 3 ^ a ≤ (p - 1) / 2; omega

private lemma three_pow_sub_natAbs_le {m p a b : ℕ} (hp_gt : 2 * 3 ^ (m - 2) < p)
    (ha : a ≤ m - 2) (hb : b ≤ m - 2) :
    (((3 : ℤ) ^ a - (3 : ℤ) ^ b).natAbs) ≤ (p - 1) / 2 := by
  have h1 : 3 ^ a ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) ha
  have h2 : 3 ^ b ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hb
  have habs : ((3 : ℤ) ^ a - (3 : ℤ) ^ b).natAbs ≤ 3 ^ (m - 2) := by
    have h3a : (0 : ℤ) ≤ (3 : ℤ) ^ a := by positivity
    have h3b : (0 : ℤ) ≤ (3 : ℤ) ^ b := by positivity
    have h3m : (3 : ℤ) ^ a ≤ (3 : ℤ) ^ (m - 2) := by exact_mod_cast h1
    have h3m' : (3 : ℤ) ^ b ≤ (3 : ℤ) ^ (m - 2) := by exact_mod_cast h2
    have hle_z : ((((3 : ℤ) ^ a - (3 : ℤ) ^ b).natAbs : ℕ) : ℤ) ≤ ((3 ^ (m - 2) : ℕ) : ℤ) := by
      push_cast
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact Int.ofNat_le.mp hle_z
  omega

private lemma three_pow_zmod_ne_zero {m p a : ℕ} (hp : p.Prime) (hp_gt : 2 * 3 ^ (m - 2) < p)
    (ha : a ≤ m - 2) : (3 : ZMod p) ^ a ≠ 0 := by
  intro h
  have hz := zmod_eq_of_bound hp (three_pow_le_half_pred hp_gt ha)
    (by simp : (0 : ℤ).natAbs ≤ (p - 1) / 2) (by push_cast; exact h)
  have : (0 : ℤ) < (3 : ℤ) ^ a := by positivity
  linarith

private lemma three_pow_zmod_inj {m p a b : ℕ} (hp : p.Prime) (hp_gt : 2 * 3 ^ (m - 2) < p)
    (ha : a ≤ m - 2) (hb : b ≤ m - 2) (h : (3 : ZMod p) ^ a = (3 : ZMod p) ^ b) : a = b :=
  Nat.pow_right_injective (by decide : 1 < 3) (by
    have hz := zmod_eq_of_bound hp (three_pow_le_half_pred hp_gt ha)
      (three_pow_le_half_pred hp_gt hb) (by push_cast; exact h)
    exact_mod_cast hz)

private lemma three_pow_zmod_ne_neg {m p a b : ℕ} (hp : p.Prime) (hp_gt : 2 * 3 ^ (m - 2) < p)
    (ha : a ≤ m - 2) (hb : b ≤ m - 2) :
    (3 : ZMod p) ^ a ≠ -((3 : ZMod p) ^ b) := by
  intro h
  have hb' : (-(3 : ℤ) ^ b).natAbs ≤ (p - 1) / 2 := by
    rw [Int.natAbs_neg]; exact three_pow_le_half_pred hp_gt hb
  have hz := zmod_eq_of_bound hp (three_pow_le_half_pred hp_gt ha) hb' (by push_cast; exact h)
  have : (0 : ℤ) < (3 : ℤ) ^ a := by positivity
  have : (0 : ℤ) < (3 : ℤ) ^ b := by positivity
  linarith

private lemma three_pow_zmod_sub_ne_zero {m p a b : ℕ} (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) (ha : a ≤ m - 2) (hb : b ≤ m - 2) (hab : a ≠ b) :
    (3 : ZMod p) ^ a - (3 : ZMod p) ^ b ≠ 0 := by
  intro h
  exact hab (three_pow_zmod_inj hp hp_gt ha hb (sub_eq_zero.mp h))

private lemma three_pow_zmod_ne_sub {m p a b c : ℕ} (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) (ha : a ≤ m - 2) (hb : b ≤ m - 2) (hc : c ≤ m - 2) :
    (3 : ZMod p) ^ a ≠ (3 : ZMod p) ^ b - (3 : ZMod p) ^ c := by
  intro h
  have hz := zmod_eq_of_bound hp (three_pow_le_half_pred hp_gt ha)
    (three_pow_sub_natAbs_le hp_gt hb hc) (by push_cast; exact h)
  have hnat : ((3 ^ a + 3 ^ c : ℕ) : ℤ) = ((3 ^ b : ℕ) : ℤ) := by push_cast; linarith
  exact three_pow_add_ne_three_pow a c b (Int.ofNat.inj hnat)

private lemma three_pow_zmod_neg_ne_sub {m p a b c : ℕ} (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) (ha : a ≤ m - 2) (hb : b ≤ m - 2) (hc : c ≤ m - 2) :
    -((3 : ZMod p) ^ a) ≠ (3 : ZMod p) ^ b - (3 : ZMod p) ^ c := by
  intro h
  have ha' : (-(3 : ℤ) ^ a).natAbs ≤ (p - 1) / 2 := by
    rw [Int.natAbs_neg]; exact three_pow_le_half_pred hp_gt ha
  have hz := zmod_eq_of_bound hp ha' (three_pow_sub_natAbs_le hp_gt hb hc)
    (by push_cast; exact h)
  have hnat : ((3 ^ a + 3 ^ b : ℕ) : ℤ) = ((3 ^ c : ℕ) : ℤ) := by push_cast; linarith
  exact three_pow_add_ne_three_pow a b c (Int.ofNat.inj hnat)

private lemma three_pow_zmod_sub_inj {m p a b c d : ℕ} (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) (ha : a ≤ m - 2) (hb : b ≤ m - 2)
    (hc : c ≤ m - 2) (hd : d ≤ m - 2) (hab : a ≠ b)
    (h : (3 : ZMod p) ^ a - (3 : ZMod p) ^ b = (3 : ZMod p) ^ c - (3 : ZMod p) ^ d) :
    a = c ∧ b = d := by
  have hz := zmod_eq_of_bound hp (three_pow_sub_natAbs_le hp_gt ha hb)
    (three_pow_sub_natAbs_le hp_gt hc hd) (by push_cast; exact h)
  have hnat : ((3 ^ a + 3 ^ d : ℕ) : ℤ) = ((3 ^ c + 3 ^ b : ℕ) : ℤ) := by push_cast; linarith
  rcases (three_pow_add_eq_add_iff a c b d).mp (Int.ofNat.inj hnat) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.symm⟩
  · exact (hab h1).elim

private lemma findSome?_eq_some_of_unique {α β : Type*} (L : List α) (f : α → Option β)
    (x₀ : α) (hx₀ : x₀ ∈ L) (y : β) (hy : f x₀ = some y)
    (huniq : ∀ x ∈ L, (f x).isSome → x = x₀) : L.findSome? f = some y := by
  induction L with
  | nil => cases hx₀
  | cons a as ih =>
    by_cases ha : a = x₀
    · subst ha; simp [List.findSome?, hy]
    · have hnone : f a = none := by
        cases hfa : f a with
        | none => rfl
        | some b => exact (ha (huniq a (by simp) (by simp [hfa]))).elim
      have hx₀' : x₀ ∈ as := (List.mem_cons.mp hx₀).resolve_left (Ne.symm ha)
      simp [List.findSome?, hnone, ih hx₀' fun x hx hs ↦ huniq x (List.mem_cons_of_mem a hx) hs]

private lemma findSome?_eq_none {α β : Type*} (L : List α) (f : α → Option β)
    (hnone : ∀ x ∈ L, f x = none) : L.findSome? f = none := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp [List.findSome?, hnone a (by simp), ih fun x hx ↦ hnone x (List.mem_cons_of_mem a hx)]

private lemma peelingStep_posScan_eq_some {m p : ℕ} (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) {i j : Fin m} (hij : i < j) {B : Fin m → ZMod p}
    (hB : B i = (3 : ZMod p) ^ (j.1 - i.1 - 1)) :
    ((List.finRange m).findSome? fun j' ↦
      if h : i < j' then
        if (3 : ZMod p) ^ (j'.1 - i.1 - 1) = B i then
          some (({⟨s(i, j'), h.ne⟩} : Finset (completeGraph (Fin m)).edgeSet),
            fun t ↦ B t - easyKmWeights m p ⟨s(i, j'), h.ne⟩ t)
        else none
      else none) =
      some (({⟨s(i, j), hij.ne⟩} : Finset (completeGraph (Fin m)).edgeSet),
        fun t ↦ B t - easyKmWeights m p ⟨s(i, j), hij.ne⟩ t) := by
  have hj_le : j.1 - i.1 - 1 ≤ m - 2 := by omega
  refine findSome?_eq_some_of_unique _ _ j (List.mem_finRange j) _
    (by simp only [hij, ↓reduceDIte, hB, ↓reduceIte]) fun j' _ hs ↦ ?_
  by_cases h' : i < j'
  · simp only [h', ↓reduceDIte] at hs
    split_ifs at hs with heq
    · have heq' : j'.1 - i.1 - 1 = j.1 - i.1 - 1 :=
        three_pow_zmod_inj hp hp_gt (by omega) hj_le (heq.trans hB)
      exact Fin.ext (by omega)
    · simp at hs
  · simp [h'] at hs

private lemma peelingStep_posScan_eq_none (m p : ℕ) (i : Fin m) (B : Fin m → ZMod p)
    (hne : ∀ j' : Fin m, i < j' → (3 : ZMod p) ^ (j'.1 - i.1 - 1) ≠ B i) :
    ((List.finRange m).findSome? fun j' ↦
      if h : i < j' then
        if (3 : ZMod p) ^ (j'.1 - i.1 - 1) = B i then
          some (({⟨s(i, j'), h.ne⟩} : Finset (completeGraph (Fin m)).edgeSet),
            fun t ↦ B t - easyKmWeights m p ⟨s(i, j'), h.ne⟩ t)
        else none
      else none) = none := by
  refine findSome?_eq_none _ _ fun j' _ ↦ ?_
  by_cases h' : i < j'
  · simp [h', hne j' h']
  · simp [h']

private lemma peelingStep_negScan_eq_some {m p : ℕ} (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) {i j : Fin m} (hij : i < j) {B : Fin m → ZMod p}
    (hB : B i = -((3 : ZMod p) ^ (j.1 - i.1 - 1))) :
    ((List.finRange m).findSome? fun j' ↦
      if h : i < j' then
        if -((3 : ZMod p) ^ (j'.1 - i.1 - 1)) = B i then
          some (({⟨s(i, j'), h.ne⟩} : Finset (completeGraph (Fin m)).edgeSet),
            fun t ↦ B t + easyKmWeights m p ⟨s(i, j'), h.ne⟩ t)
        else none
      else none) =
      some (({⟨s(i, j), hij.ne⟩} : Finset (completeGraph (Fin m)).edgeSet),
        fun t ↦ B t + easyKmWeights m p ⟨s(i, j), hij.ne⟩ t) := by
  have hj_le : j.1 - i.1 - 1 ≤ m - 2 := by omega
  refine findSome?_eq_some_of_unique _ _ j (List.mem_finRange j) _
    (by simp only [hij, ↓reduceDIte, hB, ↓reduceIte]) fun j' _ hs ↦ ?_
  by_cases h' : i < j'
  · simp only [h', ↓reduceDIte] at hs
    split_ifs at hs with heq
    · have heq' : j'.1 - i.1 - 1 = j.1 - i.1 - 1 :=
        three_pow_zmod_inj hp hp_gt (by omega) hj_le (neg_inj.mp (heq.trans hB))
      exact Fin.ext (by omega)
    · simp at hs
  · simp [h'] at hs

private lemma peelingStep_negScan_eq_none (m p : ℕ) (i : Fin m) (B : Fin m → ZMod p)
    (hne : ∀ j' : Fin m, i < j' → -((3 : ZMod p) ^ (j'.1 - i.1 - 1)) ≠ B i) :
    ((List.finRange m).findSome? fun j' ↦
      if h : i < j' then
        if -((3 : ZMod p) ^ (j'.1 - i.1 - 1)) = B i then
          some (({⟨s(i, j'), h.ne⟩} : Finset (completeGraph (Fin m)).edgeSet),
            fun t ↦ B t + easyKmWeights m p ⟨s(i, j'), h.ne⟩ t)
        else none
      else none) = none := by
  refine findSome?_eq_none _ _ fun j' _ ↦ ?_
  by_cases h' : i < j'
  · simp [h', hne j' h']
  · simp [h']

/-- Peeling step when `B i = 0`. -/
theorem peelingStep_zero (m p : ℕ) (i : Fin m) {B : Fin m → ZMod p} (h0 : B i = 0) :
    peelingStep m p i B = some (∅, B) := by
  rw [peelingStep_def]
  simp only [h0, ↓reduceIte]

/-- Peeling step when `B i = 3^(j - i - 1)` for a higher-index vertex `j > i`. -/
theorem peelingStep_pos {m p : ℕ} (hp : p.Prime) (hp_gt : 2 * 3 ^ (m - 2) < p)
    {i j : Fin m} (hij : i < j) {B : Fin m → ZMod p}
    (hB : B i = (3 : ZMod p) ^ (j.1 - i.1 - 1)) :
    peelingStep m p i B =
      some ({⟨s(i, j), hij.ne⟩}, fun t ↦ B t - easyKmWeights m p ⟨s(i, j), hij.ne⟩ t) := by
  have hj_le : j.1 - i.1 - 1 ≤ m - 2 := by omega
  have hne0 : B i ≠ 0 := hB ▸ three_pow_zmod_ne_zero hp hp_gt hj_le
  rw [peelingStep_def]
  simp only [hne0, ↓reduceIte]
  rw [peelingStep_posScan_eq_some hp hp_gt hij hB]
  rfl

/-- Peeling step when `B i = -3^(j - i - 1)` for a higher-index vertex `j > i`. -/
theorem peelingStep_neg {m p : ℕ} (hp : p.Prime) (hp_gt : 2 * 3 ^ (m - 2) < p)
    {i j : Fin m} (hij : i < j) {B : Fin m → ZMod p}
    (hB : B i = -((3 : ZMod p) ^ (j.1 - i.1 - 1))) :
    peelingStep m p i B =
      some ({⟨s(i, j), hij.ne⟩}, fun t ↦ B t + easyKmWeights m p ⟨s(i, j), hij.ne⟩ t) := by
  have hj_le : j.1 - i.1 - 1 ≤ m - 2 := by omega
  have hne0 : B i ≠ 0 := hB ▸ neg_ne_zero.mpr (three_pow_zmod_ne_zero hp hp_gt hj_le)
  have hpos : ∀ j' : Fin m, i < j' → (3 : ZMod p) ^ (j'.1 - i.1 - 1) ≠ B i := fun j' hj' ↦
    hB ▸ three_pow_zmod_ne_neg hp hp_gt (by omega) hj_le
  rw [peelingStep_def]
  simp only [hne0, ↓reduceIte]
  rw [peelingStep_posScan_eq_none m p i B hpos, peelingStep_negScan_eq_some hp hp_gt hij hB]
  rfl

/-- Peeling step when `B i = 3^(j₁ - i - 1) - 3^(j₂ - i - 1)` for distinct `j₁, j₂ > i`. -/
theorem peelingStep_two {m p : ℕ} (hp : p.Prime) (hp_gt : 2 * 3 ^ (m - 2) < p)
    {i j₁ j₂ : Fin m} (h1 : i < j₁) (h2 : i < j₂) (hne : j₁ ≠ j₂) {B : Fin m → ZMod p}
    (hB : B i = (3 : ZMod p) ^ (j₁.1 - i.1 - 1) - (3 : ZMod p) ^ (j₂.1 - i.1 - 1)) :
    peelingStep m p i B =
      some ({⟨s(i, j₁), h1.ne⟩, ⟨s(i, j₂), h2.ne⟩},
        fun t ↦ B t - easyKmWeights m p ⟨s(i, j₁), h1.ne⟩ t +
          easyKmWeights m p ⟨s(i, j₂), h2.ne⟩ t) := by
  have hj1_le : j₁.1 - i.1 - 1 ≤ m - 2 := by omega
  have hj2_le : j₂.1 - i.1 - 1 ≤ m - 2 := by omega
  have hexp_ne : j₁.1 - i.1 - 1 ≠ j₂.1 - i.1 - 1 := fun he ↦ hne (Fin.ext (by omega))
  have hne0 : B i ≠ 0 := hB ▸ three_pow_zmod_sub_ne_zero hp hp_gt hj1_le hj2_le hexp_ne
  have hpos : ∀ j' : Fin m, i < j' → (3 : ZMod p) ^ (j'.1 - i.1 - 1) ≠ B i := fun j' hj' ↦
    hB ▸ three_pow_zmod_ne_sub hp hp_gt (by omega) hj1_le hj2_le
  have hneg : ∀ j' : Fin m, i < j' → -((3 : ZMod p) ^ (j'.1 - i.1 - 1)) ≠ B i := fun j' hj' ↦
    hB ▸ three_pow_zmod_neg_ne_sub hp hp_gt (by omega) hj1_le hj2_le
  rw [peelingStep_def]
  simp only [hne0, ↓reduceIte]
  rw [peelingStep_posScan_eq_none m p i B hpos, peelingStep_negScan_eq_none m p i B hneg]
  have htwo_row : (List.finRange m).findSome? (fun k₂ ↦
      if h1' : i < j₁ then
        if h2' : i < k₂ then
          if j₁ ≠ k₂ then
            if (3 : ZMod p) ^ (j₁.1 - i.1 - 1) - (3 : ZMod p) ^ (k₂.1 - i.1 - 1) = B i then
              some (({⟨s(i, j₁), h1'.ne⟩, ⟨s(i, k₂), h2'.ne⟩} :
                  Finset (completeGraph (Fin m)).edgeSet),
                fun t ↦ B t - easyKmWeights m p ⟨s(i, j₁), h1'.ne⟩ t +
                  easyKmWeights m p ⟨s(i, k₂), h2'.ne⟩ t)
            else none
          else none
        else none
      else none) =
      some (({⟨s(i, j₁), h1.ne⟩, ⟨s(i, j₂), h2.ne⟩} :
          Finset (completeGraph (Fin m)).edgeSet),
        fun t ↦ B t - easyKmWeights m p ⟨s(i, j₁), h1.ne⟩ t +
          easyKmWeights m p ⟨s(i, j₂), h2.ne⟩ t) := by
    refine findSome?_eq_some_of_unique _ _ j₂ (List.mem_finRange j₂) _
      (by simp only [h1, h2, hne, hB, ↓reduceDIte, ↓reduceIte, ne_eq, not_false_eq_true])
      fun k₂ _ hs ↦ ?_
    by_cases h2' : i < k₂
    · simp only [h1, h2', ↓reduceDIte] at hs
      split_ifs at hs with hk_ne heq
      · have hpair := three_pow_zmod_sub_inj hp hp_gt hj1_le (by omega) hj1_le hj2_le
          (fun he ↦ hk_ne (Fin.ext (by omega))) (heq.trans hB)
        exact Fin.ext (by omega)
      · simp at hs
      · simp at hs
    · simp [h1, h2'] at hs
  have htwo : (List.finRange m).findSome? (fun k₁ ↦ (List.finRange m).findSome? fun k₂ ↦
      if h1' : i < k₁ then
        if h2' : i < k₂ then
          if k₁ ≠ k₂ then
            if (3 : ZMod p) ^ (k₁.1 - i.1 - 1) - (3 : ZMod p) ^ (k₂.1 - i.1 - 1) = B i then
              some (({⟨s(i, k₁), h1'.ne⟩, ⟨s(i, k₂), h2'.ne⟩} :
                  Finset (completeGraph (Fin m)).edgeSet),
                fun t ↦ B t - easyKmWeights m p ⟨s(i, k₁), h1'.ne⟩ t +
                  easyKmWeights m p ⟨s(i, k₂), h2'.ne⟩ t)
            else none
          else none
        else none
      else none) =
      some (({⟨s(i, j₁), h1.ne⟩, ⟨s(i, j₂), h2.ne⟩} :
          Finset (completeGraph (Fin m)).edgeSet),
        fun t ↦ B t - easyKmWeights m p ⟨s(i, j₁), h1.ne⟩ t +
          easyKmWeights m p ⟨s(i, j₂), h2.ne⟩ t) := by
    refine findSome?_eq_some_of_unique _ _ j₁ (List.mem_finRange j₁) _ htwo_row fun k₁ _ hs ↦ ?_
    by_contra hk₁_ne
    have hnone_row : ((List.finRange m).findSome? fun k₂ ↦
        if h1' : i < k₁ then
          if h2' : i < k₂ then
            if k₁ ≠ k₂ then
              if (3 : ZMod p) ^ (k₁.1 - i.1 - 1) - (3 : ZMod p) ^ (k₂.1 - i.1 - 1) = B i then
                some (({⟨s(i, k₁), h1'.ne⟩, ⟨s(i, k₂), h2'.ne⟩} :
                    Finset (completeGraph (Fin m)).edgeSet),
                  fun t ↦ B t - easyKmWeights m p ⟨s(i, k₁), h1'.ne⟩ t +
                    easyKmWeights m p ⟨s(i, k₂), h2'.ne⟩ t)
              else none
            else none
          else none
        else none) = none := by
      refine findSome?_eq_none _ _ fun k₂ _ ↦ ?_
      by_cases h1' : i < k₁ <;> by_cases h2' : i < k₂ <;> by_cases hne' : k₁ ≠ k₂
      · have hne_sub : (3 : ZMod p) ^ (k₁.1 - i.1 - 1) - (3 : ZMod p) ^ (k₂.1 - i.1 - 1) ≠ B i := by
          intro heq
          have hpair := three_pow_zmod_sub_inj hp hp_gt (by omega) (by omega) hj1_le hj2_le
            (fun he ↦ hne' (Fin.ext (by omega))) (heq.trans hB)
          exact hk₁_ne (Fin.ext (by omega))
        simp [h1', h2', hne', hne_sub]
      all_goals simp [h1', h2', hne']
    rw [hnone_row] at hs
    simp at hs
  rw [htwo]; rfl

private def edgeMinVert {m : ℕ} (e : (completeGraph (Fin m)).edgeSet) : Fin m :=
  Sym2.lift ⟨min, fun a b ↦ min_comm a b⟩ e.1

private lemma edgeMinVert_mk {m : ℕ} {q r : Fin m} (h : q ≠ r) :
    edgeMinVert (⟨s(q, r), h⟩ : (completeGraph (Fin m)).edgeSet) = min q r := rfl

private lemma edgeMinVert_lt_pred {m : ℕ} (e : (completeGraph (Fin m)).edgeSet) :
    (edgeMinVert e).1 < m - 1 := by
  rcases e with ⟨e, he⟩
  refine Sym2.ind (fun q r hqr ↦ ?_) e he
  have hne : q ≠ r := hqr
  change (min q r).1 < m - 1
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · rw [min_eq_left (Fin.le_def.mpr hlt.le)]; omega
  · rw [min_eq_right (Fin.le_def.mpr hlt.le)]; omega

private lemma edge_eq_of_minVert {m : ℕ} {i : Fin m} {e : (completeGraph (Fin m)).edgeSet}
    (h : edgeMinVert e = i) :
    ∃ (j : Fin m) (hij : i < j), e = ⟨s(i, j), hij.ne⟩ := by
  rcases e with ⟨e, he⟩
  revert he h
  refine Sym2.ind (fun q r hqr hmin ↦ ?_) e
  have hne : q ≠ r := hqr
  change min q r = i at hmin
  rcases lt_or_gt_of_ne hne with hqr' | hrq'
  · rw [min_eq_left hqr'.le] at hmin
    subst hmin
    exact ⟨r, hqr', rfl⟩
  · rw [min_eq_right hrq'.le] at hmin
    subst hmin
    exact ⟨q, hrq', Subtype.ext Sym2.eq_swap⟩

private lemma easyKmWeights_eval_of_lt_minVert {m p : ℕ} {i : Fin m}
    {e : (completeGraph (Fin m)).edgeSet} (h : i < edgeMinVert e) :
    easyKmWeights m p e i = 0 := by
  rcases edge_eq_of_minVert (e := e) rfl with ⟨j, hmj, he⟩
  rw [he, easyKmWeights_of_lt m p hmj i]
  split_ifs with h1 h2
  · exact (h.ne h1).elim
  · exact ((h.trans hmj).ne h2).elim
  · rfl

private lemma altEdgeSum_eq_sum_fin_km {m p : ℕ}
    (W : (completeGraph (Fin m)).edgeSet → (Fin m → ZMod p))
    (es : List (completeGraph (Fin m)).edgeSet) :
    altEdgeSum W es = ∑ t : Fin es.length, ((-1 : ℤ) ^ t.1) • W (es[t.1]'t.2) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [altEdgeSum_cons, ih]; simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, sub_eq_add_neg]
    congr 1; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ, mul_smul, neg_one_smul, smul_neg]

private lemma matchingSequence_touch_cases {V : Type*} {G : SimpleGraph V} {es : List G.edgeSet}
    (hes : G.IsMatchingSequence es) (v : V) :
    ∃ S : List (Fin es.length), S.Nodup ∧ S.length ≤ 2 ∧
      (∀ t : Fin es.length, t ∈ S ↔ v ∈ (es[t.1]'t.2).1) ∧
      (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → t₁.1 % 2 ≠ t₂.1 % 2) := by
  have heq_touch : ∀ (u₁ u₂ : V) (w : G.Walk u₁ u₂) (t : Fin w.edgeSeq.length),
      v ∈ (w.edgeSeq[t.1]'t.2).1 ↔ w.getVert t.1 = v ∨ w.getVert (t.1 + 1) = v := by
    intro u₁ u₂ w t
    have hget : (w.edgeSeq[t.1]'t.2).1 = s(w.getVert t.1, w.getVert (t.1 + 1)) := by
      suffices h : ∀ {u₁ u₂} (w : G.Walk u₁ u₂) (k : ℕ) (hk : k < w.edgeSeq.length),
          (w.edgeSeq[k]'hk).1 = s(w.getVert k, w.getVert (k + 1)) from h w t.1 t.2
      intro u₁ u₂ w
      induction w with
      | nil => intro k hk; simp at hk
      | cons _ q ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k' =>
          simpa [Walk.edgeSeq_cons, Walk.getVert_cons_succ] using ih k' (by simpa using hk)
    rw [hget, Sym2.mem_iff]
    simp only [eq_comm]
  rcases (isMatchingSequence_iff G es).mp hes with
      ⟨u, u', P, hP, hnil, heq⟩ | ⟨u, C, hC, hEven, heq⟩
  · obtain rfl : es = P.edgeSeq :=
      List.map_injective_iff.mpr Subtype.val_injective (heq.trans P.map_val_edgeSeq.symm)
    by_cases hex : ∃ k ≤ P.length, P.getVert k = v
    · obtain ⟨k, hk, hkv⟩ := hex
      have hk_uniq : ∀ k' ≤ P.length, P.getVert k' = v → k' = k := fun k' hk' hk'v ↦
        hP.getVert_injOn hk' hk (hk'v.trans hkv.symm)
      by_cases hk0 : k = 0
      · subst hk0
        have hpos : 0 < P.edgeSeq.length := by
          rw [Walk.length_edgeSeq]; exact Walk.not_nil_iff_lt_length.mp hnil
        refine ⟨[⟨0, hpos⟩], List.nodup_singleton _, by simp, fun t ↦ ?_, fun _ h1 _ h2 hne ↦ by
          simp only [List.mem_singleton] at h1 h2; exact (hne (h1.trans h2.symm)).elim⟩
        rw [List.mem_singleton, heq_touch, Fin.ext_iff]
        have htL : t.1 < P.length := by simpa [Walk.length_edgeSeq] using t.2
        exact ⟨fun h0 ↦ Or.inl (h0 ▸ hkv),
          fun h ↦ h.elim (fun h1 ↦ hk_uniq _ htL.le h1) fun h2 ↦
            by have := hk_uniq _ htL h2; omega⟩
      · by_cases hkL : k = P.length
        · subst hkL
          have hpos : 0 < P.edgeSeq.length := by
            rw [Walk.length_edgeSeq]; exact Walk.not_nil_iff_lt_length.mp hnil
          let t0 : Fin P.edgeSeq.length := ⟨P.length - 1, by rw [Walk.length_edgeSeq]; omega⟩
          refine ⟨[t0], List.nodup_singleton _, by simp, fun t ↦ ?_, fun _ h1 _ h2 hne ↦ by
            simp only [List.mem_singleton] at h1 h2; exact (hne (h1.trans h2.symm)).elim⟩
          rw [List.mem_singleton, heq_touch, Fin.ext_iff]
          have htL : t.1 < P.length := by simpa [Walk.length_edgeSeq] using t.2
          exact ⟨fun h0 ↦ Or.inr (by
              dsimp only [t0] at h0; rw [show t.1 + 1 = P.length by omega]; exact hkv),
            fun h ↦ h.elim (fun h1 ↦ by have := hk_uniq _ htL.le h1; omega)
              fun h2 ↦ by have := hk_uniq _ htL h2; dsimp only [t0]; omega⟩
        · have hk_lt : k < P.length := lt_of_le_of_ne hk hkL
          let t1 : Fin P.edgeSeq.length := ⟨k - 1, by rw [Walk.length_edgeSeq]; omega⟩
          let t2 : Fin P.edgeSeq.length := ⟨k, by rw [Walk.length_edgeSeq]; exact hk_lt⟩
          have ht12 : t1 ≠ t2 := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [t1, t2] at this; omega
          refine ⟨[t1, t2], by simp [ht12], by simp, fun t ↦ ?_, fun a ha b hb hne ↦ ?_⟩
          · rw [List.mem_cons, List.mem_singleton, heq_touch]
            have htL : t.1 < P.length := by simpa [Walk.length_edgeSeq] using t.2
            refine ⟨fun h ↦ h.elim
                (fun h ↦ Or.inr (by rw [h, show t1.1 + 1 = k by dsimp only [t1]; omega]; exact hkv))
                (fun h ↦ Or.inl (by rw [h]; exact hkv)),
              fun h ↦ h.elim
                (fun h1 ↦ Or.inr (Fin.ext (hk_uniq _ htL.le h1)))
                (fun h2 ↦ Or.inl (Fin.ext (by
                  have := hk_uniq _ htL h2; dsimp only [t1]; omega)))⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hne rfl).elim
            · dsimp only [t1, t2]; omega
            · dsimp only [t1, t2]; omega
            · exact (hne rfl).elim
    · refine ⟨[], List.nodup_nil, by simp, fun t ↦ ?_, fun _ h ↦ by cases h⟩
      rw [heq_touch]; have htL : t.1 < P.length := by simpa [Walk.length_edgeSeq] using t.2
      simp only [List.not_mem_nil, false_iff, not_or]
      exact ⟨fun h ↦ hex ⟨t.1, htL.le, h⟩, fun h ↦ hex ⟨t.1 + 1, htL, h⟩⟩
  · obtain rfl : es = C.edgeSeq :=
      List.map_injective_iff.mpr Subtype.val_injective (heq.trans C.map_val_edgeSeq.symm)
    have h3 : 3 ≤ C.length := hC.three_le_length
    have h4 : 4 ≤ C.length := by rcases hEven with ⟨r, hr⟩; omega
    by_cases hex : ∃ k < C.length, C.getVert k = v
    · obtain ⟨k, hk, hkv⟩ := hex
      have hk_uniq : ∀ k' ≤ C.length, C.getVert k' = v →
          k' = k ∨ (k = 0 ∧ k' = C.length) := fun k' hk' hk'v ↦ by
        rcases eq_or_lt_of_le hk' with rfl | hk'_lt
        · rw [C.getVert_length, ← C.getVert_zero] at hk'v
          have h0 := hC.getVert_injOn' (Nat.zero_le _) (by simp; omega) (hk'v.trans hkv.symm)
          exact Or.inr ⟨h0.symm, rfl⟩
        · exact Or.inl (hC.getVert_injOn' (by simp; omega) (by simp; omega) (hk'v.trans hkv.symm))
      by_cases hk0 : k = 0
      · subst hk0
        let t1 : Fin C.edgeSeq.length := ⟨0, by rw [Walk.length_edgeSeq]; omega⟩
        let t2 : Fin C.edgeSeq.length := ⟨C.length - 1, by rw [Walk.length_edgeSeq]; omega⟩
        have ht12 : t1 ≠ t2 := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [t1, t2] at this; omega
        refine ⟨[t1, t2], by simp [ht12], by simp, fun t ↦ ?_, fun a ha b hb hne ↦ ?_⟩
        · rw [List.mem_cons, List.mem_singleton, heq_touch]
          have htL : t.1 < C.length := by simpa [Walk.length_edgeSeq] using t.2
          refine ⟨fun h ↦ h.elim
              (fun h ↦ Or.inl (by rw [h]; exact hkv))
              (fun h ↦ Or.inr (by
                rw [h, show t2.1 + 1 = C.length by dsimp only [t2]; omega,
                  C.getVert_length, ← C.getVert_zero]; exact hkv)),
            fun h ↦ h.elim
              (fun h1 ↦ by
                rcases hk_uniq _ htL.le h1 with h0 | ⟨_, hC⟩
                · exact Or.inl (Fin.ext h0)
                · omega)
              (fun h2 ↦ by
                rcases hk_uniq _ htL h2 with h0 | ⟨_, hC⟩
                · omega
                · exact Or.inr (Fin.ext (by dsimp only [t2]; omega)))⟩
        · rcases hEven with ⟨r, hr⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hne rfl).elim
          · dsimp only [t1, t2]; omega
          · dsimp only [t1, t2]; omega
          · exact (hne rfl).elim
      · let t1 : Fin C.edgeSeq.length := ⟨k - 1, by rw [Walk.length_edgeSeq]; omega⟩
        let t2 : Fin C.edgeSeq.length := ⟨k, by rw [Walk.length_edgeSeq]; exact hk⟩
        have ht12 : t1 ≠ t2 := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [t1, t2] at this; omega
        refine ⟨[t1, t2], by simp [ht12], by simp, fun t ↦ ?_, fun a ha b hb hne ↦ ?_⟩
        · rw [List.mem_cons, List.mem_singleton, heq_touch]
          have htL : t.1 < C.length := by simpa [Walk.length_edgeSeq] using t.2
          refine ⟨fun h ↦ h.elim
              (fun h ↦ Or.inr (by rw [h, show t1.1 + 1 = k by dsimp only [t1]; omega]; exact hkv))
              (fun h ↦ Or.inl (by rw [h]; exact hkv)),
            fun h ↦ h.elim
              (fun h1 ↦ by
                rcases hk_uniq _ htL.le h1 with h | ⟨h0, _⟩
                · exact Or.inr (Fin.ext h)
                · exact (hk0 h0).elim)
              (fun h2 ↦ by
                rcases hk_uniq _ htL h2 with h | ⟨h0, _⟩
                · exact Or.inl (Fin.ext (by dsimp only [t1]; omega))
                · exact (hk0 h0).elim)⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hne rfl).elim
          · dsimp only [t1, t2]; omega
          · dsimp only [t1, t2]; omega
          · exact (hne rfl).elim
    · refine ⟨[], List.nodup_nil, by simp, fun t ↦ ?_, fun _ h ↦ by cases h⟩
      rw [heq_touch]; have htL : t.1 < C.length := by simpa [Walk.length_edgeSeq] using t.2
      simp only [List.not_mem_nil, false_iff, not_or]
      refine ⟨fun h ↦ hex ⟨t.1, htL, h⟩, fun h ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt htL) with hlast | hlt
      · rw [show t.1 + 1 = C.length from hlast, C.getVert_length, ← C.getVert_zero] at h
        exact hex ⟨0, by omega, h⟩
      · exact hex ⟨t.1 + 1, hlt, h⟩

private noncomputable def kmPeeled (m : ℕ) (es : List (completeGraph (Fin m)).edgeSet)
    (k : ℕ) : Finset (completeGraph (Fin m)).edgeSet :=
  let _ : DecidableEq (completeGraph (Fin m)).edgeSet := Classical.decEq _
  ((Finset.univ : Finset (Fin es.length)).filter
    fun t ↦ (edgeMinVert (es[t.1]'t.2)).1 < k).image fun t ↦ es[t.1]'t.2

private def kmRemVec (m p : ℕ) (es : List (completeGraph (Fin m)).edgeSet) (k : ℕ) :
    Fin m → ZMod p :=
  fun i ↦ ∑ t : Fin es.length, if k ≤ (edgeMinVert (es[t.1]'t.2)).1 then
    (((-1 : ℤ) ^ t.1) • easyKmWeights m p (es[t.1]'t.2)) i else 0

private def kmStepVert (m : ℕ) (hm : 0 < m) (r : ℕ) : Fin m :=
  if h : r < m then ⟨r, h⟩ else ⟨0, hm⟩

private lemma kmPeeled_step {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) {es : List (completeGraph (Fin m)).edgeSet}
    (hes : (completeGraph (Fin m)).IsMatchingSequence es)
    (dec : DecidableEq (completeGraph (Fin m)).edgeSet) (k : ℕ) (hk : k < m - 1) :
    ((peelingStep m p (kmStepVert m (by omega) k) (kmRemVec m p es k)).map fun y ↦
      ((let _ := dec; kmPeeled m es k ∪ y.1), y.2)) =
      some (kmPeeled m es (k + 1), kmRemVec m p es (k + 1)) := by
  classical
  let i : Fin m := kmStepVert m (by omega) k
  have hi_val : i.1 = k := by simp [i, kmStepVert, show k < m by omega]
  obtain ⟨S_all, hS_nodup, hS_len, hS_touch, hS_par⟩ := matchingSequence_touch_cases hes i
  let S := S_all.filter fun t ↦ decide (edgeMinVert (es[t.1]'t.2) = i)
  have hS_nodup' : S.Nodup := hS_nodup.filter _
  have hS_len' : S.length ≤ 2 := (List.length_filter_le _ _).trans hS_len
  have hS_mem : ∀ t : Fin es.length, t ∈ S ↔ edgeMinVert (es[t.1]'t.2) = i := fun t ↦ by
    simp only [S, List.mem_filter, decide_eq_true_eq, hS_touch]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
    rcases edge_eq_of_minVert h with ⟨j, _, he⟩
    rw [he]; simp
  have hS_par' : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → t₁.1 % 2 ≠ t₂.1 % 2 := fun t₁ h1 t₂ h2 ↦
    hS_par t₁ (List.mem_filter.mp h1).1 t₂ (List.mem_filter.mp h2).1
  have hrem_i : kmRemVec m p es k i =
      (S.map fun t ↦ ((-1 : ℤ) ^ t.1) • easyKmWeights m p (es[t.1]'t.2) i).sum := by
    dsimp only [kmRemVec]
    rw [← List.sum_toFinset _ hS_nodup']
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ S.toFinset) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, hS_mem, true_and] at ht
      split_ifs with hle
      · have hgt : i < edgeMinVert (es[t.1]'t.2) := by
          rw [Fin.lt_def, hi_val]
          exact lt_of_le_of_ne hle (fun h ↦ ht (Fin.ext (h.symm.trans hi_val.symm)))
        simp [easyKmWeights_eval_of_lt_minVert hgt]
      · rfl
    · simp only [List.mem_toFinset, hS_mem, Fin.ext_iff, hi_val] at ht
      simp [ht]
  have hrem_next : ∀ (stepVec : Fin m → ZMod p),
      stepVec = (∑ t ∈ S.toFinset, ((-1 : ℤ) ^ t.1) • easyKmWeights m p (es[t.1]'t.2)) →
      (fun x ↦ kmRemVec m p es k x - stepVec x) = kmRemVec m p es (k + 1) := fun stepVec hsv ↦ by
    funext x
    rw [hsv]; dsimp only [kmRemVec]
    simp only [Finset.sum_apply]
    have hsdiff := (Finset.sum_sdiff (Finset.subset_univ S.toFinset)
      (f := fun t : Fin es.length ↦ if k ≤ (edgeMinVert (es[t.1]'t.2)).1 then
        (((-1 : ℤ) ^ t.1) • easyKmWeights m p (es[t.1]'t.2)) x else 0)).symm
    rw [hsdiff]
    have hSsum : (∑ t ∈ S.toFinset, if k ≤ (edgeMinVert (es[t.1]'t.2)).1 then
          (((-1 : ℤ) ^ t.1) • easyKmWeights m p (es[t.1]'t.2)) x else 0) =
        ∑ t ∈ S.toFinset, (((-1 : ℤ) ^ t.1) • easyKmWeights m p (es[t.1]'t.2)) x := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have heq : (edgeMinVert (es[t.1]'t.2)).1 = k := by
        simpa [hi_val] using congrArg Fin.val ((hS_mem t).mp (List.mem_toFinset.mp ht))
      simp [heq]
    rw [hSsum, add_sub_cancel_right]
    refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans
      (Finset.sum_subset Finset.sdiff_subset fun t _ ht ↦ ?_)
    · simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, hS_mem, true_and] at ht
      have hne : (edgeMinVert (es[t.1]'t.2)).1 ≠ k := fun h ↦
        ht (Fin.ext (by simpa [hi_val] using h))
      simp [show (k ≤ (edgeMinVert (es[t.1]'t.2)).1) ↔
        (k + 1 ≤ (edgeMinVert (es[t.1]'t.2)).1) by omega]
    · simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, hS_mem, true_and,
        Decidable.not_not] at ht
      have heq : (edgeMinVert (es[t.1]'t.2)).1 = k := by
        simpa [hi_val] using congrArg Fin.val ht
      simp [heq]
  have hpeel_next : ∀ stepEdges : Finset (completeGraph (Fin m)).edgeSet,
      stepEdges = S.toFinset.image (fun t ↦ es[t.1]'t.2) →
      (let _ := dec; kmPeeled m es k ∪ stepEdges) = kmPeeled m es (k + 1) := by
    intro stepEdges hse
    rw [hse]; ext e
    simp only [Finset.mem_union, kmPeeled, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_toFinset, hS_mem]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨t, by simp [ht, hi_val], rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · exact Or.inl ⟨t, hlt, rfl⟩
      · exact Or.inr ⟨t, Fin.ext (heq.trans hi_val.symm), rfl⟩
  have hpow_int : ∀ t : ℕ, (-1 : ℤ) ^ t = if t % 2 = 0 then 1 else -1 := fun t ↦ by
    rcases Nat.even_or_odd' t with ⟨r, rfl | rfl⟩
    · simp [pow_mul]
    · simp [pow_succ, pow_mul]
  rcases hSL : S with _ | ⟨t₁, _ | ⟨t₂, _ | ⟨t₃, tl⟩⟩⟩
  · have h0 : kmRemVec m p es k i = 0 := by rw [hrem_i, hSL]; simp
    rw [peelingStep_zero m p i h0, Option.map_some]
    refine congrArg some (Prod.ext (hpeel_next _ (by simp [hSL])) ?_)
    change kmRemVec m p es k = kmRemVec m p es (k + 1)
    have h1 := hrem_next 0 (by simp [hSL])
    simpa using h1
  · have hm1 : edgeMinVert (es[t₁.1]'t₁.2) = i := (hS_mem t₁).mp (by simp [hSL])
    obtain ⟨j₁, hij₁, he₁⟩ := edge_eq_of_minVert hm1
    have hw₁ : easyKmWeights m p (es[t₁.1]'t₁.2) i = (3 : ZMod p) ^ (j₁.1 - k - 1) := by
      rw [he₁, easyKmWeights_of_lt m p hij₁ i]; simp [hi_val]
    have hval : kmRemVec m p es k i = if t₁.1 % 2 = 0 then (3 : ZMod p) ^ (j₁.1 - k - 1)
        else -((3 : ZMod p) ^ (j₁.1 - k - 1)) := by
      rw [hrem_i, hSL]; simp [hpow_int, hw₁]
    by_cases hp1 : t₁.1 % 2 = 0
    · simp only [hp1, ↓reduceIte] at hval
      rw [peelingStep_pos hp hp_gt hij₁ (by simpa [hi_val] using hval), Option.map_some]
      refine congrArg some (Prod.ext (hpeel_next {⟨s(i, j₁), hij₁.ne⟩} (by simp [hSL, he₁])) ?_)
      have h1 := hrem_next (easyKmWeights m p (es[t₁.1]'t₁.2)) (by simp [hSL, hpow_int, hp1])
      simpa [he₁] using h1
    · simp only [hp1, ↓reduceIte] at hval
      rw [peelingStep_neg hp hp_gt hij₁ (by simpa [hi_val] using hval), Option.map_some]
      refine congrArg some (Prod.ext (hpeel_next {⟨s(i, j₁), hij₁.ne⟩} (by simp [hSL, he₁])) ?_)
      have h1 := hrem_next (-easyKmWeights m p (es[t₁.1]'t₁.2)) (by simp [hSL, hpow_int, hp1])
      have h1' : (fun t ↦ kmRemVec m p es k t + easyKmWeights m p ⟨s(i, j₁), hij₁.ne⟩ t) =
          (fun t ↦ kmRemVec m p es k t - (-easyKmWeights m p (es[t₁.1]'t₁.2)) t) := by
        funext t; simp [he₁, sub_neg_eq_add]
      exact h1'.trans h1
  · have hnod := hS_nodup'; rw [hSL] at hnod
    have ht12 : t₁ ≠ t₂ := by
      intro heq; subst heq; simp at hnod
    have hpar : t₁.1 % 2 ≠ t₂.1 % 2 := hS_par' t₁ (by simp [hSL]) t₂ (by simp [hSL]) ht12
    have hm1 : edgeMinVert (es[t₁.1]'t₁.2) = i := (hS_mem t₁).mp (by simp [hSL])
    have hm2 : edgeMinVert (es[t₂.1]'t₂.2) = i := (hS_mem t₂).mp (by simp [hSL])
    obtain ⟨j₁, hij₁, he₁⟩ := edge_eq_of_minVert hm1
    obtain ⟨j₂, hij₂, he₂⟩ := edge_eq_of_minVert hm2
    have hj12 : j₁ ≠ j₂ := fun heq ↦ by
      have hes_eq : es[t₁.1]'t₁.2 = es[t₂.1]'t₂.2 := by subst heq; exact he₁.trans he₂.symm
      exact ht12 (Fin.ext ((List.Nodup.getElem_inj_iff hes.nodup).mp hes_eq))
    have hw₁ : easyKmWeights m p (es[t₁.1]'t₁.2) i = (3 : ZMod p) ^ (j₁.1 - k - 1) := by
      rw [he₁, easyKmWeights_of_lt m p hij₁ i]; simp [hi_val]
    have hw₂ : easyKmWeights m p (es[t₂.1]'t₂.2) i = (3 : ZMod p) ^ (j₂.1 - k - 1) := by
      rw [he₂, easyKmWeights_of_lt m p hij₂ i]; simp [hi_val]
    by_cases hp1 : t₁.1 % 2 = 0
    · have hp2 : t₂.1 % 2 ≠ 0 := by omega
      have hval : kmRemVec m p es k i =
          (3 : ZMod p) ^ (j₁.1 - k - 1) - (3 : ZMod p) ^ (j₂.1 - k - 1) := by
        rw [hrem_i, hSL]; simp [hpow_int, hp1, hp2, hw₁, hw₂, sub_eq_add_neg]
      rw [peelingStep_two hp hp_gt hij₁ hij₂ hj12 (by simpa [hi_val] using hval), Option.map_some]
      refine congrArg some (Prod.ext
        (hpeel_next _ (by dsimp only; rw [hSL]; ext e; simp [he₁, he₂])) ?_)
      have h1 := hrem_next (easyKmWeights m p (es[t₁.1]'t₁.2) -
          easyKmWeights m p (es[t₂.1]'t₂.2)) (by
        rw [hSL]; simp [List.toFinset_cons, ht12, Finset.sum_insert, hpow_int,
          hp1, hp2, sub_eq_add_neg])
      have h1' : (fun t ↦ kmRemVec m p es k t - easyKmWeights m p ⟨s(i, j₁), hij₁.ne⟩ t +
          easyKmWeights m p ⟨s(i, j₂), hij₂.ne⟩ t) =
          (fun t ↦ kmRemVec m p es k t - (easyKmWeights m p (es[t₁.1]'t₁.2) -
            easyKmWeights m p (es[t₂.1]'t₂.2)) t) := by
        funext t; simp [he₁, he₂]; ring
      exact h1'.trans h1
    · have hp2 : t₂.1 % 2 = 0 := by omega
      have hval : kmRemVec m p es k i =
          (3 : ZMod p) ^ (j₂.1 - k - 1) - (3 : ZMod p) ^ (j₁.1 - k - 1) := by
        rw [hrem_i, hSL]; simp [hpow_int, hp1, hp2, hw₁, hw₂, sub_eq_add_neg]; ring
      rw [peelingStep_two hp hp_gt hij₂ hij₁ hj12.symm (by simpa [hi_val] using hval),
        Option.map_some]
      refine congrArg some (Prod.ext
        (hpeel_next _ (by dsimp only; rw [hSL]; ext e; simp [he₁, he₂, or_comm])) ?_)
      have h1 := hrem_next (easyKmWeights m p (es[t₂.1]'t₂.2) -
          easyKmWeights m p (es[t₁.1]'t₁.2)) (by
        rw [hSL]; simp [List.toFinset_cons, ht12, Finset.sum_insert, hpow_int,
          hp1, hp2, sub_eq_add_neg, add_comm])
      have h1' : (fun t ↦ kmRemVec m p es k t - easyKmWeights m p ⟨s(i, j₂), hij₂.ne⟩ t +
          easyKmWeights m p ⟨s(i, j₁), hij₁.ne⟩ t) =
          (fun t ↦ kmRemVec m p es k t - (easyKmWeights m p (es[t₂.1]'t₂.2) -
            easyKmWeights m p (es[t₁.1]'t₁.2)) t) := by
        funext t; simp [he₁, he₂]; ring
      exact h1'.trans h1
  · rw [hSL] at hS_len'; simp at hS_len'

/-- **Completeness of easy `K_m` peeling (`§4`, `bolotnikov_irmatov.tex:916-965`, sharpened to
`2 * 3^(m - 2) < p`)**: for any matching sequence `es` in `K_m` with
`altEdgeSum (easyKmWeights m p) es = A`, `peelingLoop m p A` returns `some es.toFinset`. -/
theorem peelingLoop_of_isMatchingSequence {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) {es : List (completeGraph (Fin m)).edgeSet}
    (hes : (completeGraph (Fin m)).IsMatchingSequence es)
    {A : Fin m → ZMod p} (hA : altEdgeSum (easyKmWeights m p) es = A) :
    peelingLoop m p A = some es.toFinset := by
  have hdrop : (List.finRange m).dropLast = (List.range (m - 1)).map (kmStepVert m (by omega)) := by
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ Fin.ext ?_
    have hk_lt : k < m - 1 := by simpa using hk2
    simp [List.getElem_dropLast, kmStepVert, show k < m by omega]
  have hfold : ∀ (dec : DecidableEq (completeGraph (Fin m)).edgeSet) (k : ℕ) (hk : k ≤ m - 1),
      ((List.range k).map (kmStepVert m (by omega))).foldl
        (fun acc i ↦ acc.bind fun x ↦
          (peelingStep m p i x.2).map fun y ↦ ((let _ := dec; x.1 ∪ y.1), y.2))
        (some (∅, A)) = some (kmPeeled m es k, kmRemVec m p es k) := by
    intro dec k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.map_nil, List.foldl_nil, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · ext e; simp [kmPeeled]
      · rw [← hA, altEdgeSum_eq_sum_fin_km]
        funext x; simp [kmRemVec]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Option.bind_some]
      exact kmPeeled_step hm hp hp_gt hes dec k (by omega)
  have hfin_peeled : kmPeeled m es (m - 1) = es.toFinset := by
    ext e
    simp only [kmPeeled, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨t, _, rfl⟩; exact ⟨t.1, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, edgeMinVert_lt_pred _, rfl⟩
  have hfin_rem : kmRemVec m p es (m - 1) = 0 := by
    funext x
    simp only [kmRemVec, Pi.zero_apply]
    exact Finset.sum_eq_zero fun t _ ↦ by
      have hlt := edgeMinVert_lt_pred (es[t.1]'t.2)
      simp [show ¬ m - 1 ≤ (edgeMinVert (es[t.1]'t.2)).1 by omega]
  rw [peelingLoop_def, hdrop]
  dsimp only
  rw [hfold (Classical.decEq _) (m - 1) le_rfl, Option.bind_some, hfin_peeled, hfin_rem]
  simp

/-- Same completeness theorem under the paper's stated bound `2 * 3 ^ (m - 1) < p`
(`bolotnikov_irmatov.tex:898`). -/
theorem peelingLoop_of_isMatchingSequence_paper_bound {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 1) < p) {es : List (completeGraph (Fin m)).edgeSet}
    (hes : (completeGraph (Fin m)).IsMatchingSequence es)
    {A : Fin m → ZMod p} (hA : altEdgeSum (easyKmWeights m p) es = A) :
    peelingLoop m p A = some es.toFinset :=
  peelingLoop_of_isMatchingSequence hm hp
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega))).trans_lt hp_gt)
    hes hA

/-- Canonical easy `K_m` `AltWeightedPathInstance` with prime `p` and target `A`. -/
@[expose] def easyKmInstance (m p : ℕ) (hm : 2 ≤ m) (hp : p.Prime) (A : Fin m → ZMod p) :
    AltWeightedPathInstance :=
  ⟨⟨⟨⟨m, completeGraph (Fin m)⟩, p, m,
      fun u v t ↦ if h : u = v then 0 else easyKmWeights m p ⟨s(u, v), h⟩ t⟩, A⟩,
    altWeightedPathValid_iff.mpr (improperWeightValid_iff.mpr ⟨hp,
      fun v ↦ ⟨⟨if v.1 = 0 then 1 else 0, by
        have hv := v.2; dsimp at hv ⊢; split_ifs <;> omega⟩, by
        intro heq; have := congrArg Fin.val heq; dsimp at this; split_ifs at this <;> omega⟩,
      fun u v t ↦ by
        by_cases huv : u = v
        · subst huv; simp
        · simp only [huv, Ne.symm huv, ↓reduceDIte, easyKmWeights_mk, easyKmPairWeight_symm],
      fun u v t h ↦ by
        have huv : u = v := by by_contra hne; exact h hne
        simp [huv]⟩)⟩

/-- Decision equivalence for the easy `K_m` problem (`§4`, `bolotnikov_irmatov.tex:958-965`):
`easyKmInstance m p hm hp A` is a yes-instance if and only if `peelingLoop m p A` succeeds with a
set of edges forming a matching sequence of alternating weight `A`. -/
theorem altWeightedPath_easyKm_iff {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) (A : Fin m → ZMod p) :
    easyKmInstance m p hm hp A ∈ altWeightedPathLanguage ↔
      ∃ S : Finset (completeGraph (Fin m)).edgeSet,
        peelingLoop m p A = some S ∧
        ∃ es : List (completeGraph (Fin m)).edgeSet,
          es.toFinset = S ∧ (completeGraph (Fin m)).IsMatchingSequence es ∧
          altEdgeSum (easyKmWeights m p) es = A := by
  have heqW : ∀ (e : (completeGraph (Fin m)).edgeSet) (t : Fin m),
      (easyKmInstance m p hm hp A).toImproper.edgeWeight e t = easyKmWeights m p e t := by
    intro e t
    rcases e with ⟨e, he⟩
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    have hne : u ≠ v := huv
    have hw := ImproperWeightInstance.edgeWeight_mk (easyKmInstance m p hm hp A).toImproper huv t
    refine hw.trans ?_
    change (if h : u = v then 0 else easyKmWeights m p ⟨s(u, v), h⟩ t) =
      easyKmWeights m p ⟨s(u, v), hne⟩ t
    simp [hne]
  have halt_eq : ∀ es : List (completeGraph (Fin m)).edgeSet,
      altEdgeSum (easyKmInstance m p hm hp A).toImproper.edgeWeight es =
        altEdgeSum (easyKmWeights m p) es := fun es ↦ by
    have hW : ((easyKmInstance m p hm hp A).toImproper.edgeWeight :
        (completeGraph (Fin m)).edgeSet → (Fin m → ZMod p)) = easyKmWeights m p :=
      funext fun e ↦ funext (heqW e)
    change altEdgeSum ((easyKmInstance m p hm hp A).toImproper.edgeWeight :
        (completeGraph (Fin m)).edgeSet → (Fin m → ZMod p)) es =
      altEdgeSum (easyKmWeights m p) es
    rw [hW]
    rfl
  constructor
  · intro hmem
    rw [mem_altWeightedPathLanguage_iff] at hmem
    obtain ⟨es, hes, halt⟩ := hmem
    rw [halt_eq es] at halt
    exact ⟨es.toFinset, peelingLoop_of_isMatchingSequence hm hp hp_gt hes halt, es, rfl, hes, halt⟩
  · rintro ⟨_, _, es, _, hes, halt⟩
    rw [mem_altWeightedPathLanguage_iff]
    exact ⟨es, hes, (halt_eq es).trans halt⟩

/-- Literal signed base-3 lookup set
`{3^(i-1), -3^(i-1) | 1 ≤ i ≤ m} ∪ {3^j - 3^i, -(3^j - 3^i) | 1 ≤ i < j ≤ m}` in `ZMod p`
from `bolotnikov_irmatov.tex:903-914`. -/
def literalPeelingLookupSet (m p : ℕ) : Finset (ZMod p) :=
  let singles : Finset (ZMod p) :=
    (Finset.Icc 1 m).biUnion fun i ↦ {(3 : ZMod p) ^ (i - 1), -((3 : ZMod p) ^ (i - 1))}
  let pairs : Finset (ZMod p) :=
    (Finset.Icc 1 m).biUnion fun i ↦ (Finset.Ioc i m).biUnion fun j ↦
      {(3 : ZMod p) ^ j - (3 : ZMod p) ^ i, -((3 : ZMod p) ^ j - (3 : ZMod p) ^ i)}
  singles ∪ pairs

/-- **Case-1 Erratum #2 (`bolotnikov_irmatov.tex:903-914, 934-950`)**: while lines `900-903`
define `W` with `3^(r - q - 1)`, on `K_3` with `p = 23` (satisfying `2 * 3^(3 - 1) < 23`):
(1) the simple path `[s(0, 2), s(0, 1)]` realizes `a_1 = 2` yet `2 ∉ literalPeelingLookupSet 3 23`
(`3^j - 3^i` with `1 ≤ i < j ≤ m` omits `3^1 - 3^0 = 2`), (2) `literalPeelingLookupSet 3 23` has
cardinality `< 3 * 4` (`3^3 - 3^1 ≡ 3^0 mod 23`), and (3) at step 1 for `a_1 = 3^2`, the literal
`(v_1, v_2)` (`s(0, 1)`) subtraction leaves `9 - 1 = 8 ≠ 0`, unlike `(v_1, v_4)` (`s(0, 3)`) on
`K_4`. -/
theorem literalPeelingFormula_mismatch :
    (completeGraph (Fin 3)).IsMatchingSequence
        [⟨s((0 : Fin 3), (2 : Fin 3)), by decide⟩,
          ⟨s((0 : Fin 3), (1 : Fin 3)), by decide⟩] ∧
      altEdgeSum (easyKmWeights 3 23)
        [⟨s((0 : Fin 3), (2 : Fin 3)), by decide⟩,
          ⟨s((0 : Fin 3), (1 : Fin 3)), by decide⟩] 0 = (2 : ZMod 23) ∧
      (2 : ZMod 23) ∉ literalPeelingLookupSet 3 23 ∧
      (literalPeelingLookupSet 3 23).card < 3 * (3 + 1) ∧
      (3 : ZMod 23) ^ 2 - easyKmWeights 4 23 ⟨s((0 : Fin 4), (1 : Fin 4)), by decide⟩ 0 ≠ 0 ∧
      (3 : ZMod 23) ^ 2 - easyKmWeights 4 23 ⟨s((0 : Fin 4), (3 : Fin 4)), by decide⟩ 0 = 0 := by
  have h20 : (completeGraph (Fin 3)).Adj (2 : Fin 3) 0 := by decide
  have h01 : (completeGraph (Fin 3)).Adj (0 : Fin 3) 1 := by decide
  let P : (completeGraph (Fin 3)).Walk (2 : Fin 3) 1 := Walk.cons h20 (Walk.cons h01 Walk.nil)
  have hP : P.IsPath := by rw [Walk.isPath_def]; simp [P]
  have hseq : P.edgeSeq = [⟨s((0 : Fin 3), (2 : Fin 3)), by decide⟩,
      ⟨s((0 : Fin 3), (1 : Fin 3)), by decide⟩] := by
    simp only [P, Walk.edgeSeq_cons, Walk.edgeSeq_nil, List.cons.injEq, and_true]
    exact Subtype.ext Sym2.eq_swap
  have hms : (completeGraph (Fin 3)).IsMatchingSequence
      [⟨s((0 : Fin 3), (2 : Fin 3)), by decide⟩,
        ⟨s((0 : Fin 3), (1 : Fin 3)), by decide⟩] := by
    rw [← hseq]; exact IsMatchingSequence.of_isPath hP (by simp [P])
  refine ⟨hms, ?_, ?_, ?_, ?_, ?_⟩
  · rw [altEdgeSum_cons, altEdgeSum_singleton]
    simp only [Pi.sub_apply]
    rw [easyKmWeights_of_lt 3 23 (by decide : (0 : Fin 3) < 2),
      easyKmWeights_of_lt 3 23 (by decide : (0 : Fin 3) < 1)]
    decide
  · dsimp only [literalPeelingLookupSet]; decide
  · dsimp only [literalPeelingLookupSet]; decide
  · rw [easyKmWeights_of_lt 4 23 (by decide : (0 : Fin 4) < 1)]; decide
  · rw [easyKmWeights_of_lt 4 23 (by decide : (0 : Fin 4) < 3)]; decide

end PeelingSolver

/-! ### 2. Bolotnikov–Irmatov Cryptosystem Correctness & Even-Path Disambiguation (`§4`) -/

section CryptosystemTheory

/-- **Decryption correctness (`§4`, `bolotnikov_irmatov.tex:972-975`)**: when `sys.privWeight`
equals `easyKmWeights m p` (`2 ≤ m`, `p.Prime`, `2 * 3^(m - 2) < p`), decryption via
`peelingLoop m p (sys.privLinear (sys.encrypt es))` recovers `some es.toFinset` for every matching
sequence `es`. -/
theorem cryptosystem_decrypt_eq {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p)
    (sys : BolotnikovIrmatovCryptosystem (Fin m) (completeGraph (Fin m)) p m)
    (hpriv : sys.privWeight = easyKmWeights m p)
    {es : List (completeGraph (Fin m)).edgeSet}
    (hes : (completeGraph (Fin m)).IsMatchingSequence es) :
    peelingLoop m p (sys.privLinear (sys.encrypt es)) = some es.toFinset := by
  rw [sys.privLinear_encrypt, hpriv]
  exact peelingLoop_of_isMatchingSequence hm hp hp_gt hes rfl

/-- Same decryption recovery under the paper's bound `2 * 3^(m - 1) < p`. -/
theorem cryptosystem_decrypt_eq_of_paper_bound {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 1) < p)
    (sys : BolotnikovIrmatovCryptosystem (Fin m) (completeGraph (Fin m)) p m)
    (hpriv : sys.privWeight = easyKmWeights m p)
    {es : List (completeGraph (Fin m)).edgeSet}
    (hes : (completeGraph (Fin m)).IsMatchingSequence es) :
    peelingLoop m p (sys.privLinear (sys.encrypt es)) = some es.toFinset :=
  cryptosystem_decrypt_eq hm hp
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega))).trans_lt hp_gt)
    sys hpriv hes

/-- **Odd-length path ambiguity (`bolotnikov_irmatov.tex:1013-1016`)**: reversing any odd-length
edge sequence `es` yields the exact same ciphertext. -/
theorem encrypt_reverse_eq_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V} {p k : ℕ}
    (sys : BolotnikovIrmatovCryptosystem V G p k) {es : List G.edgeSet} (hodd : Odd es.length) :
    sys.encrypt es.reverse = sys.encrypt es := by
  simp only [BolotnikovIrmatovCryptosystem.encrypt_def, altEdgeSum_reverse]
  obtain ⟨r, hr⟩ := hodd
  have hpow : (-1 : ℤ) ^ (es.length + 1) = 1 := by
    rw [hr, show 2 * r + 1 + 1 = 2 * (r + 1) by ring, pow_mul]; simp
  rw [hpow, one_smul]

/-- **Even-cycle rotational ambiguity (`bolotnikov_irmatov.tex:1016-1019`)**: rotating the edge
sequence of any even simple cycle `C` (of length `≥ 4`) by `2` edges produces a distinct matching
sequence with identical ciphertext. -/
theorem encrypt_rotate_two_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {p k : ℕ}
    (sys : BolotnikovIrmatovCryptosystem V G p k) {u : V} (C : G.Walk u u) (hC : C.IsCycle)
    (hEven : Even C.length) :
    let esRot := C.edgeSeq.drop 2 ++ C.edgeSeq.take 2
    G.IsMatchingSequence esRot ∧ esRot ≠ C.edgeSeq ∧ sys.encrypt esRot = sys.encrypt C.edgeSeq := by
  have h4 : 4 ≤ C.length := by
    have h3 := hC.three_le_length; rcases hEven with ⟨r, hr⟩; omega
  rcases C with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, rest⟩⟩⟩
  · simp at h4
  · simp at h4
  · simp at h4
  · rename_i v₁ v₂ v₃
    let C₀ : G.Walk u u := Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ rest))
    let rest' : G.Walk v₂ u := Walk.cons h₃ rest
    let Crot : G.Walk v₂ v₂ := rest'.append (.cons h₁ (.cons h₂ .nil))
    have hrot_seq : Crot.edgeSeq = C₀.edgeSeq.drop 2 ++ C₀.edgeSeq.take 2 := by
      simp [Crot, C₀, rest']
    have hCrot_len : Crot.length = C₀.length := by
      simp [Crot, C₀, rest']
    have hCrot_even : Even Crot.length := by rw [hCrot_len]; exact hEven
    have hCrot_cyc : Crot.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, fun hnil ↦ by simp [Crot, rest'] at hnil, ?_⟩
      · have hperm : Crot.edges.Perm C₀.edges := by
          simp only [Crot, C₀, rest', Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
            List.cons_append]
          simpa only [List.cons_append, List.nil_append] using
            List.perm_append_comm (l₁ := s(v₂, v₃) :: rest.edges) (l₂ := [s(u, v₁), s(v₁, v₂)])
        exact hperm.nodup_iff.mpr hC.isTrail.edges_nodup
      · have hC_tail : C₀.support.tail.Nodup := hC.support_nodup
        have hperm_supp : Crot.support.tail.Perm C₀.support.tail := by
          have hs₁ : C₀.support.tail = v₁ :: v₂ :: v₃ :: rest.support.tail := by
            simp [C₀]
          have hs₂ : Crot.support.tail = (v₃ :: rest.support.tail) ++ [v₁, v₂] := by
            simp [Crot, rest', Walk.support_append]
          rw [hs₁, hs₂]
          exact List.perm_append_comm.trans (by simp [List.cons_append])
        exact hperm_supp.nodup_iff.mpr hC_tail
    refine ⟨?_, ?_, ?_⟩
    · rw [← hrot_seq]; exact IsMatchingSequence.of_isCycle hCrot_cyc hCrot_even
    · intro heq
      have hhd := congrArg List.head? heq
      have hnd := hC.isTrail.edgeSeq_nodup
      simp only [Walk.edgeSeq_cons] at hnd
      simp only [Walk.edgeSeq_cons, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.cons_append, List.head?_cons, Option.some.injEq] at hhd
      have hmem : (⟨s(v₂, v₃), h₃⟩ : G.edgeSet) ∈
          ⟨s(v₁, v₂), h₂⟩ :: ⟨s(v₂, v₃), h₃⟩ :: rest.edgeSeq := by simp
      exact (List.nodup_cons.mp hnd).1 (hhd ▸ hmem)
    · have hrs_even : Even rest'.edgeSeq.length := by
        have hL : C₀.length = 2 + rest'.length := by simp [C₀, rest']; omega
        have hseqL : rest'.edgeSeq.length = rest'.length := Walk.length_edgeSeq _
        have h4' : 4 ≤ C₀.length := h4
        rcases hEven with ⟨r, hr⟩
        have hr' : C₀.length = r + r := hr
        exact ⟨r - 1, by omega⟩
      have hC_seq : C₀.edgeSeq = [⟨s(u, v₁), h₁⟩, ⟨s(v₁, v₂), h₂⟩] ++ rest'.edgeSeq := by
        simp [C₀, rest']
      have hR_seq : C₀.edgeSeq.drop 2 ++ C₀.edgeSeq.take 2 =
          rest'.edgeSeq ++ [⟨s(u, v₁), h₁⟩, ⟨s(v₁, v₂), h₂⟩] := by
        simp [C₀, rest']
      rw [BolotnikovIrmatovCryptosystem.encrypt_def, BolotnikovIrmatovCryptosystem.encrypt_def]
      change altEdgeSum sys.pubWeight (C₀.edgeSeq.drop 2 ++ C₀.edgeSeq.take 2) =
        altEdgeSum sys.pubWeight C₀.edgeSeq
      rw [hR_seq, hC_seq, altEdgeSum_append, altEdgeSum_append]
      rcases hrs_even with ⟨r, hr⟩
      have hp1 : (-1 : ℤ) ^ ([⟨s(u, v₁), h₁⟩, ⟨s(v₁, v₂), h₂⟩] : List G.edgeSet).length = 1 := by
        simp
      have hp2 : (-1 : ℤ) ^ rest'.edgeSeq.length = 1 := by
        rw [hr, show r + r = 2 * r by ring, pow_mul]; simp
      rw [hp1, hp2, one_smul, one_smul, add_comm]

/-- **Even-length reversal sign negation (`bolotnikov_irmatov.tex:1010-1013`)**: reversing any
even-length edge sequence negates its ciphertext. -/
theorem encrypt_reverse_eq_neg_of_even {V : Type*} [Fintype V] {G : SimpleGraph V} {p k : ℕ}
    (sys : BolotnikovIrmatovCryptosystem V G p k) {es : List G.edgeSet} (heven : Even es.length) :
    sys.encrypt es.reverse = - sys.encrypt es := by
  simp only [BolotnikovIrmatovCryptosystem.encrypt_def, altEdgeSum_reverse]
  obtain ⟨r, hr⟩ := heven
  have hpow : (-1 : ℤ) ^ (es.length + 1) = -1 := by
    rw [hr, pow_succ, show r + r = 2 * r by ring, pow_mul]; simp
  rw [hpow, neg_one_smul]

/-- Every superincreasing `easyKmWeights m p` (`2 ≤ m`, `p.Prime`, `2 * 3^(m - 2) < p`) is a
proper edge weight function on `completeGraph (Fin m)`. -/
theorem easyKmWeights_isProperWeightFn {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hp_gt : 2 * 3 ^ (m - 2) < p) :
    (completeGraph (Fin m)).IsProperWeightFn (easyKmWeights m p) := by
  rw [isProperWeightFn_iff]
  intro es hes h0
  have hpeel : peelingLoop m p 0 = some es.toFinset :=
    peelingLoop_of_isMatchingSequence hm hp hp_gt hes h0
  have hzero : peelingLoop m p 0 = some ∅ := by
    have hfold : ∀ (dec : DecidableEq (completeGraph (Fin m)).edgeSet) (L : List (Fin m)),
        L.foldl (fun acc i ↦ acc.bind fun x ↦
          (peelingStep m p i x.2).map fun y ↦ ((let _ := dec; x.1 ∪ y.1), y.2))
          (some (∅, (0 : Fin m → ZMod p))) = some (∅, 0) := fun dec L ↦ by
      induction L with
      | nil => rfl
      | cons i is ih =>
        dsimp only [List.foldl_cons]
        rw [Option.bind_some, peelingStep_zero m p i rfl]
        simpa using ih
    rw [peelingLoop_def]
    dsimp only
    rw [hfold (Classical.decEq _) _]
    simp
  rw [hzero, Option.some.injEq] at hpeel
  rcases List.exists_mem_of_ne_nil es hes.ne_nil with ⟨e, he⟩
  have hmem : e ∈ (∅ : Finset (completeGraph (Fin m)).edgeSet) := by
    rw [hpeel]; exact List.mem_toFinset.mpr he
  exact Finset.notMem_empty e hmem

/-- **Even-path disambiguation (`bolotnikov_irmatov.tex:1010-1024`)**: when `Odd p` (`p ≠ 2`),
`G.IsProperWeightFn sys.pubWeight`, and `es` is an even-length matching sequence, reversing `es`
strictly changes its ciphertext (`sys.encrypt es.reverse ≠ sys.encrypt es`). -/
theorem encrypt_reverse_ne_of_even {V : Type*} [Fintype V] {G : SimpleGraph V} {p k : ℕ}
    (hp_odd : Odd p) (sys : BolotnikovIrmatovCryptosystem V G p k)
    (hproper : G.IsProperWeightFn sys.pubWeight)
    {es : List G.edgeSet} (hes : G.IsMatchingSequence es) (heven : Even es.length) :
    sys.encrypt es.reverse ≠ sys.encrypt es := by
  rw [encrypt_reverse_eq_neg_of_even sys heven]
  intro heq
  have hne0 : sys.encrypt es ≠ 0 := by
    rw [BolotnikovIrmatovCryptosystem.encrypt_def]
    exact (isProperWeightFn_iff _ _).mp hproper es hes
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hne0
  have hc0 : (2 : ZMod p) * sys.encrypt es c = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp (congrFun heq c)
  rcases hp_odd with ⟨r, hr⟩
  have hinv : (r + 1 : ZMod p) * 2 = 1 := by
    have hmul : (r + 1) * 2 = 2 * r + 1 + 1 := by ring
    calc ((r + 1 : ZMod p) * 2) = (((r + 1) * 2 : ℕ) : ZMod p) := by push_cast; rfl
      _ = ((p + 1 : ℕ) : ZMod p) := by rw [hmul, hr]
      _ = 1 := by push_cast; simp
  have hzero : sys.encrypt es c = 0 := by
    calc sys.encrypt es c = (1 : ZMod p) * sys.encrypt es c := (one_mul _).symm
      _ = ((r + 1 : ZMod p) * 2) * sys.encrypt es c := by rw [hinv]
      _ = (r + 1 : ZMod p) * ((2 : ZMod p) * sys.encrypt es c) := mul_assoc _ _ _
      _ = 0 := by rw [hc0, mul_zero]
  exact hc hzero

end CryptosystemTheory

/-! ### 3. Figure 7 Numerical Example and Case-1 Erratum #3 (`crypt_simple.eps.png`) -/

section Figure7

/-- Edge `a = s(0, 1)` of Figure 7 (`crypt_simple.eps.png`). -/
@[expose] def fig7EdgeA : (completeGraph (Fin 4)).edgeSet := ⟨s(0, 1), by decide⟩
/-- Edge `b = s(0, 2)` of Figure 7 (`crypt_simple.eps.png`). -/
@[expose] def fig7EdgeB : (completeGraph (Fin 4)).edgeSet := ⟨s(0, 2), by decide⟩
/-- Edge `c = s(0, 3)` of Figure 7 (`crypt_simple.eps.png`). -/
@[expose] def fig7EdgeC : (completeGraph (Fin 4)).edgeSet := ⟨s(0, 3), by decide⟩
/-- Edge `d = s(1, 2)` of Figure 7 (`crypt_simple.eps.png`). -/
@[expose] def fig7EdgeD : (completeGraph (Fin 4)).edgeSet := ⟨s(1, 2), by decide⟩
/-- Edge `e = s(1, 3)` of Figure 7 (`crypt_simple.eps.png`). -/
@[expose] def fig7EdgeE : (completeGraph (Fin 4)).edgeSet := ⟨s(1, 3), by decide⟩
/-- Edge `f = s(2, 3)` of Figure 7 (`crypt_simple.eps.png`). -/
@[expose] def fig7EdgeF : (completeGraph (Fin 4)).edgeSet := ⟨s(2, 3), by decide⟩

/-- Symmetric vertex-pair table for the public weight function `W : E(K₄) → (ZMod 23)⁴` in
Figure 7 (`crypt_simple.eps.png`). -/
@[expose] def fig7PubPair (q r t : Fin 4) : ZMod 23 :=
  let lo := min q.1 r.1
  let hi := max q.1 r.1
  if lo = 0 ∧ hi = 1 then ![3, 4, 6, 8] t
  else if lo = 0 ∧ hi = 2 then ![7, 12, 5, 6] t
  else if lo = 0 ∧ hi = 3 then ![17, 13, 19, 7] t
  else if lo = 1 ∧ hi = 2 then ![6, 12, 7, 10] t
  else if lo = 1 ∧ hi = 3 then ![14, 13, 2, 19] t
  else if lo = 2 ∧ hi = 3 then ![12, 13, 12, 1] t
  else 0

lemma fig7PubPair_symm (q r t : Fin 4) :
    fig7PubPair q r t = fig7PubPair r q t := by
  simp only [fig7PubPair, min_comm q.1 r.1, max_comm q.1 r.1]

/-- Public weight function `W : E(K₄) → (Fin 4 → ZMod 23)` from Figure 7
(`crypt_simple.eps.png`). -/
@[expose] def fig7PubWeight : (completeGraph (Fin 4)).edgeSet → (Fin 4 → ZMod 23) :=
  fun e t ↦ Sym2.lift ⟨fun q r ↦ fig7PubPair q r t, fun q r ↦ fig7PubPair_symm q r t⟩ e.1

/-- Literal printed matrix `M` from Figure 7 (`crypt_simple.eps.png`) with `(4, 4)` entry `29`. -/
@[expose] def fig7PrintedMat : Matrix (Fin 4) (Fin 4) (ZMod 23) :=
  Matrix.of ![![7, 20, 15, 5], ![6, 16, 10, 14], ![1, 4, 1, 17], ![3, 3, 21, 29]]

/-- Repaired matrix `M` with `(4, 4)` entry `19`, mapping `fig7PubWeight` to
`easyKmWeights 4 23`. -/
@[expose] def fig7RepairedMat : Matrix (Fin 4) (Fin 4) (ZMod 23) :=
  Matrix.of ![![7, 20, 15, 5], ![6, 16, 10, 14], ![1, 4, 1, 17], ![3, 3, 21, 19]]

/-- Explicit inverse of `fig7RepairedMat` modulo `23` (columns `[1,1,1,1]`, `[2,3,5,7]`,
`[4,9,2,3]`, `[8,4,10,21]`). -/
@[expose] def fig7RepairedInv : Matrix (Fin 4) (Fin 4) (ZMod 23) :=
  Matrix.of ![![1, 2, 4, 8], ![1, 3, 9, 4], ![1, 5, 2, 10], ![1, 7, 3, 21]]

lemma fig7RepairedMat_mul_inv : fig7RepairedMat * fig7RepairedInv = 1 := by decide

lemma fig7RepairedInv_mul_mat : fig7RepairedInv * fig7RepairedMat = 1 := by decide

/-- Determinants of `fig7PrintedMat` (`5 mod 23`) and `fig7RepairedMat` (`7 mod 23`). -/
theorem fig7Matrices_det :
    fig7PrintedMat.det = (5 : ZMod 23) ∧ fig7RepairedMat.det = (7 : ZMod 23) := by
  decide

/-- **Case-1 Erratum #3 (`crypt_simple.eps.png`, `bolotnikov_irmatov.tex:980-1005`)**:
the printed `(4, 4)` entry `29` gives `M_printed *ᵥ W(a) = ![1, 1, 0, 11] ≠ W'(a)`. -/
theorem fig7PrintedMat_mul_a_ne :
    fig7PrintedMat.mulVec (fig7PubWeight fig7EdgeA) = ![1, 1, 0, 11] ∧
      fig7PrintedMat.mulVec (fig7PubWeight fig7EdgeA) ≠ easyKmWeights 4 23 fig7EdgeA := by
  have hA : easyKmWeights 4 23 fig7EdgeA = ![1, 1, 0, 0] := by
    funext t
    rw [fig7EdgeA, easyKmWeights_of_lt 4 23 (by decide : (0 : Fin 4) < 1)]
    fin_cases t <;> decide
  rw [hA]
  decide

/-- **Case-1 Erratum #3 (`crypt_simple.eps.png`, `bolotnikov_irmatov.tex:994-1004`)**:
under the printed matrix `M_29`, `M_29 *ᵥ (W(c) - W(e)) = ![9, 20, 0, 18]` causes `peelingLoop 4 23`
to return `none` instead of `{c, e}`. -/
theorem fig7PrintedMat_peel_NO_eq_none :
    fig7PrintedMat.mulVec (altEdgeSum fig7PubWeight [fig7EdgeC, fig7EdgeE]) = ![9, 20, 0, 18] ∧
      peelingLoop 4 23 (fig7PrintedMat.mulVec (altEdgeSum fig7PubWeight [fig7EdgeC, fig7EdgeE])) =
        none := by
  have hvec : fig7PrintedMat.mulVec (altEdgeSum fig7PubWeight [fig7EdgeC, fig7EdgeE]) =
      ![9, 20, 0, 18] := by
    rw [altEdgeSum_cons, altEdgeSum_singleton]
    decide
  refine ⟨hvec, ?_⟩
  rw [hvec]
  have h23 : Nat.Prime 23 := by decide
  have hgt : 2 * 3 ^ (4 - 2) < 23 := by decide
  have hdrop : (List.finRange 4).dropLast = [(0 : Fin 4), 1, 2] := by decide
  have hs0 : peelingStep 4 23 0 (![9, 20, 0, 18] : Fin 4 → ZMod 23) =
      some ({fig7EdgeC}, (![0, 20, 0, 17] : Fin 4 → ZMod 23)) := by
    rw [peelingStep_pos h23 hgt (i := (0 : Fin 4)) (j := (3 : Fin 4)) (by decide)
      (B := ![9, 20, 0, 18]) (by decide)]
    congr 2; funext t; rw [easyKmWeights_of_lt 4 23 (by decide : (0 : Fin 4) < 3)]
    fin_cases t <;> decide
  have hs1 : peelingStep 4 23 1 (![0, 20, 0, 17] : Fin 4 → ZMod 23) =
      some ({fig7EdgeE}, (![0, 0, 0, 18] : Fin 4 → ZMod 23)) := by
    rw [peelingStep_neg h23 hgt (i := (1 : Fin 4)) (j := (3 : Fin 4)) (by decide)
      (B := ![0, 20, 0, 17]) (by decide)]
    congr 2; funext t; rw [easyKmWeights_of_lt 4 23 (by decide : (1 : Fin 4) < 3)]
    fin_cases t <;> decide
  have hs2 : peelingStep 4 23 2 (![0, 0, 0, 18] : Fin 4 → ZMod 23) =
      some (∅, (![0, 0, 0, 18] : Fin 4 → ZMod 23)) := peelingStep_zero 4 23 2 (by decide)
  rw [peelingLoop_def, hdrop]
  simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, hs0, hs1, hs2, Option.map_some]
  decide

/-- Invertible `ZMod 23`-linear operator induced by `fig7RepairedMat`. -/
@[expose] def fig7PrivLinear : (Fin 4 → ZMod 23) ≃ₗ[ZMod 23] (Fin 4 → ZMod 23) where
  toFun := fig7RepairedMat.mulVec
  invFun := fig7RepairedInv.mulVec
  map_add' := Matrix.mulVec_add fig7RepairedMat
  map_smul' c v := by simp [Matrix.mulVec_smul]
  left_inv v := by
    rw [Matrix.mulVec_mulVec, fig7RepairedInv_mul_mat, Matrix.one_mulVec]
  right_inv v := by
    rw [Matrix.mulVec_mulVec, fig7RepairedMat_mul_inv, Matrix.one_mulVec]

/-- Repaired Figure 7 `BolotnikovIrmatovCryptosystem` on `K₄` over `ZMod 23`. -/
@[expose] def fig7Cryptosystem :
    BolotnikovIrmatovCryptosystem (Fin 4) (completeGraph (Fin 4)) 23 4 where
  pubWeight := fig7PubWeight
  privLinear := fig7PrivLinear

/-- Alphabet decoding map `t` from Figure 7 (`bolotnikov_irmatov.tex:992-993`):
`a ↦ 'A'`, `b ↦ 'I'`, `c ↦ 'N'`, `d ↦ 'K'`, `e ↦ 'O'`, `f ↦ 'M'`. -/
@[expose] def fig7Letter (e : (completeGraph (Fin 4)).edgeSet) : Char :=
  Sym2.lift ⟨fun q r ↦
    let lo := min q.1 r.1; let hi := max q.1 r.1
    if lo = 0 ∧ hi = 1 then 'A'
    else if lo = 0 ∧ hi = 2 then 'I'
    else if lo = 0 ∧ hi = 3 then 'N'
    else if lo = 1 ∧ hi = 2 then 'K'
    else if lo = 1 ∧ hi = 3 then 'O'
    else 'M',
    fun q r ↦ by simp only [min_comm q.1 r.1, max_comm q.1 r.1]⟩ e.1

/-- On all six edges `a..f` of `K₄`, `fig7Cryptosystem.privWeight` equals `easyKmWeights 4 23`. -/
theorem fig7Cryptosystem_privWeight : fig7Cryptosystem.privWeight = easyKmWeights 4 23 := by
  funext e t
  rcases e with ⟨e, he⟩
  refine Sym2.ind (fun q r hqr ↦ ?_) e he
  have hne : q ≠ r := hqr
  rw [BolotnikovIrmatovCryptosystem.privWeight_apply]
  change fig7RepairedMat.mulVec (fun s ↦ fig7PubPair q r s) t =
    easyKmWeights 4 23 ⟨s(q, r), hne⟩ t
  rcases lt_trichotomy q r with hlt | rfl | hgt
  · rw [show (⟨s(q, r), hne⟩ : (completeGraph (Fin 4)).edgeSet) = ⟨s(q, r), hlt.ne⟩ from rfl,
      easyKmWeights_of_lt 4 23 hlt]
    fin_cases q <;> fin_cases r <;>
      first | exact absurd hlt (by decide) | (fin_cases t <;> decide)
  · exact (hne rfl).elim
  · rw [show (⟨s(q, r), hne⟩ : (completeGraph (Fin 4)).edgeSet) = ⟨s(r, q), hgt.ne⟩ from
        Subtype.ext Sym2.eq_swap,
      easyKmWeights_of_lt 4 23 hgt]
    fin_cases q <;> fin_cases r <;>
      first | exact absurd hgt (by decide) | (fin_cases t <;> decide)

/-- `fig7Cryptosystem.pubWeight` is a proper weight function on `K₄` over `ZMod 23`. -/
theorem fig7Cryptosystem_isProperWeightFn :
    (completeGraph (Fin 4)).IsProperWeightFn fig7Cryptosystem.pubWeight := by
  rw [fig7Cryptosystem.isProperWeightFn_pub_iff_priv, fig7Cryptosystem_privWeight]
  exact easyKmWeights_isProperWeightFn (by decide) (by decide) (by decide)

/-- `[fig7EdgeC, fig7EdgeE]` is a matching sequence in `K₄` (`0 — 3 — 1`). -/
theorem fig7EdgeCE_isMatchingSequence :
    (completeGraph (Fin 4)).IsMatchingSequence [fig7EdgeC, fig7EdgeE] := by
  have h03 : (completeGraph (Fin 4)).Adj (0 : Fin 4) 3 := by decide
  have h31 : (completeGraph (Fin 4)).Adj (3 : Fin 4) 1 := by decide
  let P : (completeGraph (Fin 4)).Walk (0 : Fin 4) 1 := Walk.cons h03 (Walk.cons h31 Walk.nil)
  have hP : P.IsPath := by
    rw [Walk.isPath_def]; simp [P]
  have hnil : ¬ P.Nil := by simp [P]
  have hseq : P.edgeSeq = [fig7EdgeC, fig7EdgeE] := by
    simp only [P, Walk.edgeSeq_cons, Walk.edgeSeq_nil, fig7EdgeC, fig7EdgeE, List.cons.injEq,
      and_true, true_and]
    exact Subtype.ext Sym2.eq_swap
  rw [← hseq]
  exact IsMatchingSequence.of_isPath hP hnil

/-- **Figure 7 end-to-end verification (`bolotnikov_irmatov.tex:993-1024`)**:
encrypting `"NO"` (`[c, e]`) gives `(3, 0, 17, 11) ≡ (3, 0, 17, -12) (mod 23)`, applying
`fig7PrivLinear` yields `(9, 20, 0, 0)`, peeling recovers `{c, e}`, and reversing `[e, c]`
gives `-encrypt [c, e] ≠ encrypt [c, e]`. -/
theorem fig7Cryptosystem_encrypt_NO_and_disambiguate :
    [fig7EdgeC, fig7EdgeE].map fig7Letter = ['N', 'O'] ∧
      fig7Cryptosystem.encrypt [fig7EdgeC, fig7EdgeE] = ![3, 0, 17, 11] ∧
      fig7Cryptosystem.privLinear ![3, 0, 17, 11] = ![9, 20, 0, 0] ∧
      peelingLoop 4 23 (fig7Cryptosystem.privLinear
        (fig7Cryptosystem.encrypt [fig7EdgeC, fig7EdgeE])) = some {fig7EdgeC, fig7EdgeE} ∧
      fig7Cryptosystem.encrypt [fig7EdgeE, fig7EdgeC] =
        - fig7Cryptosystem.encrypt [fig7EdgeC, fig7EdgeE] ∧
      fig7Cryptosystem.encrypt [fig7EdgeE, fig7EdgeC] ≠
        fig7Cryptosystem.encrypt [fig7EdgeC, fig7EdgeE] := by
  have henc : fig7Cryptosystem.encrypt [fig7EdgeC, fig7EdgeE] = ![3, 0, 17, 11] := by
    rw [BolotnikovIrmatovCryptosystem.encrypt_def, altEdgeSum_cons, altEdgeSum_singleton]
    decide
  have hpriv : fig7Cryptosystem.privLinear ![3, 0, 17, 11] = ![9, 20, 0, 0] := by
    change fig7RepairedMat.mulVec ![3, 0, 17, 11] = ![9, 20, 0, 0]
    decide
  have hpeel : peelingLoop 4 23
      (fig7Cryptosystem.privLinear (fig7Cryptosystem.encrypt [fig7EdgeC, fig7EdgeE])) =
      some {fig7EdgeC, fig7EdgeE} := by
    have hset : ([fig7EdgeC, fig7EdgeE] : List (completeGraph (Fin 4)).edgeSet).toFinset =
        {fig7EdgeC, fig7EdgeE} := by ext x; simp
    rw [← hset]
    exact cryptosystem_decrypt_eq (by decide) (by decide) (by decide)
      fig7Cryptosystem fig7Cryptosystem_privWeight fig7EdgeCE_isMatchingSequence
  refine ⟨by decide, henc, hpriv, hpeel, ?_, ?_⟩
  · exact encrypt_reverse_eq_neg_of_even fig7Cryptosystem
      (by decide : Even ([fig7EdgeC, fig7EdgeE].length))
  · exact encrypt_reverse_ne_of_even (by decide : Odd 23) fig7Cryptosystem
      fig7Cryptosystem_isProperWeightFn fig7EdgeCE_isMatchingSequence (by decide)

end Figure7

end Papers.arxiv_2411_19351
