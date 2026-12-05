module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "More Heffter
   Spaces via finite fields", arXiv:2408.12412, https://arxiv.org/abs/2408.12412. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Buratti and Anita Pasotti,
"More Heffter Spaces via finite fields", arXiv:2408.12412 (v1),
https://arxiv.org/abs/2408.12412. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_12412/README.md.
-/

public import Papers.arxiv_2408_12412.CyclotomicHalfSets
public import Papers.arxiv_2408_12412.CycleSystems

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# `(6, 6)` Heffter Spaces and Orthogonal `6`-Cycle Systems for Primes in `[109, 8000]`

Unconditional verification under standard Lean axioms of the finite-prime existence range for
`k = 6`, `r = 6` in Marco Buratti and Anita Pasotti, *More Heffter Spaces via finite fields*
(`arXiv:2408.12412v1`): every prime `q ≡ 13 [MOD 24]` in `[109, 8000]` admits a simple
`((q - 1) / 2, 6; 6)` Heffter space over `ZMod q` (constructed via a normalized simple `(V, 6, 6)`
Heffter difference matrix on the standard cyclotomic half-set of order `12` for all `109 < q < 8000`
and on the signed cyclotomic half-set for `q = 109`), and consequently six mutually orthogonal
`6`-cycle systems of order `q`.

## Main declarations

- `exists_simpleHeffterDiffMatrix_six_six_of_prime_mem_Ioo`: for every prime `q ≡ 13 [MOD 24]`
  with `109 < q < 8000`, there exist a primitive root `g : (ZMod q)ˣ` and a normalized simple
  `(V, 6, 6)` Heffter difference matrix over `ZMod q` on `V = standardCyclotomicHalfSet g 6`.
- `exists_simple_heffterSpace_six_six_of_prime_mem_Icc`: for every prime `q ≡ 13 [MOD 24]` in
  `[109, 8000]`, there exists a simple `((q - 1) / 2, 6; 6)` Heffter space over `ZMod q`.
- `nonempty_heffterSpace_six_six_of_prime_mem_Icc`: existence of a `((q - 1) / 2, 6; 6)` Heffter
  space over `ZMod q` for every prime `q ≡ 13 [MOD 24]` in `[109, 8000]`.
- `existsMutuallyOrthogonalCycleSystems_six_of_prime_mem_Icc`: existence of `6` mutually
  orthogonal `6`-cycle systems of order `q` for every prime `q ≡ 13 [MOD 24]` in `[109, 8000]`.

## Source correspondence

- Standard cyclotomic `(V, 6, 6)` Heffter difference matrices on `(109, 8000)`: Section 2,
  lines 454–495 of `main.tex`.
- Proposition `\label{>109}`: Section 2, lines 498–500 of `main.tex`.
- Orthogonal `6`-cycle systems starting from `q = 109`: Section 4, lines 622–624 of
  `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_12412

/-! ### 1. Reflected modular arithmetic and primality / primitive-root checkers -/

private def powModAux (b e m acc : ℕ) : ℕ → ℕ
  | 0 => acc
  | k + 1 =>
    if e == 0 then acc
    else powModAux ((b * b) % m) (e / 2) m (if e % 2 == 1 then (acc * b) % m else acc) k

private def powMod (b e m : ℕ) : ℕ := powModAux (b % m) e m (1 % m) 13

private lemma powModAux_lt {b m : ℕ} (hm : 0 < m) :
    ∀ (k e acc : ℕ), acc < m → powModAux b e m acc k < m
  | 0, _, _, hacc => hacc
  | k + 1, e, acc, hacc => by
    unfold powModAux; cases e == 0
    · cases e % 2 == 1
      · exact powModAux_lt hm k (e / 2) acc hacc
      · exact powModAux_lt hm k (e / 2) _ (Nat.mod_lt _ hm)
    · exact hacc

private lemma powMod_lt {b e m : ℕ} (hm : 1 < m) : powMod b e m < m :=
  powModAux_lt (by omega) 13 e (1 % m) (Nat.mod_lt 1 (by omega))

private lemma powModAux_cast_zmod (m : ℕ) :
    ∀ (k b e acc : ℕ), e < 2 ^ k →
      ((powModAux b e m acc k : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e
  | 0, _, e, acc, he => by
    have he0 : e = 0 := by simpa using he
    rw [he0]; simp [powModAux]
  | k + 1, b, e, acc, he => by
    unfold powModAux; cases he0 : e == 0
    · have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      cases hodd : e % 2 == 1
      · have hmod0 : e % 2 = 0 := by have := beq_eq_false_iff_ne.mp hodd; omega
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [powModAux_cast_zmod m k ((b * b) % m) (e / 2) acc he2,
          ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
      · have hmod1 : e % 2 = 1 := beq_iff_eq.mp hodd
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [powModAux_cast_zmod m k ((b * b) % m) (e / 2) ((acc * b) % m) he2,
          ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ← sq, ← pow_mul,
          mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have hez : e = 0 := beq_iff_eq.mp he0; subst hez; simp

private lemma powMod_cast_zmod (b e m : ℕ) (he : e < 8192) :
    ((powMod b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  have he' : e < 2 ^ 13 := by omega
  unfold powMod
  rw [powModAux_cast_zmod m 13 (b % m) e (1 % m) he', ZMod.natCast_mod, ZMod.natCast_mod,
    Nat.cast_one, one_mul]

private lemma eq_of_natCast_zmod_eq {q x y : ℕ} (hx : x < q) (hy : y < q)
    (h : (x : ZMod q) = (y : ZMod q)) : x = y := by
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval

private def smallDivs : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

private lemma mem_smallDivs_of_mem_Icc {d : ℕ} (h2 : 2 ≤ d) (h25 : d ≤ 25) : d ∈ smallDivs := by
  have heq : List.range' 2 24 = smallDivs := rfl
  exact heq ▸ List.mem_range'.mpr ⟨d - 2, by omega, by omega⟩

private def isPrimeSmall (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble (p + 1) 676 && smallDivs.all fun d ↦ Nat.ble p d || !(p % d == 0)

private lemma prime_of_isPrimeSmall {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨hp2, hp_lt⟩, hall⟩ := h
  by_contra hnp
  let d := p.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_sq : d ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : d ≤ 25 := by
    by_contra hgt
    have h26 : 26 ≤ d := by omega
    have hmul : 26 * 26 ≤ d * d := Nat.mul_le_mul h26 h26
    rw [sq] at hd_sq; omega
  have hd_lt : d < p :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) fun heq ↦ hnp (heq ▸ hd_prime)
  rcases hall d (mem_smallDivs_of_mem_Icc hd_prime.two_le hd_le) with hle | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private lemma exists_mem_dvd_of_prime_dvd_prod {r : ℕ} (hr : r.Prime) :
    ∀ {xs : List ℕ}, r ∣ xs.prod → ∃ p ∈ xs, r ∣ p
  | [], h => absurd (Nat.eq_one_of_dvd_one h) hr.ne_one
  | x :: xs, h => by
    rw [List.prod_cons] at h
    rcases hr.dvd_mul.mp h with hrx | hrxs
    · exact ⟨x, List.mem_cons_self, hrx⟩
    · obtain ⟨p, hp, hrp⟩ := exists_mem_dvd_of_prime_dvd_prod hr hrxs
      exact ⟨p, List.mem_cons_of_mem x hp, hrp⟩

private lemma pow_inj_of_lt_orderOf {G : Type*} [Group G] {u : G} {a b : ℕ}
    (ha : a < orderOf u) (hb : b < orderOf u) (hab : u ^ a = u ^ b) : a = b := by
  have haux : ∀ {x y : ℕ}, x ≤ y → y < orderOf u → u ^ x = u ^ y → x = y := by
    intro x y hxy hy hp
    have hsub : u ^ (y - x) = 1 := mul_left_cancel (a := u ^ x)
      (by rw [← pow_add, Nat.add_sub_of_le hxy, mul_one, hp])
    have hdvd : orderOf u ∣ y - x := orderOf_dvd_iff_pow_eq_one.mpr hsub
    rcases eq_or_ne (y - x) 0 with h0 | hpos
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd; omega
  exact (le_total a b).elim (fun hle ↦ haux hle hb hab) fun hge ↦ (haux hge ha hab.symm).symm

private def checkGen (q g : ℕ) (rfacs : List ℕ) : Bool :=
  let facs := 2 :: 2 :: 3 :: rfacs
  Nat.ble 1 g && Nat.ble (g + 1) q && Nat.ble q 8192 && (facs.prod == q - 1) &&
    facs.all fun p ↦ isPrimeSmall p && !(powMod g ((q - 1) / p) q == 1)

private lemma checkGen_sound {q g : ℕ} {rfacs : List ℕ} [Fact q.Prime]
    (h : checkGen q g rfacs = true) :
    ∃ u : (ZMod q)ˣ, (u : ZMod q) = (g : ZMod q) ∧ orderOf u = q - 1 ∧
      ∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers u := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  let facs := 2 :: 2 :: 3 :: rfacs
  change (Nat.ble 1 g && Nat.ble (g + 1) q && Nat.ble q 8192 && (facs.prod == q - 1) &&
    facs.all fun p ↦ isPrimeSmall p && !(powMod g ((q - 1) / p) q == 1)) = true at h
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨hg_pos, hg_lt⟩, hq_le⟩, hprod⟩, hfacs⟩ := h
  have hg_ne : (g : ZMod q) ≠ 0 := fun h0 ↦ by
    have h0' : (g : ZMod q) = ((0 : ℕ) : ZMod q) := by simpa using h0
    exact absurd (eq_of_natCast_zmod_eq hg_lt (by omega) h0') (by omega)
  let u : (ZMod q)ˣ := Units.mk0 (g : ZMod q) hg_ne
  have hcard_u : Fintype.card (ZMod q)ˣ = q - 1 := by rw [Fintype.card_units, ZMod.card q]
  have hdvd_ord : orderOf u ∣ q - 1 := hcard_u ▸ orderOf_dvd_card (x := u)
  have hord_eq : orderOf u = q - 1 := by
    by_contra hne
    have hord_lt : orderOf u < q - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd_ord) hne
    let k := (q - 1) / orderOf u
    have hmul : orderOf u * k = q - 1 := Nat.mul_div_cancel' hdvd_ord
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
      · rw [Nat.lt_one_iff.mp hk0, mul_zero] at hmul; omega
      · rw [hk1, mul_one] at hmul; omega
      · exact hk2
    let r := k.minFac
    have hr_prime : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd_k : r ∣ k := Nat.minFac_dvd k
    have hr_prod : r ∣ facs.prod := by
      rw [hprod]; exact dvd_trans hr_dvd_k ⟨orderOf u, by rw [mul_comm, hmul]⟩
    obtain ⟨p, hp_mem, hr_dvd_p⟩ := exists_mem_dvd_of_prime_dvd_prod hr_prime hr_prod
    obtain ⟨hp_sm, hpow_ne⟩ := hfacs p hp_mem
    have hp_prime : p.Prime := prime_of_isPrimeSmall hp_sm
    have hrp : r = p := ((Nat.dvd_prime hp_prime).mp hr_dvd_p).resolve_left hr_prime.ne_one
    obtain ⟨t, ht⟩ : p ∣ k := hrp ▸ hr_dvd_k
    have hdiv_eq : (q - 1) / p = orderOf u * t := by
      rw [show q - 1 = p * (orderOf u * t) by rw [← hmul, ht]; ring,
        Nat.mul_div_right _ hp_prime.pos]
    have hu_one : u ^ ((q - 1) / p) = 1 := by rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hu_pow : ((u ^ ((q - 1) / p) : (ZMod q)ˣ) : ZMod q) = (g : ZMod q) ^ ((q - 1) / p) :=
      Units.val_pow_eq_pow_val u ((q - 1) / p)
    have hcast1 : ((powMod g ((q - 1) / p) q : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [powMod_cast_zmod g ((q - 1) / p) q (by have := Nat.div_le_self (q - 1) p; omega),
        ← hu_pow, hu_one, Units.val_one, Nat.cast_one]
    exact hpow_ne (eq_of_natCast_zmod_eq (powMod_lt (by omega)) (by omega) hcast1)
  refine ⟨u, rfl, hord_eq, fun x ↦ ?_⟩
  let S : Finset (ZMod q)ˣ := (Finset.range (q - 1)).image fun e ↦ u ^ e
  have hinj : Set.InjOn (fun e : ℕ ↦ u ^ e) (Finset.range (q - 1)) := fun e₁ he₁ e₂ he₂ heq ↦
    pow_inj_of_lt_orderOf (hord_eq.symm ▸ Finset.mem_range.mp he₁)
      (hord_eq.symm ▸ Finset.mem_range.mp he₂) heq
  have hxS : x ∈ S := Finset.eq_univ_of_card S
    (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, hcard_u]) ▸ Finset.mem_univ x
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hxS
  exact Subgroup.mem_zpowers_iff.mpr ⟨e, zpow_natCast u e⟩

/-! ### 2. Reflected `(6, 6)` simple Heffter difference matrix checker -/

private def signAt (is109 : Bool) (i : Fin 6) : Bool := is109 && (i.1 == 1 || i.1 == 3)

private structure Row5 where (e1 e2 e3 e4 e5 : ℕ)

private def Row5.quot (r : Row5) (i : Fin 6) : ℕ :=
  match i.1 with | 0 => 0 | 1 => r.e1 | 2 => r.e2 | 3 => r.e3 | 4 => r.e4 | _ => r.e5

private def Row5.exp (is109 : Bool) (r : Row5) (i : Fin 6) : ℕ :=
  12 * r.quot i + if signAt is109 i then i.1 + 6 else i.1

private structure Mat6 where (r0 r1 r2 r3 r4 r5 : Row5)

private def Mat6.row (M : Mat6) (h : Fin 6) : Row5 :=
  match h.1 with | 0 => M.r0 | 1 => M.r1 | 2 => M.r2 | 3 => M.r3 | 4 => M.r4 | _ => M.r5

private def Mat6.exp (is109 : Bool) (M : Mat6) (h i : Fin 6) : ℕ := (M.row h).exp is109 i

private def toMat6 : List ℕ → Option Mat6
  | [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, c1, c2, c3, c4, c5,
     d1, d2, d3, d4, d5, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5] =>
    some ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4, c5⟩,
      ⟨d1, d2, d3, d4, d5⟩, ⟨f1, f2, f3, f4, f5⟩, ⟨g1, g2, g3, g4, g5⟩⟩
  | _ => none

private def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private lemma mem_fin6List (x : Fin 6) : x ∈ fin6List := by fin_cases x <;> decide

private def vec6 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) (i : Fin 6) : α :=
  match i.1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

private def allDistinct6 (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
  let v := vec6 a0 a1 a2 a3 a4 a5
  fin6List.all fun x ↦ fin6List.all fun y ↦ (x.1 == y.1) || !(v x == v y)

private lemma allDistinct6_inj {a0 a1 a2 a3 a4 a5 : ℕ}
    (h : allDistinct6 a0 a1 a2 a3 a4 a5 = true) {x y : Fin 6}
    (heq : vec6 a0 a1 a2 a3 a4 a5 x = vec6 a0 a1 a2 a3 a4 a5 y) : x = y := by
  simp only [allDistinct6, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact (h x (mem_fin6List x) y (mem_fin6List y)).elim Fin.ext fun hne ↦ absurd heq hne

private def checkRow (q g : ℕ) (is109 : Bool) (r : Row5) : Bool :=
  (fin6List.all fun i ↦ Nat.ble (r.exp is109 i + 1) (q - 1)) &&
    let s0 := powMod g (r.exp is109 0) q
    let s1 := (s0 + powMod g (r.exp is109 1) q) % q
    let s2 := (s1 + powMod g (r.exp is109 2) q) % q
    let s3 := (s2 + powMod g (r.exp is109 3) q) % q
    let s4 := (s3 + powMod g (r.exp is109 4) q) % q
    let s5 := (s4 + powMod g (r.exp is109 5) q) % q
    (s5 == 0) && allDistinct6 s0 s1 s2 s3 s4 s5

private def checkCols (q : ℕ) (is109 : Bool) (M : Mat6) : Bool :=
  let qm1 := q - 1
  fin6List.all fun i ↦ fin6List.all fun j ↦ Nat.ble j.1 i.1 ||
    allDistinct6
      ((M.r0.exp is109 i + qm1 - M.r0.exp is109 j) % qm1)
      ((M.r1.exp is109 i + qm1 - M.r1.exp is109 j) % qm1)
      ((M.r2.exp is109 i + qm1 - M.r2.exp is109 j) % qm1)
      ((M.r3.exp is109 i + qm1 - M.r3.exp is109 j) % qm1)
      ((M.r4.exp is109 i + qm1 - M.r4.exp is109 j) % qm1)
      ((M.r5.exp is109 i + qm1 - M.r5.exp is109 j) % qm1)

private inductive CertEntry where
  | c (a : ℕ)
  | p (g : ℕ) (rfacs qs : List ℕ)

private def checkEntry (e : CertEntry) (m : ℕ) : Bool :=
  let q := 24 * m + 13
  match e with
  | .c a => Nat.ble 2 a && Nat.ble (a + 1) q && (q % a == 0)
  | .p g rfacs qs =>
    match toMat6 qs with
    | none => false
    | some M =>
      let is109 : Bool := (m == 4)
      checkGen q g rfacs && (fin6List.all fun h ↦ checkRow q g is109 (M.row h)) &&
        checkCols q is109 M

private def checkAll : List CertEntry → ℕ → Bool
  | [], _ => true
  | e :: rest, m₀ => checkEntry e m₀ && checkAll rest (m₀ + 1)

private lemma checkEntry_of_checkAll :
    ∀ (cs : List CertEntry) (m₀ k : ℕ) (hk : k < cs.length),
      checkAll cs m₀ = true → checkEntry (cs[k]) (m₀ + k) = true
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: rest, m₀, 0, _, h => by simp only [checkAll, Bool.and_eq_true] at h; simpa using h.1
  | _ :: rest, m₀, k + 1, hk, h => by
    simp only [checkAll, Bool.and_eq_true] at h
    simpa [Nat.add_right_comm, Nat.add_assoc] using
      checkEntry_of_checkAll rest (m₀ + 1) k (Nat.lt_of_succ_lt_succ hk) h.2

private lemma sum_Iic_fin_six {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) (j : Fin 6) :
    ∑ i ∈ Finset.Iic j, f i =
      vec6 (f 0) (f 0 + f 1) (f 0 + f 1 + f 2) (f 0 + f 1 + f 2 + f 3)
        (f 0 + f 1 + f 2 + f 3 + f 4) (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) j := by
  have h0 : Finset.Iic (0 : Fin 6) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 6) = insert 0 {1} := by decide
  have h2 : Finset.Iic (2 : Fin 6) = insert 0 (insert 1 {2}) := by decide
  have h3 : Finset.Iic (3 : Fin 6) = insert 0 (insert 1 (insert 2 {3})) := by decide
  have h4 : Finset.Iic (4 : Fin 6) = insert 0 (insert 1 (insert 2 (insert 3 {4}))) := by decide
  have h5 : Finset.Iic (5 : Fin 6) = Finset.univ := by decide
  rcases j with ⟨jv, hjv⟩; interval_cases jv
  · change ∑ i ∈ Finset.Iic (0 : Fin 6), f i = _; rw [h0]; simp [vec6]
  · change ∑ i ∈ Finset.Iic (1 : Fin 6), f i = _
    rw [h1, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
  · change ∑ i ∈ Finset.Iic (2 : Fin 6), f i = _
    rw [h2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [vec6, add_assoc]
  · change ∑ i ∈ Finset.Iic (3 : Fin 6), f i = _
    rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; simp [vec6, add_assoc]
  · change ∑ i ∈ Finset.Iic (4 : Fin 6), f i = _
    rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [vec6, add_assoc]
  · change ∑ i ∈ Finset.Iic (5 : Fin 6), f i = _; rw [h5, Fin.sum_univ_six]; rfl

private lemma checkEntry_prime_sound {q m : ℕ} {e : CertEntry} [Fact q.Prime]
    (hq_eq : q = 24 * m + 13) (hm_hi : m ≤ 332) (he : checkEntry e m = true) :
    ∃ (u : (ZMod q)ˣ) (B : Matrix (Fin 6) (Fin 6) (ZMod q)),
      (∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers u) ∧
      IsNormalizedHeffterDiffMatrix u 6 6 (signAt (m == 4)) B ∧
      IsSimpleHeffterDiffMatrix u 6 6 (signAt (m == 4)) B := by
  have hq_prime : q.Prime := Fact.out
  cases e with
  | c a =>
    simp only [checkEntry, ← hq_eq, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at he
    obtain ⟨⟨ha1, haq⟩, hmod⟩ := he
    rcases hq_prime.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  | p g rfacs qs =>
    simp only [checkEntry, ← hq_eq] at he
    cases hM : toMat6 qs with
    | none => simp [hM] at he
    | some M =>
      rw [hM] at he
      simp only [Bool.and_eq_true, List.all_eq_true] at he
      obtain ⟨⟨hgen, hrows⟩, hcols⟩ := he
      obtain ⟨u, hu_val, hord, hg_gen⟩ := checkGen_sound hgen
      let is109 : Bool := (m == 4)
      let B : Matrix (Fin 6) (Fin 6) (ZMod q) :=
        Matrix.of fun h i ↦ ((u ^ M.exp is109 h i : (ZMod q)ˣ) : ZMod q)
      have hq_mod12 : Fintype.card (ZMod q) ≡ 2 * 6 + 1 [MOD 4 * 6] := by
        rw [ZMod.card q, Nat.ModEq]; omega
      have hq2 : 2 ≤ q := hq_prime.two_le
      have hqm1_lt : q - 1 < 8192 := by omega
      have hmem : ∀ (h i : Fin 6), B h i ∈ cyclotomicHalfSetPart u 6 (signAt is109) i := by
        intro h i
        rw [cyclotomicHalfSetPart_eq_cyclotomicClass hg_gen hq_mod12]
        exact pow_mem_cyclotomicClass_of_modEq
          (by simp [Mat6.exp, Row5.exp, Nat.ModEq, show 2 * 6 = 12 from rfl])
      have hrow_props : ∀ h : Fin 6,
          (∀ i : Fin 6, M.exp is109 h i < q - 1) ∧
          ∑ i : Fin 6, B h i = 0 ∧
          Function.Injective fun j : Fin 6 ↦ ∑ i ∈ Finset.Iic j, B h i := by
        intro h
        have hr := hrows h (mem_fin6List h)
        simp only [checkRow, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, beq_iff_eq] at hr
        obtain ⟨hexp_all, hs5, hps_dist⟩ := hr
        have hexp_lt : ∀ i : Fin 6, M.exp is109 h i < q - 1 := fun i ↦
          hexp_all i (mem_fin6List i)
        let r := M.row h
        have hb_cast : ∀ i : Fin 6, B h i = ((powMod g (r.exp is109 i) q : ℕ) : ZMod q) := by
          intro i
          change ((u ^ M.exp is109 h i : (ZMod q)ˣ) : ZMod q) = _
          rw [Units.val_pow_eq_pow_val, hu_val]
          exact (powMod_cast_zmod g (M.exp is109 h i) q
            (lt_of_lt_of_le (hexp_lt i) hqm1_lt.le)).symm
        let s0 := powMod g (r.exp is109 0) q
        let s1 := (s0 + powMod g (r.exp is109 1) q) % q
        let s2 := (s1 + powMod g (r.exp is109 2) q) % q
        let s3 := (s2 + powMod g (r.exp is109 3) q) % q
        let s4 := (s3 + powMod g (r.exp is109 4) q) % q
        let s5 := (s4 + powMod g (r.exp is109 5) q) % q
        let sv := vec6 s0 s1 s2 s3 s4 s5
        have hsv_lt : ∀ j : Fin 6, sv j < q := fun j ↦ by
          fin_cases j
          · exact powMod_lt hq2
          · exact Nat.mod_lt _ hq_prime.pos
          · exact Nat.mod_lt _ hq_prime.pos
          · exact Nat.mod_lt _ hq_prime.pos
          · exact Nat.mod_lt _ hq_prime.pos
          · exact Nat.mod_lt _ hq_prime.pos
        have hsv_eq : ∀ j : Fin 6, (sv j : ZMod q) = ∑ i ∈ Finset.Iic j, B h i := fun j ↦ by
          rw [sum_Iic_fin_six, hb_cast 0, hb_cast 1, hb_cast 2, hb_cast 3, hb_cast 4, hb_cast 5]
          fin_cases j <;> simp [sv, vec6, s0, s1, s2, s3, s4, s5, ZMod.natCast_mod, add_assoc]
        have hs5' : s5 = 0 := hs5
        have hsum0 : ∑ i : Fin 6, B h i = 0 := by
          have hI5 : Finset.Iic (5 : Fin 6) = Finset.univ := by decide
          rw [← hI5, ← hsv_eq 5]; change (s5 : ZMod q) = 0; rw [hs5', Nat.cast_zero]
        have hps_inj : Function.Injective fun j : Fin 6 ↦ ∑ i ∈ Finset.Iic j, B h i := by
          intro j₁ j₂ hj; dsimp only at hj
          have hj' : (sv j₁ : ZMod q) = (sv j₂ : ZMod q) :=
            (hsv_eq j₁).trans (hj.trans (hsv_eq j₂).symm)
          exact allDistinct6_inj hps_dist (eq_of_natCast_zmod_eq (hsv_lt j₁) (hsv_lt j₂) hj')
        exact ⟨hexp_lt, hsum0, hps_inj⟩
      have hdiv_inj :
          ∀ ⦃i j : Fin 6⦄, i < j → Function.Injective fun h : Fin 6 ↦ B h i / B h j := by
        intro i j hij h₁ h₂ hratio
        simp only [checkCols, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at hcols
        have hdist := (hcols i (mem_fin6List i) j (mem_fin6List j)).resolve_left (not_le_of_gt hij)
        have hqm1_pos : 0 < q - 1 := by omega
        have hu_qm1 : u ^ (q - 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
        let dv : Fin 6 → ℕ := fun h ↦ (M.exp is109 h i + (q - 1) - M.exp is109 h j) % (q - 1)
        have hdv_pow : ∀ h : Fin 6, ((u ^ dv h : (ZMod q)ˣ) : ZMod q) = B h i / B h j := by
          intro h
          have hej : M.exp is109 h j < q - 1 := (hrow_props h).1 j
          let N := M.exp is109 h i + (q - 1) - M.exp is109 h j
          have hN_pow : u ^ N = u ^ dv h := by
            change u ^ N = u ^ (N % (q - 1))
            conv_lhs => rw [← Nat.div_add_mod N (q - 1)]
            rw [pow_add, pow_mul, hu_qm1, one_pow, one_mul]
          have hmul_u : u ^ dv h * u ^ M.exp is109 h j = u ^ M.exp is109 h i := by
            rw [← hN_pow, ← pow_add,
              show N + M.exp is109 h j = M.exp is109 h i + (q - 1) by omega,
              pow_add, hu_qm1, mul_one]
          exact (eq_div_iff (u ^ M.exp is109 h j).ne_zero).mpr (by
            change ((u ^ dv h : (ZMod q)ˣ) : ZMod q) *
              ((u ^ M.exp is109 h j : (ZMod q)ˣ) : ZMod q) =
              ((u ^ M.exp is109 h i : (ZMod q)ˣ) : ZMod q)
            rw [← Units.val_mul, hmul_u])
        have hu_eq : u ^ dv h₁ = u ^ dv h₂ :=
          Units.ext ((hdv_pow h₁).trans (hratio.trans (hdv_pow h₂).symm))
        have hdv_eq : dv h₁ = dv h₂ :=
          pow_inj_of_lt_orderOf (hord.symm ▸ Nat.mod_lt _ hqm1_pos)
            (hord.symm ▸ Nat.mod_lt _ hqm1_pos) hu_eq
        have hvec : ∀ h : Fin 6,
            vec6 ((M.r0.exp is109 i + (q - 1) - M.r0.exp is109 j) % (q - 1))
              ((M.r1.exp is109 i + (q - 1) - M.r1.exp is109 j) % (q - 1))
              ((M.r2.exp is109 i + (q - 1) - M.r2.exp is109 j) % (q - 1))
              ((M.r3.exp is109 i + (q - 1) - M.r3.exp is109 j) % (q - 1))
              ((M.r4.exp is109 i + (q - 1) - M.r4.exp is109 j) % (q - 1))
              ((M.r5.exp is109 i + (q - 1) - M.r5.exp is109 j) % (q - 1)) h = dv h := fun h ↦ by
          fin_cases h <;> rfl
        exact allDistinct6_inj hdist ((hvec h₁).trans (hdv_eq.trans (hvec h₂).symm))
      have hB : IsHeffterDiffMatrix u 6 6 (signAt is109) B :=
        ⟨fun h ↦ (hrow_props h).2.1, hmem, hdiv_inj⟩
      exact ⟨u, B, hg_gen,
        isNormalizedHeffterDiffMatrix_iff_of_neZero.mpr
          ⟨hB, by simp [signAt], fun h ↦ by simp [B, Mat6.exp, Row5.exp, Row5.quot, signAt]⟩,
        ⟨hB, fun h ↦ (hrow_props h).2.2⟩⟩

/-! ### 3. Certified quotient chunks (`m ∈ [4, 332]`, `4` chunks of `≤ 83` entries) -/

private def certs0 : List CertEntry := [
  .p 6 [3,3] [4,1,3,8,5,5,5,8,1,8,7,3,4,7,2,8,0,6,6,7,1,4,2,3,6,3,2,7,4,3], .c 7, .p 5 [13] [0,0,
  0,11,9,1,2,3,7,4,2,1,9,10,0,4,6,8,3,10,5,12,6,6,5,7,10,2,1,2], .p 2 [3,5] [4,11,7,1,11,7,9,14,7,
  13,1,14,13,2,9,5,13,6,8,1,0,5,0,5,2,13,10,11,9,12], .c 5, .p 6 [19] [16,13,1,5,13,4,3,2,10,16,6,
  11,11,17,9,3,17,12,6,3,11,15,17,1,0,5,14,8,9,4], .c 11, .p 5 [23] [2,8,1,9,22,14,10,16,14,0,17,
  4,13,6,9,13,1,4,8,19,20,15,3,12,16,16,7,11,13,4], .c 7, .c 5, .p 2 [29] [21,15,2,6,17,27,5,5,19,
  28,22,13,1,3,20,14,12,6,23,4,8,3,23,9,16,26,19,27,20,19], .p 2 [31] [7,7,0,3,20,16,30,30,0,22,8,
  9,12,24,17,1,4,29,8,28,22,20,21,26,29,11,24,7,22,0], .p 5 [3,11] [10,8,25,25,24,0,11,3,1,21,22,
  21,30,8,17,30,13,8,20,13,13,26,23,26,20,20,9,20,22,0], .p 2 [5,7] [23,12,8,32,31,12,29,0,27,2,
  30,28,32,9,11,34,31,20,3,1,0,8,11,33,23,3,33,3,13,8], .c 5, .c 7, .c 17, .c 11, .p 2 [3,3,5] [6,
  8,7,34,40,18,10,41,10,35,21,17,21,5,16,14,31,18,7,42,20,40,29,2,19,41,24,16,13,31], .c 5, .c 19,
  .p 2 [3,17] [41,21,24,12,6,23,39,33,35,44,27,38,23,10,40,22,46,44,26,30,48,9,50,50,41,19,44,4,5,
  18], .c 7, .p 2 [5,11] [28,18,13,27,44,47,35,27,54,27,41,27,36,29,18,10,32,0,16,16,18,19,50,33,
  2,1,39,53,38,49], .c 5, .p 2 [59] [38,2,47,17,35,49,39,9,3,19,39,57,44,54,1,44,51,17,36,50,27,8,
  6,53,26,54,53,3,41,29], .p 6 [61] [21,10,21,37,52,31,58,56,17,35,58,4,31,11,18,27,41,13,60,1,23,
  35,10,16,36,40,60,38,55,38], .p 2 [3,3,7] [7,37,51,52,2,42,39,28,38,52,15,54,41,27,33,18,2,24,
  15,10,39,22,58,20,43,54,17,0,5,62], .c 11, .c 5, .p 2 [3,23] [61,49,19,1,20,6,37,58,63,33,20,16,
  42,67,61,38,48,47,41,9,5,47,5,22,25,41,10,10,30,52], .p 2 [71] [23,43,3,41,52,16,64,36,46,44,21,
  14,54,70,4,41,56,43,48,62,32,4,10,6,0,62,1,34,24,25], .p 2 [73] [63,43,13,16,11,69,17,44,60,20,
  53,53,11,52,32,10,71,54,25,27,25,37,3,18,29,9,24,72,42,4], .c 17, .c 5, .c 13, .c 7,
  .p 7 [83] [56,30,72,66,3,40,70,71,51,80,80,20,41,29,10,14,63,62,68,18,9,82,64,18,21,82,52,26,15,
  76], .p 10 [5,17] [69,55,42,75,11,37,51,7,10,78,44,10,66,84,5,60,81,65,27,82,30,58,51,68,42,72,
  84,31,37,50], .c 5, .p 6 [89] [61,40,47,10,75,10,24,77,71,54,86,80,4,83,51,59,12,61,45,41,19,53,
  62,41,19,4,48,35,53,3], .p 5 [7,13] [15,79,81,85,36,13,83,19,67,59,81,82,69,0,62,76,17,65,15,23,
  7,16,62,13,54,58,29,7,18,81], .p 2 [3,31] [46,17,15,28,89,59,12,9,51,3,31,23,49,20,82,22,13,68,
  69,33,58,3,6,11,65,88,10,40,24,20], .c 7, .c 5, .c 29, .p 2 [101] [76,80,7,44,13,6,78,58,31,61,
  86,84,71,0,84,7,49,57,16,39,62,31,4,52,99,94,34,38,65,83], .p 2 [103] [10,61,50,71,58,51,34,73,
  0,35,82,49,102,4,98,44,12,4,15,37,86,87,69,28,86,39,54,70,35,83], .c 13, .c 5, .c 7, .c 31,
  .c 23, .p 2 [5,23] [44,0,104,108,5,75,75,24,8,38,39,96,86,78,50,21,99,42,67,71,63,88,48,26,79,
  58,106,21,58,114], .c 5, .p 6 [7,17] [32,9,89,11,67,51,65,87,17,32,95,50,75,40,45,62,86,58,110,
  26,43,60,71,61,114,100,7,28,100,39], .p 2 [11,11] [46,90,45,76,92,40,4,96,66,4,92,48,82,119,97,
  62,86,21,67,38,58,79,119,33,10,85,91,24,100,8], .c 7, .c 19, .c 5, .p 2 [3,43] [60,1,113,86,5,
  69,25,98,39,65,111,30,65,31,104,45,52,63,47,89,38,12,3,120,25,108,32,95,51,78], .c 11,
  .p 11 [7,19] [125,116,61,18,66,131,86,46,33,75,27,24,106,31,6,77,77,88,119,125,104,85,89,105,29,
  50,63,83,36,1], .p 2 [3,3,3,5] [4,4,120,102,73,82,27,40,131,39,75,92,13,129,111,67,103,41,80,49,
  30,82,118,82,110,51,90,94,4,96], .c 5, .p 2 [139] [138,83,91,81,125,77,111,5,104,136,116,42,98,
  109,30,39,109,104,12,133,128,126,22,34,103,46,1,39,59,24], .p 2 [3,47] [62,131,118,88,131,39,46,
  133,108,91,118,61,54,28,24,137,140,57,71,117,97,65,107,48,35,139,119,100,7,61], .c 17,
  .p 2 [5,29] [138,42,77,104,96,30,81,52,99,131,102,69,98,58,61,106,118,136,54,141,81,143,120,119,
  41,115,55,116,64,51], .c 5, .p 6 [149] [25,71,62,110,32,83,138,81,9,61,97,86,45,53,109,108,105,
  67,82,81,144,101,123,142,82,137,21,59,141,71], .c 7, .c 11, .p 2 [5,31] [103,101,97,97,134,92,
  28,153,125,108,28,33,0,55,122,105,52,3,107,140,71,108,87,118,56,37,143,152,46,150], .c 5, .c 23,
  .p 5 [7,23] [15,0,143,99,76,97,136,92,67,40,73,7,24,129,109,52,152,33,97,131,62,125,52,136,17,
  35,24,140,160,63], .c 19, .c 7, .c 5, .p 2 [13,13] [102,29,10,41,77,35,124,79,57,122,62,27,36,2,
  120,85,44,90,149,0,49,104,81,46,9,19,154,121,148,126], .p 2 [3,3,19] [5,98,22,14,131,161,138,
  128,152,162,145,51,160,31,170,70,110,43,33,51,20,41,1,7,47,35,7,57,4,57], .c 31
]
private def certs1 : List CertEntry := [
  .c 11, .c 5, .c 7, .c 41, .c 13, .p 2 [5,37] [145,14,90,2,81,42,76,92,125,179,73,141,128,78,21,
  56,0,149,34,119,95,130,101,126,36,70,122,21,55,123], .c 5, .p 2 [3,3,3,7] [152,106,154,147,111,
  136,101,55,116,73,63,29,156,55,117,33,138,20,46,99,37,135,98,121,41,70,98,161,54,142],
  .p 2 [191] [79,125,156,37,106,171,120,58,89,110,7,77,22,65,51,131,143,78,60,123,51,44,3,190,36,
  13,76,70,18,47], .c 7, .p 7 [3,5,13] [165,6,179,187,136,32,111,75,30,31,193,185,63,25,61,168,
  135,147,68,75,16,20,111,144,52,188,32,109,42,163], .c 5, .p 2 [199] [39,147,17,98,40,182,97,144,
  84,74,23,153,82,141,108,142,74,56,161,48,59,138,103,39,23,22,44,64,171,143], .c 19,
  .p 2 [7,29] [66,106,57,189,65,37,151,87,99,99,38,39,189,91,106,195,163,88,21,131,120,58,65,85,
  173,75,114,139,157,54], .c 23, .c 5, .c 13, .c 17, .p 2 [3,71] [129,171,38,194,120,16,188,106,
  125,198,116,200,144,121,183,211,97,49,53,199,106,102,165,70,121,75,44,151,131,123], .c 29, .c 5,
  .c 11, .c 7, .p 2 [223] [76,161,144,52,131,130,154,11,129,75,204,189,33,82,209,181,116,140,162,
  173,164,101,196,222,102,158,105,53,99,201], .c 37, .c 5, .p 6 [229] [146,118,118,221,138,165,
  105,191,29,52,203,119,211,158,188,159,40,61,10,159,44,88,119,100,132,151,144,38,3,55], .c 47,
  .p 2 [233] [55,75,170,108,145,93,42,95,38,194,141,47,209,79,124,62,152,136,226,116,230,138,33,
  180,220,221,85,9,77,130], .c 7, .c 5, .c 19, .c 11, .p 5 [3,3,3,3,3] [72,103,22,116,55,65,63,
  217,22,171,59,20,206,141,188,176,54,210,52,228,121,60,49,186,222,103,97,209,155,108], .c 17,
  .c 5, .c 7, .c 23, .p 2 [11,23] [11,113,125,142,34,12,217,186,153,218,194,2,146,242,64,4,174,39,
  181,16,132,161,131,212,205,79,60,208,237,7], .p 6 [3,5,17] [24,129,149,91,132,81,2,131,67,190,
  195,32,96,139,135,69,199,195,116,253,117,105,79,242,72,254,164,13,23,150], .c 5,
  .p 6 [7,37] [255,207,31,58,164,116,179,247,97,3,16,230,169,226,63,37,142,37,20,75,79,227,47,182,
  57,159,257,67,127,180], .c 13, .c 7, .p 7 [5,53] [5,161,39,107,13,47,40,256,175,82,237,228,159,
  170,255,50,120,178,202,124,70,177,180,157,243,96,25,175,244,71], .c 5, .p 6 [269] [31,169,121,
  25,262,239,167,196,31,152,188,75,18,44,114,153,111,262,263,178,60,67,72,222,40,267,142,5,41,49],
  .p 2 [271] [90,126,268,68,59,2,237,252,215,25,249,5,69,86,50,144,268,24,268,120,256,236,159,131,
  94,140,21,133,23,67], .c 29, .p 6 [5,5,11] [179,24,206,8,173,47,121,14,183,95,250,122,4,251,222,
  237,199,159,235,192,67,1,227,50,202,77,82,80,241,259], .c 5, .c 17, .p 5 [281] [15,10,236,227,
  35,14,8,112,105,165,263,163,182,153,134,133,75,184,240,62,91,280,23,249,70,39,54,277,149,253],
  .c 43, .c 11, .c 5, .p 2 [17,17] [178,25,94,15,266,161,2,279,178,213,68,48,179,251,283,230,43,
  152,241,279,204,269,76,240,86,219,37,163,188,197], .c 7, .p 2 [293] [276,31,202,215,176,163,277,
  26,38,46,116,184,245,83,5,263,117,35,209,193,255,25,143,34,275,98,84,228,232,121],
  .p 7 [5,59] [80,225,103,93,57,252,155,134,130,284,66,246,145,30,136,188,4,261,206,169,42,183,70,
  213,124,218,139,292,240,236], .c 5, .c 37, .p 2 [7,43] [164,241,185,74,222,18,2,9,276,75,78,211,
  190,125,93,201,259,286,27,106,57,185,34,82,86,203,162,267,111,67], .p 2 [3,101] [217,143,253,1,
  285,198,144,181,187,65,91,289,261,18,178,272,269,191,236,302,40,191,195,247,116,285,20,229,40,
  140], .c 7, .c 5, .p 2 [3,103] [281,297,233,233,159,144,101,78,84,262,180,246,296,97,65,142,64,
  175,238,40,111,260,99,277,75,123,276,217,79,139], .p 2 [311] [310,61,178,94,9,187,151,102,7,122,
  230,104,176,199,275,68,254,190,96,25,17,119,8,259,51,244,105,272,116,283], .c 13, .c 19, .c 5,
  .c 7, .p 2 [3,107] [36,170,301,185,68,28,35,163,308,51,217,279,186,303,163,284,87,314,244,314,
  300,223,138,295,94,37,130,104,275,308], .p 2 [17,19] [161,244,81,89,83,91,96,22,301,117,44,154,
  131,145,311,321,20,217,242,276,81,165,119,131,283,251,305,261,225,25], .c 47, .c 5, .c 11,
  .c 29, .c 7, .p 2 [5,67] [22,287,143,100,174,227,318,61,282,196,4,13,207,12,77,217,286,252,262,
  244,327,82,293,253,225,182,118,37,135,160], .c 5
]
private def certs2 : List CertEntry := [
  .c 13, .p 2 [11,31] [181,131,115,250,147,111,181,242,40,306,257,151,207,211,45,162,179,33,44,23,
  19,198,221,104,131,255,138,155,219,277], .c 23, .c 41, .c 5, .c 59, .c 11, .c 19,
  .p 2 [5,71] [352,245,140,344,204,283,12,353,317,53,109,157,240,187,315,333,73,144,229,343,10,65,
  336,331,173,340,181,42,329,341], .c 5, .c 31, .c 7, .p 2 [3,11,11] [240,274,24,116,294,280,145,
  61,179,349,119,240,186,3,317,244,91,316,257,106,55,51,74,218,359,266,311,12,307,153], .c 13,
  .c 5, .c 43, .c 61, .c 11, .c 7, .c 5, .p 6 [379] [330,346,312,129,64,129,180,86,280,5,285,123,
  107,260,362,53,94,215,311,348,335,188,223,358,373,187,182,73,145,163], .c 17, .p 5 [383] [121,
  243,175,101,83,195,19,312,59,92,25,52,149,122,303,84,119,142,22,153,269,142,66,104,320,10,321,
  55,105,327], .p 2 [5,7,11] [144,303,92,38,75,253,195,368,326,170,280,198,176,24,184,50,137,372,
  139,354,248,150,305,111,153,220,41,375,381,272], .c 5, .c 7, .c 13, .c 53, .c 11, .c 5,
  .p 2 [3,7,19] [179,106,295,364,377,247,117,207,290,145,45,32,70,381,184,153,110,61,14,300,96,48,
  2,249,112,333,66,227,209,30], .p 2 [401] [27,77,10,160,156,88,244,218,137,331,378,185,325,236,
  350,234,194,111,187,124,306,66,19,298,46,383,60,188,164,376], .c 7, .p 11 [3,3,3,3,5] [307,295,
  366,76,130,317,218,68,198,316,216,157,360,81,75,10,182,67,402,246,324,7,18,339,209,283,206,162,
  94,140], .c 5, .p 6 [409] [8,90,64,151,169,357,408,85,8,229,211,346,312,189,128,136,147,98,168,
  265,179,87,21,47,71,230,7,309,58,256], .p 2 [3,137] [196,375,217,31,21,119,8,317,153,215,346,
  400,235,15,11,128,162,132,340,352,367,163,91,62,310,131,385,197,364,295], .p 2 [7,59] [267,243,
  306,115,151,282,205,318,42,395,214,41,225,310,215,57,403,60,223,225,353,201,219,185,208,18,198,
  156,190,221], .c 17, .c 5, .c 47, .c 31, .p 2 [3,3,47] [370,296,367,262,265,261,415,239,383,1,
  290,111,327,290,410,382,419,253,223,147,298,289,161,147,215,12,323,158,106,244],
  .p 6 [5,5,17] [84,221,235,381,326,3,341,144,191,100,294,199,265,10,373,0,353,182,392,174,67,396,
  297,379,124,66,141,357,297,161], .c 5, .c 19, .c 7, .p 7 [433] [388,188,75,103,325,271,292,51,
  90,227,61,120,261,367,50,165,56,60,215,377,203,377,361,382,138,161,61,73,46,120], .c 23, .c 5,
  .c 11, .c 67, .c 13, .c 7, .c 5, .c 17, .p 5 [11,41] [408,307,411,9,374,165,90,74,259,335,128,
  137,223,197,67,19,301,389,188,142,299,373,220,215,260,421,77,321,272,290], .p 5 [3,151] [79,448,
  6,318,154,295,23,57,64,115,156,371,18,93,204,370,109,304,316,172,4,143,157,379,399,452,280,140,
  56,174], .c 43, .c 5, .c 7, .c 11, .p 2 [463] [88,82,430,260,147,35,283,288,233,391,411,52,6,
  205,406,152,184,131,101,69,413,248,329,62,144,98,181,420,77,123], .p 6 [3,5,31] [357,203,419,
  109,17,52,86,94,248,86,307,252,297,220,430,388,129,257,363,0,287,253,425,454,214,449,148,87,81,
  168], .c 5, .c 13, .p 5 [3,157] [263,343,36,299,181,154,49,335,146,178,79,443,328,272,195,311,
  132,127,464,219,19,421,383,356,265,97,73,198,243,17], .c 7, .p 2 [5,5,19] [332,168,409,35,227,
  60,272,157,117,351,236,280,289,74,409,284,174,130,293,166,174,421,382,242,373,130,400,126,369,
  67], .c 5, .p 2 [479] [292,67,218,46,326,445,348,347,451,29,390,38,468,449,24,329,301,318,106,
  448,405,448,23,119,53,452,361,10,267,308], .c 23, .c 11, .p 6 [5,97] [324,409,328,101,340,143,
  415,102,17,167,484,413,140,392,463,3,285,83,30,351,194,118,135,343,430,176,321,382,251,25],
  .c 5, .p 2 [3,163] [308,267,290,300,208,218,237,454,34,188,151,50,169,432,379,289,334,344,373,
  64,297,406,216,222,406,34,216,88,307,68], .c 71, .c 61, .c 13, .c 5, .c 53, .c 7
]
private def certs3 : List CertEntry := [
  .p 5 [503] [116,263,110,449,209,271,419,62,453,457,397,320,177,89,285,10,337,331,217,241,318,
  495,250,491,5,389,201,385,50,351], .c 11, .c 5, .c 41, .p 5 [7,73] [140,365,81,326,445,171,92,
  118,237,198,118,395,207,223,150,57,73,461,73,465,206,155,148,39,439,5,314,136,289,329], .c 47,
  .c 7, .c 5, .p 2 [3,173] [410,314,263,148,164,266,348,461,14,224,170,0,67,28,452,344,183,315,
  417,393,478,422,77,128,293,383,104,100,93,313], .c 13, .p 2 [523] [428,254,506,113,310,331,386,
  257,24,114,7,20,165,182,514,418,351,17,106,403,138,516,181,212,29,416,311,164,82,202],
  .p 10 [3,5,5,7] [55,108,128,69,213,448,10,99,374,451,147,172,201,369,33,458,276,455,406,43,57,
  449,3,141,307,312,139,416,402,407], .c 5, .c 7, .p 2 [3,3,59] [268,291,16,415,488,451,460,269,
  355,31,77,214,111,290,22,130,315,268,464,347,314,197,331,500,335,504,421,212,144,434],
  .p 2 [13,41] [264,72,392,378,470,403,273,192,11,245,452,174,388,247,108,18,338,349,136,191,240,
  504,376,399,417,96,308,91,122,252], .p 6 [5,107] [200,360,392,138,29,187,225,466,524,385,426,
  318,417,17,227,190,279,93,427,510,321,121,493,35,423,105,57,185,263,272], .c 5,
  .p 2 [7,7,11] [525,178,344,444,224,372,228,537,11,502,462,97,377,534,416,158,283,237,89,248,304,
  292,61,528,514,399,522,301,45,66], .c 43, .c 7, .c 31, .c 5, .c 11, .c 17, .p 2 [7,79] [359,23,
  368,363,505,541,35,465,546,480,276,522,48,79,293,264,109,152,392,439,98,320,5,368,349,519,89,
  496,93,453], .p 6 [3,5,37] [234,243,217,486,530,162,326,340,36,149,57,461,26,33,281,53,156,43,
  79,291,181,303,56,425,144,449,248,82,340,260], .c 5, .p 2 [13,43] [342,231,538,139,384,314,41,
  169,14,456,465,346,412,526,437,402,267,45,172,463,91,412,72,179,430,319,400,311,131,84],
  .p 2 [3,11,17] [231,299,41,32,56,447,1,7,59,543,151,349,202,489,281,278,148,266,123,384,37,141,
  329,345,366,435,357,542,86,319], .c 29, .p 2 [5,113] [442,124,88,419,131,60,412,461,379,480,177,
  321,21,501,543,382,183,68,81,444,261,49,138,395,129,488,318,101,530,277], .c 5, .p 2 [569] [72,
  515,97,75,567,534,396,437,432,530,370,506,118,198,433,198,364,414,35,118,74,322,553,116,94,197,
  491,199,499,334], .c 7, .c 13, .c 67, .c 5, .p 2 [3,193] [29,436,89,119,77,72,342,295,27,293,18,
  44,11,330,437,551,169,246,121,455,424,224,171,485,348,103,125,133,351,84], .c 19,
  .p 5 [11,53] [211,535,94,52,330,196,137,57,64,28,422,302,220,574,268,42,325,466,491,257,351,454,
  142,520,565,471,88,462,375,146], .c 7, .c 5, .p 2 [19,31] [484,279,441,234,158,10,520,63,573,6,
  315,212,38,33,264,410,429,413,74,148,209,292,445,60,165,527,516,46,399,373], .c 41, .c 11,
  .c 37, .c 5, .c 7, .p 5 [601] [599,451,330,130,524,554,44,377,28,111,14,68,89,209,525,95,113,
  469,485,16,532,143,73,212,481,149,454,70,584,155], .p 2 [3,3,67] [392,139,471,360,548,348,29,
  399,507,393,282,437,125,134,279,100,311,581,538,301,294,543,141,334,331,365,594,55,494,81],
  .c 53, .c 5, .p 6 [3,7,29] [446,171,381,576,175,251,21,601,160,300,212,358,557,150,329,56,250,
  196,98,182,309,483,575,356,428,544,598,229,298,326], .p 6 [13,47] [525,200,551,324,201,77,528,
  557,238,2,145,81,200,112,113,279,121,385,19,347,281,436,513,96,538,573,570,150,543,400], .c 7,
  .c 11, .c 5, .c 17, .c 29, .p 2 [7,89] [398,378,441,570,24,355,258,191,49,153,151,547,407,376,
  203,100,47,377,595,273,77,597,5,31,546,545,137,419,493,257], .c 13, .c 5, .p 2 [17,37] [281,46,
  249,600,305,600,335,557,518,577,386,152,285,16,90,126,269,582,316,211,40,571,258,134,155,237,63,
  255,388,210], .p 2 [631] [336,248,483,255,610,46,216,616,342,476,28,81,341,571,546,487,588,466,
  126,176,306,312,246,132,435,71,570,357,146,261], .c 71, .p 2 [5,127] [30,403,369,501,598,499,
  392,43,322,104,83,560,183,532,98,0,43,523,34,28,555,583,45,511,301,330,188,542,507,627], .c 5,
  .p 2 [3,3,71] [307,397,211,438,603,375,301,508,550,311,32,374,23,488,534,537,346,620,262,270,
  468,194,231,349,290,533,280,575,419,366], .c 7, .p 2 [643] [298,226,374,446,432,546,30,339,433,
  273,128,507,112,270,144,41,155,627,505,113,567,60,275,401,265,58,366,382,498,535],
  .p 7 [3,5,43] [387,307,340,502,527,140,481,383,238,128,317,517,130,403,276,210,366,73,82,3,404,
  109,369,352,447,354,563,104,301,597], .c 5, .p 2 [11,59] [275,264,483,359,608,14,242,416,645,
  521,27,110,534,284,492,74,300,87,458,142,96,349,488,298,517,561,2,172,17,374], .c 13, .c 17,
  .c 7, .c 5, .c 11, .p 2 [661] [82,81,651,548,1,350,212,487,368,406,435,250,596,97,428,560,325,
  307,216,49,53,538,484,271,560,253,189,630,488,37], .c 73, .c 23
]

private lemma certs0_ok : certs0.length = 83 ∧ checkAll certs0 4 = true := by decide
private lemma certs1_ok : certs1.length = 82 ∧ checkAll certs1 87 = true := by decide
private lemma certs2_ok : certs2.length = 82 ∧ checkAll certs2 169 = true := by decide
private lemma certs3_ok : certs3.length = 82 ∧ checkAll certs3 251 = true := by decide

private lemma exists_of_chunk {cs : List CertEntry} {m₀ sz m : ℕ}
    (hok : cs.length = sz ∧ checkAll cs m₀ = true) (hlo : m₀ ≤ m) (hhi : m < m₀ + sz) :
    ∃ e : CertEntry, checkEntry e m = true :=
  ⟨cs[m - m₀]'(by rw [hok.1]; omega), by
    simpa [Nat.add_sub_of_le hlo] using
      checkEntry_of_checkAll cs m₀ (m - m₀) (by rw [hok.1]; omega) hok.2⟩

private lemma checkEntry_exists_of_mem_Icc {m : ℕ} (hlo : 4 ≤ m) (hhi : m ≤ 332) :
    ∃ e : CertEntry, checkEntry e m = true := by
  if h1 : m < 87 then exact exists_of_chunk certs0_ok hlo h1
  else if h2 : m < 169 then exact exists_of_chunk certs1_ok (by omega) h2
  else if h3 : m < 251 then exact exists_of_chunk certs2_ok (by omega) h3
  else exact exists_of_chunk certs3_ok (by omega) (by omega)

/-! ### 4. Main existence theorems for `(6, 6)` Heffter spaces and `6`-cycle systems -/

/-- For every prime `q ≡ 13 [MOD 24]` with `109 < q < 8000`, there exist a primitive root
`g : (ZMod q)ˣ` and a normalized simple `(V, 6, 6)` Heffter difference matrix over `ZMod q`
with `V = standardCyclotomicHalfSet g 6`. -/
theorem exists_simpleHeffterDiffMatrix_six_six_of_prime_mem_Ioo {q : ℕ} [Fact q.Prime]
    (hq_mod : q ≡ 13 [MOD 24]) (hq_gt : 109 < q) (hq_lt : q < 8000) :
    ∃ (g : (ZMod q)ˣ) (B : Matrix (Fin 6) (Fin 6) (ZMod q)),
      (∀ x : (ZMod q)ˣ, x ∈ Subgroup.zpowers g) ∧
      IsNormalizedHeffterDiffMatrix g 6 6 (fun _ ↦ false) B ∧
      IsSimpleHeffterDiffMatrix g 6 6 (fun _ ↦ false) B := by
  let m := q / 24
  have hqm : q = 24 * m + 13 ∧ 5 ≤ m ∧ m ≤ 332 := by rw [Nat.ModEq] at hq_mod; omega
  obtain ⟨hq_eq, hm5, hm_hi⟩ := hqm
  obtain ⟨e, he⟩ := checkEntry_exists_of_mem_Icc (by omega) hm_hi
  have hm_ne4 : (m == 4) = false := beq_false_of_ne (by omega)
  obtain ⟨u, B, hg_gen, hNorm, hSimp⟩ := checkEntry_prime_sound hq_eq hm_hi he
  rw [hm_ne4] at hNorm hSimp
  exact ⟨u, B, hg_gen, hNorm, hSimp⟩

/-- For every prime `q ≡ 13 [MOD 24]` in `[109, 8000]`, there exists a simple
`((q - 1) / 2, 6; 6)` Heffter space over `ZMod q`. -/
theorem exists_simple_heffterSpace_six_six_of_prime_mem_Icc {q : ℕ} (hq_prime : q.Prime)
    (hq_mod : q ≡ 13 [MOD 24]) (hq_lo : 109 ≤ q) (hq_hi : q ≤ 8000) :
    ∃ H : HeffterSpace (ZMod q) ((q - 1) / 2) 6 6, H.IsSimple := by
  have : Fact q.Prime := ⟨hq_prime⟩
  let m := q / 24
  have hqm : q = 24 * m + 13 ∧ 4 ≤ m ∧ m ≤ 332 := by rw [Nat.ModEq] at hq_mod; omega
  obtain ⟨hq_eq, hm_lo, hm_hi⟩ := hqm
  obtain ⟨e, he⟩ := checkEntry_exists_of_mem_Icc hm_lo hm_hi
  obtain ⟨u, B, hg_gen, -, hSimp⟩ := checkEntry_prime_sound hq_eq hm_hi he
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have hmod : Fintype.card (ZMod q) ≡ 2 * 6 + 1 [MOD 4 * 6] := by
    rw [hcard, Nat.ModEq]; omega
  obtain ⟨H, -, -, hH_simp, -⟩ :=
    exists_heffterSpace_of_heffterDiffMatrix hg_gen (by omega : 0 < 6) hmod hSimp.1
  let H' : HeffterSpace (ZMod q) ((q - 1) / 2) 6 6 :=
    { H with card_points := H.card_points.trans (by rw [hcard]) }
  refine ⟨H', ?_⟩
  rw [HeffterSpace.isSimple_iff]
  exact HeffterSpace.isSimple_iff.mp (hH_simp hSimp)

/-- For every prime `q ≡ 13 [MOD 24]` in `[109, 8000]`, the type of `((q - 1) / 2, 6; 6)`
Heffter spaces over `ZMod q` is nonempty. -/
theorem nonempty_heffterSpace_six_six_of_prime_mem_Icc {q : ℕ} (hq_prime : q.Prime)
    (hq_mod : q ≡ 13 [MOD 24]) (hq_lo : 109 ≤ q) (hq_hi : q ≤ 8000) :
    Nonempty (HeffterSpace (ZMod q) ((q - 1) / 2) 6 6) :=
  let ⟨H, _⟩ := exists_simple_heffterSpace_six_six_of_prime_mem_Icc hq_prime hq_mod hq_lo hq_hi
  ⟨H⟩

/-- For every prime `q ≡ 13 [MOD 24]` in `[109, 8000]`, there exist `6` mutually orthogonal
`6`-cycle systems of order `q`. -/
theorem existsMutuallyOrthogonalCycleSystems_six_of_prime_mem_Icc {q : ℕ} (hq_prime : q.Prime)
    (hq_mod : q ≡ 13 [MOD 24]) (hq_lo : 109 ≤ q) (hq_hi : q ≤ 8000) :
    ExistsMutuallyOrthogonalCycleSystems 6 q 6 := by
  obtain ⟨H, hS⟩ :=
    exists_simple_heffterSpace_six_six_of_prime_mem_Icc hq_prime hq_mod hq_lo hq_hi
  have h2v : 2 * ((q - 1) / 2) + 1 = q := by rw [Nat.ModEq] at hq_mod; omega
  exact h2v ▸ hS.existsMutuallyOrthogonalCycleSystems

end Papers.arxiv_2408_12412
end
