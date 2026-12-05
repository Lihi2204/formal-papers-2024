module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kazuki Sato, "Automorphism Group of the Holomorph of a Cyclic Group",
   arXiv:2407.18435 (v1), https://arxiv.org/abs/2407.18435,
   Mathematical Proceedings of the Royal Irish Academy 124A (2024), no. 2, 47-52,
   DOI: 10.1353/mpr.2024.a934189. Original paper copyright (c) 2024 Kazuki Sato, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.GroupTheory.Holomorph.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Preliminaries on Holomorph Centers and Prime-Power Congruences

This module formalizes the preliminary group-theoretic and arithmetic results in Section 2.2 and
Section 2.3 of Kazuki Sato, *Automorphism group of the holomorph of a cyclic group*
(`arXiv:2407.18435v1`), complementing Isaacs's cyclic-quotient extension theorem
(`MulEquiv.existsUnique_extend_of_cyclic_quotient` in
`PaperLib.GroupTheory.Automorphism.CyclicQuotientExtension`, corresponding to Section 2.1,
`\label{Is335}`):

1. **Center of the holomorph of an even-order cyclic group (Section 2.2, `\label{center}`)**:
   - `Holomorph.existsUnique_involution_of_even`: every finite cyclic group $C$ of even order $n$
     possesses a unique involution $z \in C$ (`orderOf z = 2`).
   - `Holomorph.center_eq_pair_of_isCyclic_of_even` and
     `Holomorph.center_multiplicative_zmod_eq_pair_of_even`: for a finite cyclic group $C$ of even
     order $n$ (and concretely for `Multiplicative (ZMod n)` with `0 < n` and `Even n`), the center
     $Z(\mathrm{Hol}(C))$ consists solely of $1$ and the translation `(z, 1)` by the unique
     involution $z \in C$.
2. **Elementary number theory for primitive roots modulo $2 p^e$
   (Section 2.3, `\label{powermodp}`, `\label{elnum}`)**:
   - `Int.modEq_one_pow_prime_pow`: if $k \equiv 1 \pmod p$ for a prime $p$, then
     $k^{p^{e - 1}} \equiv 1 \pmod{p^e}$ for all $e \ge 1$.
   - `ZMod.not_dvd_sub_one_of_orderOf_eq_totient`,
     `ZMod.gcd_sub_one_eq_two_of_orderOf_eq_totient`, and
     `ZMod.geom_sum_modEq_zero_of_orderOf_eq_totient` (bundled in
     `ZMod.primitive_root_two_mul_prime_pow_properties`): for an odd prime $p$, $e > 0$,
     $n = 2 p^e$, and an integer $k$ coprime to $n$ whose residue class in
     $(\mathbb{Z}/n\mathbb{Z})^\times$ has order $\varphi(n) = p^{e - 1}(p - 1)$, one has
     $p \nmid (k - 1)$, $\gcd(n, k - 1) = 2$, and
     $\sum_{i = 0}^{\varphi(n) - 1} k^i \equiv 0 \pmod n$.

## Main declarations

- `Holomorph.existsUnique_involution_of_even`: unique involution in an even-order finite cyclic
  group.
- `Holomorph.center_eq_pair_of_isCyclic_of_even`,
  `Holomorph.center_multiplicative_zmod_eq_pair_of_even`: Section 2.2, Lemma 2.2 (`\label{center}`).
- `Int.modEq_one_pow_prime_pow`: Section 2.3, Lemma 2.3 (`\label{powermodp}`).
- `ZMod.totient_two_mul_prime_pow`: explicit evaluation $\varphi(2 p^e) = p^{e - 1}(p - 1)$.
- `ZMod.not_dvd_sub_one_of_orderOf_eq_totient`: Section 2.3, Lemma 2.4(i) (`\label{elnum}`).
- `ZMod.gcd_sub_one_eq_two_of_orderOf_eq_totient`: Section 2.3, Lemma 2.4(ii) (`\label{elnum}`).
- `ZMod.geom_sum_modEq_zero_of_orderOf_eq_totient`: Section 2.3, Lemma 2.4(iii) (`\label{elnum}`).
- `ZMod.primitive_root_two_mul_prime_pow_properties`: combined statement of Lemma 2.4
  (`\label{elnum}`).

## Source correspondence

- `main.tex` (`arXiv:2407.18435v1`):
  - `\label{center}` (Lemma 2.2): `Holomorph.existsUnique_involution_of_even`,
    `Holomorph.center_eq_pair_of_isCyclic_of_even`,
    `Holomorph.center_multiplicative_zmod_eq_pair_of_even`.
  - `\label{powermodp}` (Lemma 2.3): `Int.modEq_one_pow_prime_pow`.
  - `\label{elnum}` (Lemma 2.4): `ZMod.totient_two_mul_prime_pow`,
    `ZMod.not_dvd_sub_one_of_orderOf_eq_totient`,
    `ZMod.gcd_sub_one_eq_two_of_orderOf_eq_totient`,
    `ZMod.geom_sum_modEq_zero_of_orderOf_eq_totient`,
    `ZMod.primitive_root_two_mul_prime_pow_properties`.
-/

public section

namespace Papers.arxiv_2407_18435

/-! ### Center of the Holomorph of an Even-Order Cyclic Group -/

namespace Holomorph

section EvenCyclicCenter

/-- Every finite cyclic group `C` of even cardinality possesses a unique element of order `2`. -/
theorem existsUnique_involution_of_even {C : Type*} [Group C] [Finite C] [IsCyclic C]
    (heven : Even (Nat.card C)) :
    ∃! z : C, orderOf z = 2 := by
  have hpos : 0 < Nat.card C := Nat.card_pos
  rcases heven with ⟨m, hm⟩
  have hm_pos : 0 < m := by omega
  rcases (isCyclic_iff_exists_orderOf_eq_natCard (α := C)).mp inferInstance with ⟨x, hx⟩
  let z : C := x ^ m
  have hz_ord : orderOf z = 2 := by
    have hgcd : (2 * m).gcd m = m := Nat.gcd_eq_right ⟨2, by ring⟩
    rw [orderOf_pow' x hm_pos.ne', hx, hm, show m + m = 2 * m by omega, hgcd,
      Nat.mul_div_cancel _ hm_pos]
  refine ⟨z, hz_ord, ?_⟩
  intro w hw
  have hmem : w ∈ Subgroup.zpowers x := by
    have htop : Subgroup.zpowers x = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hx]
    rw [htop]
    exact Subgroup.mem_top w
  rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, rfl⟩
  let r : ℕ := (k % ((2 * m : ℕ) : ℤ)).toNat
  have hr_lt : r < 2 * m := by
    have h2m : (0 : ℤ) < ((2 * m : ℕ) : ℤ) := by omega
    have hlt := Int.emod_lt_of_pos k h2m
    have hnn := Int.emod_nonneg k h2m.ne'
    omega
  have hx_eq : x ^ k = x ^ r := by
    have h2m : (0 : ℤ) < ((2 * m : ℕ) : ℤ) := by omega
    have hz_cast : (r : ℤ) = k % ((2 * m : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k h2m.ne')
    have hcard_eq : orderOf x = 2 * m := by omega
    calc
      x ^ k = x ^ (k % (orderOf x : ℤ)) := (zpow_mod_orderOf x k).symm
      _ = x ^ (k % ((2 * m : ℕ) : ℤ)) := by rw [hcard_eq]
      _ = x ^ (r : ℤ) := by rw [← hz_cast]
      _ = x ^ r := zpow_natCast x r
  rw [hx_eq] at hw ⊢
  have hsq : (x ^ r) ^ 2 = 1 := by
    rw [← hw]
    exact pow_orderOf_eq_one (x ^ r)
  rw [← pow_mul] at hsq
  have hdvd : 2 * m ∣ r * 2 := by
    rw [show 2 * m = orderOf x by omega]
    exact orderOf_dvd_of_pow_eq_one hsq
  have hm_dvd : m ∣ r := by
    have hdvd' : m * 2 ∣ r * 2 := by simpa [mul_comm] using hdvd
    exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp hdvd'
  rcases hm_dvd with ⟨q, hqr⟩
  rw [hqr] at hr_lt hw ⊢
  have hq_lt : q < 2 := by nlinarith
  interval_cases q
  · simp at hw
  · simp [z]

/-- Let `C` be a finite cyclic group of even cardinality, and let `z ∈ C` be an element of order
`2` (the unique involution of `C`). Then the center `Z(Hol(C))` of the holomorph `Holomorph C` is
`{1, inl z}`. -/
theorem center_eq_pair_of_isCyclic_of_even {C : Type*} [Group C] [Finite C] [IsCyclic C]
    (heven : Even (Nat.card C)) {z : C} (hz : orderOf z = 2) :
    (Subgroup.center (Holomorph C) : Set (Holomorph C)) = {1, SemidirectProduct.inl z} := by
  have huniq : ∀ {y₁ y₂ : C}, orderOf y₁ = 2 → orderOf y₂ = 2 → y₁ = y₂ :=
    (existsUnique_involution_of_even heven).unique
  let : CommGroup C := IsCyclic.commGroup
  ext w
  simp only [SetLike.mem_coe, _root_.Holomorph.mem_center_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hr, hfix⟩
    have hinv := hfix (MulEquiv.inv C)
    change w.left⁻¹ = w.left at hinv
    have hsq : w.left ^ 2 = 1 := by
      calc
        w.left ^ 2 = w.left * w.left := sq w.left
        _ = w.left⁻¹ * w.left := by nth_rw 1 [← hinv]
        _ = 1 := inv_mul_cancel w.left
    have hdvd : orderOf w.left ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    have hcases : orderOf w.left = 1 ∨ orderOf w.left = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hdvd
    rcases hcases with h1 | h2
    · left
      have hl : w.left = 1 := orderOf_eq_one_iff.mp h1
      exact SemidirectProduct.ext hl hr
    · right
      have hl : w.left = z := huniq h2 hz
      exact SemidirectProduct.ext hl hr
  · rintro (rfl | rfl)
    · exact ⟨rfl, fun β ↦ map_one β⟩
    · refine ⟨rfl, fun β ↦ ?_⟩
      change β z = z
      have hβz : orderOf (β z) = 2 := by
        simpa using (orderOf_injective β.toMonoidHom β.injective z).trans hz
      exact huniq hβz hz

/-- For a nonzero even natural number `n`, the center of `Holomorph (Multiplicative (ZMod n))`
equals `{1, inl (ofAdd (n / 2))}`, where `ofAdd (n / 2)` is the unique involution of
`Multiplicative (ZMod n)`. -/
theorem center_multiplicative_zmod_eq_pair_of_even {n : ℕ} [NeZero n] (heven : Even n) :
    (Subgroup.center (Holomorph (Multiplicative (ZMod n))) :
        Set (Holomorph (Multiplicative (ZMod n)))) =
      {1, SemidirectProduct.inl (Multiplicative.ofAdd ((n / 2 : ℕ) : ZMod n))} := by
  have hn_pos : 0 < n := NeZero.pos n
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    simp [Nat.card_eq_fintype_card]
  have hevenC : Even (Nat.card (Multiplicative (ZMod n))) := by
    rwa [hcard]
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
  have hm_pos : 0 < n / 2 := Nat.div_pos (Nat.le_of_dvd hn_pos h2dvd) (by decide)
  have hz_ne : Multiplicative.ofAdd ((n / 2 : ℕ) : ZMod n) ≠ 1 := by
    intro h
    have h0 : ((n / 2 : ℕ) : ZMod n) = 0 := Multiplicative.ofAdd.injective h
    have hdvd : n ∣ n / 2 := (ZMod.natCast_eq_zero_iff (n / 2) n).mp h0
    have hle : n ≤ n / 2 := Nat.le_of_dvd hm_pos hdvd
    omega
  have hz_sq : (Multiplicative.ofAdd ((n / 2 : ℕ) : ZMod n)) ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    have hmul : 2 * (n / 2) = n := Nat.mul_div_cancel' h2dvd
    change (2 : ℕ) • ((n / 2 : ℕ) : ZMod n) = 0
    have hcast : (2 : ℕ) • ((n / 2 : ℕ) : ZMod n) = ((2 * (n / 2) : ℕ) : ZMod n) := by
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast, hmul, ZMod.natCast_self]
  have hz_ord : orderOf (Multiplicative.ofAdd ((n / 2 : ℕ) : ZMod n)) = 2 :=
    orderOf_eq_prime hz_sq hz_ne
  exact center_eq_pair_of_isCyclic_of_even hevenC hz_ord

end EvenCyclicCenter

end Holomorph

/-! ### Elementary Number Theory for Primitive Roots Modulo `2 p^e` -/

section ElementaryNumberTheory

private lemma modEq_one_pow_prime_pow_succ {k : ℤ} {p : ℕ} (hp : p.Prime)
    (hk : k ≡ 1 [ZMOD (p : ℤ)]) (m : ℕ) :
    k ^ (p ^ m) ≡ 1 [ZMOD ((p : ℤ) ^ (m + 1))] := by
  induction m with
  | zero => simpa using hk
  | succ m ih =>
    have hdvd : ((p : ℤ) ^ (m + 1)) ∣ k ^ (p ^ m) - 1 := Int.modEq_iff_dvd.mp ih.symm
    rcases hdvd with ⟨r, hr⟩
    have hkp : k ^ (p ^ m) = 1 + r * (p : ℤ) ^ (m + 1) := by linarith
    have hstep : k ^ (p ^ (m + 1)) = (1 + r * (p : ℤ) ^ (m + 1)) ^ p := by
      rw [pow_succ, pow_mul, hkp]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, hstep]
    have hexpand : (1 + r * (p : ℤ) ^ (m + 1)) ^ p - 1 =
        ∑ i ∈ Finset.Ico 1 (p + 1),
          (r * (p : ℤ) ^ (m + 1)) ^ i * (p.choose i : ℤ) := by
      have hbinom := add_pow (r * (p : ℤ) ^ (m + 1)) 1 p
      have hsplit : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [add_comm 1 _, hbinom, hsplit, Finset.sum_insert (by simp)]
      simp
    rw [hexpand]
    refine Finset.dvd_sum fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi.2) with h_eq | hlt
    · rw [h_eq, Nat.choose_self, Nat.cast_one, mul_one, mul_pow, ← pow_mul]
      refine dvd_mul_of_dvd_right ?_ (r ^ p)
      refine pow_dvd_pow (p : ℤ) ?_
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    · have hi_ne : i ≠ 0 := by omega
      have hp_dvd : (p : ℤ) ∣ (p.choose i : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self hi_ne hlt)
      have hpow_dvd : (p : ℤ) ^ (m + 1) ∣ (r * (p : ℤ) ^ (m + 1)) ^ i := by
        rw [mul_pow, ← pow_mul]
        refine dvd_mul_of_dvd_right ?_ (r ^ i)
        exact pow_dvd_pow (p : ℤ) (Nat.le_mul_of_pos_right (m + 1) hi.1)
      have hprod := mul_dvd_mul hpow_dvd hp_dvd
      rwa [← pow_succ] at hprod

/-- Let `k` be an integer and `p` a prime. If `k ≡ 1 [ZMOD p]`, then
`k ^ (p ^ (e - 1)) ≡ 1 [ZMOD (p ^ e)]` for every integer `e ≥ 1`. -/
theorem Int.modEq_one_pow_prime_pow {k : ℤ} {p : ℕ} (hp : p.Prime)
    (hk : k ≡ 1 [ZMOD (p : ℤ)]) {e : ℕ} (he : 1 ≤ e) :
    k ^ (p ^ (e - 1)) ≡ 1 [ZMOD ((p : ℤ) ^ e)] := by
  have h := modEq_one_pow_prime_pow_succ hp hk (e - 1)
  rwa [Nat.sub_add_cancel he] at h

namespace ZMod

/-- Euler's totient of `2 * p ^ e` for an odd prime `p` and `e > 0` equals `p ^ (e - 1) * (p - 1)`.
-/
theorem totient_two_mul_prime_pow {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 0 < e) :
    (2 * p ^ e).totient = p ^ (e - 1) * (p - 1) := by
  have hcop : Nat.Coprime 2 (p ^ e) := (Nat.coprime_two_left.mpr hodd).pow_right e
  rw [Nat.totient_mul hcop, Nat.totient_two, one_mul, Nat.totient_prime_pow hp he]

private lemma odd_of_isCoprime_two_mul {m : ℕ} {k : ℤ} (hk : IsCoprime k ((2 * m : ℕ) : ℤ)) :
    Odd k := by
  by_contra hk_not_odd
  have h2k : (2 : ℤ) ∣ k := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hk_not_odd)
  have h2n : (2 : ℤ) ∣ ((2 * m : ℕ) : ℤ) := ⟨(m : ℤ), by push_cast; ring⟩
  have h2u : IsUnit (2 : ℤ) := hk.isUnit_of_dvd' h2k h2n
  rcases Int.isUnit_eq_one_or h2u with h | h <;> omega

/-- Let `p` be an odd prime, `e > 0`, and `k` an integer coprime to `2 * p ^ e` whose residue class
in `(ZMod (2 * p ^ e))ˣ` has multiplicative order `(2 * p ^ e).totient`. Then `p` does not divide
`k - 1`. -/
theorem not_dvd_sub_one_of_orderOf_eq_totient {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 0 < e) {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hord : orderOf (ZMod.unitOfIsCoprime k hk) = (2 * p ^ e).totient) :
    ¬ ((p : ℤ) ∣ k - 1) := by
  intro hdvd
  have hmod_p : k ≡ 1 [ZMOD (p : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg, add_comm] using hdvd.neg_right)
  have hmod_pe : k ^ (p ^ (e - 1)) ≡ 1 [ZMOD ((p : ℤ) ^ e)] :=
    Int.modEq_one_pow_prime_pow hp hmod_p he
  have hk_odd : Odd k := odd_of_isCoprime_two_mul hk
  have hmod_two : k ^ (p ^ (e - 1)) ≡ 1 [ZMOD (2 : ℤ)] := by
    have hpow_odd : Odd (k ^ (p ^ (e - 1))) := hk_odd.pow
    rcases hpow_odd with ⟨q, hq⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-q, by linarith⟩
  have hcop_2_pe : IsCoprime (2 : ℤ) ((p : ℤ) ^ e) := by
    exact_mod_cast (Nat.coprime_two_left.mpr hodd).pow_right e
  have hdvd_2 : (2 : ℤ) ∣ k ^ (p ^ (e - 1)) - 1 :=
    Int.modEq_iff_dvd.mp hmod_two.symm
  have hdvd_pe : ((p : ℤ) ^ e) ∣ k ^ (p ^ (e - 1)) - 1 :=
    Int.modEq_iff_dvd.mp hmod_pe.symm
  have hdvd_n : ((2 * p ^ e : ℕ) : ℤ) ∣ k ^ (p ^ (e - 1)) - 1 := by
    have hprod := hcop_2_pe.mul_dvd hdvd_2 hdvd_pe
    simpa [Nat.cast_mul, Nat.cast_pow] using hprod
  have hu_pow : ZMod.unitOfIsCoprime k hk ^ (p ^ (e - 1)) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, Units.val_one, ← Int.cast_pow,
      ← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd_n
  have hord_dvd : orderOf (ZMod.unitOfIsCoprime k hk) ∣ p ^ (e - 1) :=
    orderOf_dvd_of_pow_eq_one hu_pow
  rw [hord, totient_two_mul_prime_pow hp hodd he] at hord_dvd
  have hle : p ^ (e - 1) * (p - 1) ≤ p ^ (e - 1) :=
    Nat.le_of_dvd (pow_pos hp.pos _) hord_dvd
  have hp3 : 2 ≤ p - 1 := by
    have hp2 := hp.two_le
    rcases hodd with ⟨m, rfl⟩
    omega
  have hpow_pos : 0 < p ^ (e - 1) := pow_pos hp.pos _
  have hgt : p ^ (e - 1) * 2 ≤ p ^ (e - 1) * (p - 1) :=
    Nat.mul_le_mul_left (p ^ (e - 1)) hp3
  omega

/-- Let `p` be an odd prime, `e > 0`, and `k` an integer coprime to `2 * p ^ e` whose residue class
in `(ZMod (2 * p ^ e))ˣ` has multiplicative order `(2 * p ^ e).totient`. Then
`Int.gcd (2 * p ^ e) (k - 1) = 2`. -/
theorem gcd_sub_one_eq_two_of_orderOf_eq_totient {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 0 < e) {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hord : orderOf (ZMod.unitOfIsCoprime k hk) = (2 * p ^ e).totient) :
    Int.gcd ((2 * p ^ e : ℕ) : ℤ) (k - 1) = 2 := by
  have hnot_p : ¬ ((p : ℤ) ∣ k - 1) :=
    not_dvd_sub_one_of_orderOf_eq_totient hp hodd he hk hord
  have hk_odd : Odd k := odd_of_isCoprime_two_mul hk
  have h2_km1 : (2 : ℤ) ∣ k - 1 := by
    rcases hk_odd with ⟨q, rfl⟩
    exact ⟨q, by ring⟩
  have h2_n : (2 : ℤ) ∣ ((2 * p ^ e : ℕ) : ℤ) := ⟨(p : ℤ) ^ e, by push_cast; ring⟩
  have h2_dvd_gcd : 2 ∣ Int.gcd ((2 * p ^ e : ℕ) : ℤ) (k - 1) :=
    Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h2_n h2_km1)
  have hgcd_dvd_n : Int.gcd ((2 * p ^ e : ℕ) : ℤ) (k - 1) ∣ 2 * p ^ e := by
    have hd := Int.gcd_dvd_left ((2 * p ^ e : ℕ) : ℤ) (k - 1)
    exact Int.natCast_dvd_natCast.mp hd
  have hcop_gcd_pe : Nat.Coprime (Int.gcd ((2 * p ^ e : ℕ) : ℤ) (k - 1)) (p ^ e) := by
    refine Nat.Coprime.pow_right e ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hp_dvd
    apply hnot_p
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd)
      (Int.gcd_dvd_right ((2 * p ^ e : ℕ) : ℤ) (k - 1))
  have hgcd_dvd_2 : Int.gcd ((2 * p ^ e : ℕ) : ℤ) (k - 1) ∣ 2 :=
    hcop_gcd_pe.dvd_of_dvd_mul_right hgcd_dvd_n
  exact Nat.dvd_antisymm hgcd_dvd_2 h2_dvd_gcd

/-- Let `p` be an odd prime, `e > 0`, and `k` an integer coprime to `2 * p ^ e` whose residue class
in `(ZMod (2 * p ^ e))ˣ` has multiplicative order `(2 * p ^ e).totient`. Then the geometric sum
`∑ i ∈ Finset.range (2 * p ^ e).totient, k ^ i` is congruent to `0` modulo `2 * p ^ e`. -/
theorem geom_sum_modEq_zero_of_orderOf_eq_totient {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 0 < e) {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hord : orderOf (ZMod.unitOfIsCoprime k hk) = (2 * p ^ e).totient) :
    (∑ i ∈ Finset.range (2 * p ^ e).totient, k ^ i) ≡ 0 [ZMOD ((2 * p ^ e : ℕ) : ℤ)] := by
  have hphi_even : 2 ∣ (2 * p ^ e).totient := by
    rw [totient_two_mul_prime_pow hp hodd he]
    rcases hodd with ⟨m, rfl⟩
    refine dvd_mul_of_dvd_right ⟨m, ?_⟩ _
    omega
  rcases hphi_even with ⟨t, ht⟩
  have hk_odd : Odd k := odd_of_isCoprime_two_mul hk
  have hdvd_two : (2 : ℤ) ∣ ∑ i ∈ Finset.range (2 * p ^ e).totient, k ^ i := by
    have hterm : ∀ i ∈ Finset.range (2 * p ^ e).totient, k ^ i % 2 = 1 := by
      intro i _
      rcases hk_odd.pow (n := i) with ⟨q, hq⟩
      omega
    have hmod : (∑ i ∈ Finset.range (2 * p ^ e).totient, k ^ i) % 2 = 0 := by
      rw [Finset.sum_int_mod, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
        nsmul_one, ht]
      push_cast
      omega
    exact Int.dvd_of_emod_eq_zero hmod
  have hu_phi : ZMod.unitOfIsCoprime k hk ^ (2 * p ^ e).totient = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  have hn_dvd_pow : ((2 * p ^ e : ℕ) : ℤ) ∣ k ^ (2 * p ^ e).totient - 1 := by
    have hval : ((ZMod.unitOfIsCoprime k hk ^ (2 * p ^ e).totient : (ZMod (2 * p ^ e))ˣ) :
        ZMod (2 * p ^ e)) = 1 := by rw [hu_phi, Units.val_one]
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, ← Int.cast_pow, ← sub_eq_zero,
      ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hval
    exact hval
  have hpe_dvd_pow : ((p : ℤ) ^ e) ∣ k ^ (2 * p ^ e).totient - 1 := by
    refine dvd_trans ⟨2, ?_⟩ hn_dvd_pow
    push_cast
    ring
  have hgeom : (∑ i ∈ Finset.range (2 * p ^ e).totient, k ^ i) * (k - 1) =
      k ^ (2 * p ^ e).totient - 1 := geom_sum_mul k (2 * p ^ e).totient
  rw [← hgeom] at hpe_dvd_pow
  have hnot_p : ¬ ((p : ℤ) ∣ k - 1) :=
    not_dvd_sub_one_of_orderOf_eq_totient hp hodd he hk hord
  have hcop_pe_km1 : IsCoprime ((p : ℤ) ^ e) (k - 1) := by
    refine IsCoprime.pow_left ?_
    have hp_cop : Nat.Coprime p (Int.natAbs (k - 1)) := by
      rw [hp.coprime_iff_not_dvd]
      intro hd
      exact hnot_p (Int.natCast_dvd.mpr hd)
    exact Int.isCoprime_iff_gcd_eq_one.mpr hp_cop
  have hdvd_pe : ((p : ℤ) ^ e) ∣ ∑ i ∈ Finset.range (2 * p ^ e).totient, k ^ i :=
    hcop_pe_km1.dvd_of_dvd_mul_right hpe_dvd_pow
  have hcop_2_pe : IsCoprime (2 : ℤ) ((p : ℤ) ^ e) := by
    exact_mod_cast (Nat.coprime_two_left.mpr hodd).pow_right e
  have hdvd_n : ((2 * p ^ e : ℕ) : ℤ) ∣ ∑ i ∈ Finset.range (2 * p ^ e).totient, k ^ i := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hcop_2_pe.mul_dvd hdvd_two hdvd_pe
  exact Int.modEq_zero_iff_dvd.mpr hdvd_n

/-- Let `p` be an odd prime, `e > 0`, and `k` an integer coprime to `2 * p ^ e` whose residue class
in `(ZMod (2 * p ^ e))ˣ` has multiplicative order `(2 * p ^ e).totient`. Then `p ∤ (k - 1)`,
`Int.gcd (2 * p ^ e) (k - 1) = 2`, and `∑ i ∈ Finset.range (2 * p ^ e).totient, k ^ i` is
congruent to `0` modulo `2 * p ^ e`. -/
theorem primitive_root_two_mul_prime_pow_properties {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 0 < e) {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hord : orderOf (ZMod.unitOfIsCoprime k hk) = (2 * p ^ e).totient) :
    ¬ ((p : ℤ) ∣ k - 1) ∧
      Int.gcd ((2 * p ^ e : ℕ) : ℤ) (k - 1) = 2 ∧
      (∑ i ∈ Finset.range (2 * p ^ e).totient, k ^ i) ≡ 0 [ZMOD ((2 * p ^ e : ℕ) : ℤ)] :=
  ⟨not_dvd_sub_one_of_orderOf_eq_totient hp hodd he hk hord,
    gcd_sub_one_eq_two_of_orderOf_eq_totient hp hodd he hk hord,
    geom_sum_modEq_zero_of_orderOf_eq_totient hp hodd he hk hord⟩

end ZMod

end ElementaryNumberTheory

end Papers.arxiv_2407_18435
