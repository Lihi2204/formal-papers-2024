module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Classification of Odd-Prime Finite $p$-Groups with a Cyclic Maximal Subgroup

This module formalizes Suzuki's classification of non-abelian finite $p$-groups containing a
cyclic maximal subgroup for an odd prime $p$, supporting Section 4.4 of Toshiyuki Abe's preprint
(`arXiv:2408.16242v1`, lines 1809–1813): every finite non-abelian $p$-group $G$ (for odd prime
$p$) possessing a cyclic subgroup $A \le G$ of index $p$ (equivalently, a maximal proper cyclic
subgroup `IsCoatom A`) has order $p^n$ with $n \ge 3$ and is isomorphic to the modular
maximal-cyclic $p$-group `ModularMaximalCyclicGroup p (n - 3)`.

The proof is completely elementary under standard Lean axioms:

1. Any non-abelian group of order $p^n$ ($p$ prime) satisfies $n \ge 3$.
2. For an odd prime $p$ and $m \ge 2$, every solution $u \in \mathbb{Z}/p^m\mathbb{Z}$ to
   $u^p = 1$ has the form $u = 1 + t p^{m-1}$ for some $0 \le t < p$.
3. Normalizing a coset generator $b \notin A$ by an appropriate power and multiplying by a
   suitable power of the generator $a$ of $A$ yields $b a b^{-1} = a^{1 + p^{n-2}}$ and $b^p = 1$.
4. The universal homomorphism `ModularMaximalCyclicGroup p (n - 3) →* G` is surjective and hence
   bijective by comparing finite cardinalities.

## Main declarations

* `Papers.«arxiv-2408.16242».nonempty_mulEquiv_modularMaximalCyclicGroup_of_odd_prime`:
  index-$p$ form of the odd-prime classification giving $3 \le n$ and
  `Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))`.
* `Papers.«arxiv-2408.16242».exists_mulEquiv_modularMaximalCyclicGroup_of_odd_prime_isCoatom`:
  coatom (`IsCoatom A`) form for a finite non-abelian $p$-group ($p$ an odd prime).

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  * Section 4.4, Remark 4.6.1 (lines 1809–1813), citing Suzuki's classification of non-abelian
    $p$-groups with a cyclic maximal subgroup for odd prime $p$:
    `nonempty_mulEquiv_modularMaximalCyclicGroup_of_odd_prime`,
    `exists_mulEquiv_modularMaximalCyclicGroup_of_odd_prime_isCoatom`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_16242

/-! ### 1. Number-Theoretic Lemma for Odd Primes -/

section ZModSolutions

private lemma one_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0)
    (j : ℕ) : (1 + x) ^ j = 1 + (j : R) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * x ^ 2 := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx, mul_zero, add_zero]

private lemma prime_pow_pred_sq_eq_zero {p k : ℕ} :
    ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 = 0 := by
  rw [← pow_mul]
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega))

private lemma odd_prime_pow_eq_one_zmod {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 2 ≤ m)
    {u : ZMod (p ^ m)} (hu : u ^ p = 1) :
    ∃ t : ℕ, t < p ∧ u = 1 + (t : ZMod (p ^ m)) * (p : ZMod (p ^ m)) ^ (m - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  let a : ℕ := u.val
  have ha_cast : (a : ZMod (p ^ m)) = u := ZMod.natCast_zmod_val u
  have ha_lt : a < p ^ m := u.val_lt
  have hπ_one : (a : ZMod p) = 1 := by
    let π : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
    have hπu : π u = 1 := by
      have hpow : (π u) ^ p = 1 := by rw [← map_pow, hu, map_one]
      rwa [ZMod.pow_card] at hpow
    simpa only [π, ← ha_cast, map_natCast] using hπu
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, Nat.cast_zero] at hπ_one
    exact zero_ne_one hπ_one
  have hp_dvd : p ∣ a - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha_pos, Nat.cast_one, hπ_one, sub_self]
  have hpow_dvd : p ^ m ∣ a ^ p - 1 := by
    have h1le : 1 ≤ a ^ p := Nat.one_le_pow p a ha_pos
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, ha_cast, hu,
      sub_self]
  have hdvd_ind : ∀ r : ℕ, 1 ≤ r → r ≤ m - 1 → p ^ r ∣ a - 1 := by
    intro r hr
    refine Nat.le_induction ?_ ?_ r hr
    · intro _; simpa only [pow_one] using hp_dvd
    · intro r hr1 ih hr_le
      have hrm : r + 2 ≤ m := by omega
      obtain ⟨c, hc⟩ := ih (by omega)
      have ha_eq : a = c * p ^ r + 1 := by
        rw [mul_comm] at hc
        have : a = a - 1 + 1 := (Nat.sub_add_cancel ha_pos).symm
        omega
      have hpm_dvd : p ^ (r + 2) ∣ a ^ p - 1 :=
        dvd_trans (Nat.pow_dvd_pow p hrm) hpow_dvd
      have hbinom :
          a ^ p = (∑ j ∈ Finset.range (p - 1), (c * p ^ r) ^ (j + 2) * p.choose (j + 2)) +
            c * p ^ (r + 1) + 1 := by
        rw [ha_eq, add_pow]
        simp only [one_pow, mul_one, Nat.cast_id]
        rw [Finset.sum_range_succ',
          show Finset.range p = Finset.range ((p - 1) + 1) by congr 1; omega,
          Finset.sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right,
          Nat.zero_add]
        have h1 : c * p ^ r * p = c * p ^ (r + 1) := by rw [pow_succ]; ring
        rw [h1]
      have hsum_dvd :
          p ^ (r + 2) ∣ ∑ j ∈ Finset.range (p - 1), (c * p ^ r) ^ (j + 2) * p.choose (j + 2) := by
        refine Finset.dvd_sum fun j _ ↦ ?_
        rw [mul_pow, ← pow_mul]
        rcases eq_or_ne j 0 with rfl | hj
        · have hp_choose : p ∣ p.choose 2 :=
            hp.dvd_choose_self (by decide : 2 ≠ 0) (by omega : 2 < p)
          have hpow2 : p ^ (r + 2) ∣ p ^ (r * 2) * p := by
            rw [← pow_succ]
            exact Nat.pow_dvd_pow p (by omega)
          have hmul : p ^ (r * 2) * p ∣ c ^ 2 * p ^ (r * 2) * p.choose 2 := by
            obtain ⟨q, hq⟩ := hp_choose
            refine ⟨c ^ 2 * q, ?_⟩
            rw [hq]
            ring
          exact dvd_trans hpow2 hmul
        · have hle : r + 2 ≤ r * (j + 2) := by
            have h3 : r * 3 ≤ r * (j + 2) := Nat.mul_le_mul_left r (by omega)
            omega
          have hpowj : p ^ (r + 2) ∣ p ^ (r * (j + 2)) := Nat.pow_dvd_pow p hle
          exact dvd_trans hpowj (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      have hap_sub :
          a ^ p - 1 = (∑ j ∈ Finset.range (p - 1), (c * p ^ r) ^ (j + 2) * p.choose (j + 2)) +
            c * p ^ (r + 1) := by
        rw [hbinom, Nat.add_sub_cancel]
      rw [hap_sub] at hpm_dvd
      have hc_dvd : p ^ (r + 2) ∣ c * p ^ (r + 1) := (Nat.dvd_add_right hsum_dvd).mp hpm_dvd
      have hp_dvd_c : p ∣ c := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ'] at hc_dvd
        exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)).mp hc_dvd
      obtain ⟨c', rfl⟩ := hp_dvd_c
      refine ⟨c', ?_⟩
      rw [hc, pow_succ]
      ring
  obtain ⟨t, ht⟩ := hdvd_ind (m - 1) (by omega) le_rfl
  have ha_eq : a = 1 + t * p ^ (m - 1) := by
    rw [mul_comm] at ht
    have : a = a - 1 + 1 := (Nat.sub_add_cancel ha_pos).symm
    omega
  have ht_lt : t < p := by
    have hpm : p ^ m = p * p ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hmul_lt : t * p ^ (m - 1) < p * p ^ (m - 1) := by omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  refine ⟨t, ht_lt, ?_⟩
  rw [← ha_cast, ha_eq]
  push_cast
  rfl

end ZModSolutions

/-! ### 2. Group-Theoretic Helpers -/

section GroupHelpers

private lemma three_le_of_card_prime_pow_not_isMulCommutative
    {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) (hnc : ¬ IsMulCommutative G) : 3 ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hlt
  have hle : n ≤ 2 := by omega
  interval_cases n
  · rw [pow_zero] at hcard
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact hnc ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  · rw [pow_one] at hcard
    have hcyc : IsCyclic G := isCyclic_of_prime_card hcard
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    refine hnc ⟨⟨fun x y ↦ ?_⟩⟩
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    rw [← zpow_add, add_comm, zpow_add]
  · exact hnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard)

private lemma isMulCommutative_of_closure_pair_eq_top {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hcomm : a * b = b * a) :
    IsMulCommutative G := by
  have hcent_a : a ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({a} : Set G) := by
      have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer ({a} : Set G) := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by
            rw [Set.mem_singleton_iff.mp hy]
        · exact Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by
            rw [Set.mem_singleton_iff.mp hy, hcomm]
      exact hle (hgen.symm ▸ Subgroup.mem_top g)
    exact (Subgroup.mem_centralizer_iff.mp hg a rfl).symm
  have hcent_b : b ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({b} : Set G) := by
      have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer ({b} : Set G) := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by
            rw [Set.mem_singleton_iff.mp hy, hcomm.symm]
        · exact Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by
            rw [Set.mem_singleton_iff.mp hy]
      exact hle (hgen.symm ▸ Subgroup.mem_top g)
    exact (Subgroup.mem_centralizer_iff.mp hg b rfl).symm
  have hcenter_top : Subgroup.center G = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hcent_a
    · exact hcent_b
  exact ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (hcenter_top.symm ▸ Subgroup.mem_top y) x⟩⟩

private lemma conj_pow_eq_zpow {G : Type*} [Group G] {a b : G} {r : ℤ}
    (hconj : b * a * b⁻¹ = a ^ r) (j : ℕ) : b ^ j * a * (b ^ j)⁻¹ = a ^ (r ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc b ^ (j + 1) * a * (b ^ (j + 1))⁻¹
        = b * (b ^ j * a * (b ^ j)⁻¹) * b⁻¹ := by rw [pow_succ']; group
      _ = b * a ^ (r ^ j) * b⁻¹ := by rw [ih]
      _ = (b * a * b⁻¹) ^ (r ^ j) := by
            simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj b) a (r ^ j)
      _ = (a ^ r) ^ (r ^ j) := by rw [hconj]
      _ = a ^ (r ^ (j + 1)) := by rw [← zpow_mul, ← pow_succ']

private lemma zpow_mul_pow_eq_of_conj_one_add {G : Type*} [Group G] {p k : ℕ}
    {a b : G} (hord : orderOf a = p ^ (k + 2))
    (hconj : b * a * b⁻¹ = a ^ ((1 + p ^ (k + 1) : ℕ) : ℤ)) (e : ℤ) (r : ℕ) :
    (a ^ e * b) ^ r =
      a ^ (e * ((r : ℤ) + (r.choose 2 : ℕ) * (p ^ (k + 1) : ℕ))) * b ^ r := by
  have hsq0 := prime_pow_pred_sq_eq_zero (p := p) (k := k)
  induction r with
  | zero => simp
  | succ r ih =>
    have hconj_r : b ^ r * a * (b ^ r)⁻¹ = a ^ ((1 : ℤ) + (r : ℤ) * (p ^ (k + 1) : ℕ)) := by
      rw [conj_pow_eq_zpow hconj r, zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff]
      push_cast
      exact one_add_pow_of_sq_eq_zero hsq0 r
    have hconj_e :
        b ^ r * a ^ e * (b ^ r)⁻¹ = a ^ (e * ((1 : ℤ) + (r : ℤ) * (p ^ (k + 1) : ℕ))) := by
      have h := map_zpow (MulAut.conj (b ^ r)) a e
      simp only [MulAut.conj_apply, hconj_r, ← zpow_mul] at h
      rw [h, mul_comm]
    calc (a ^ e * b) ^ (r + 1)
        = (a ^ e * b) ^ r * (a ^ e * b) := pow_succ _ _
      _ = a ^ (e * ((r : ℤ) + (r.choose 2 : ℕ) * (p ^ (k + 1) : ℕ))) * b ^ r * (a ^ e * b) := by
            rw [ih]
      _ = a ^ (e * ((r : ℤ) + (r.choose 2 : ℕ) * (p ^ (k + 1) : ℕ))) *
            (b ^ r * a ^ e * (b ^ r)⁻¹) * (b ^ r * b) := by group
      _ = a ^ (e * ((r : ℤ) + (r.choose 2 : ℕ) * (p ^ (k + 1) : ℕ))) *
            a ^ (e * ((1 : ℤ) + (r : ℤ) * (p ^ (k + 1) : ℕ))) * b ^ (r + 1) := by
            rw [hconj_e, ← pow_succ]
      _ = a ^ (e * (((r + 1 : ℕ) : ℤ) + ((r + 1).choose 2 : ℕ) * (p ^ (k + 1) : ℕ))) *
            b ^ (r + 1) := by
            rw [← zpow_add]
            congr 2
            rw [Nat.choose_succ_succ r 1, Nat.choose_one_right]
            push_cast
            ring

end GroupHelpers

/-! ### 3. Universal Homomorphism out of `ModularMaximalCyclicGroup p k` -/

section UniversalHom

private def zmodPowerHom {G : Type*} [Group G] {m : ℕ} {x : G} (hx : x ^ m = 1) :
    Multiplicative (ZMod m) →* G :=
  (ZMod.lift m ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
    simpa using congrArg Additive.ofMul hx⟩).toMultiplicativeLeft

private lemma zmodPowerHom_ofAdd_intCast {G : Type*} [Group G] {m : ℕ} {x : G} (hx : x ^ m = 1)
    (z : ℤ) : zmodPowerHom hx (Multiplicative.ofAdd (z : ZMod m)) = x ^ z := by
  let q : {f : ℤ →+ Additive G // f (m : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by simpa using congrArg Additive.ofMul hx⟩
  simpa only [zmodPowerHom, q, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
    congrArg Additive.toMul (ZMod.lift_coe m q z)

private lemma zmodPowerHom_ofAdd_one {G : Type*} [Group G] {m : ℕ} {x : G} (hx : x ^ m = 1) :
    zmodPowerHom hx (Multiplicative.ofAdd 1) = x := by
  simpa only [Int.cast_one, zpow_one] using zmodPowerHom_ofAdd_intCast hx 1

private def liftModularHom {G : Type*} [Group G] {p k : ℕ} (hp : p ≠ 0) {a b : G}
    (ha : a ^ (p ^ (k + 2)) = 1) (hb : b ^ p = 1)
    (hconj : b * a * b⁻¹ = a ^ ((1 + p ^ (k + 1) : ℕ) : ℤ)) :
    ModularMaximalCyclicGroup p k →* G :=
  SemidirectProduct.lift (zmodPowerHom ha) (zmodPowerHom hb) fun y ↦ by
    have : NeZero p := ⟨hp⟩
    refine MonoidHom.ext fun x ↦ ?_
    change zmodPowerHom ha
        (SplitMetacyclicGroup.action (p ^ (k + 2)) p
          (ModularMaximalCyclicGroup.scaleUnit p k) (ModularMaximalCyclicGroup.scaleUnit_pow p k)
          y x) =
      zmodPowerHom hb y * zmodPowerHom ha x * (zmodPowerHom hb y)⁻¹
    let j : ℕ := (Multiplicative.toAdd y).val
    have hy : y = Multiplicative.ofAdd (((j : ℤ) : ZMod p)) := by
      apply Multiplicative.toAdd.injective
      simp [j]
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    have hx : x = Multiplicative.ofAdd (z : ZMod (p ^ (k + 2))) := by
      rw [hz, ofAdd_toAdd]
    rw [hy, hx, SplitMetacyclicGroup.action_ofAdd_intCast, zmodPowerHom_ofAdd_intCast hb,
      zmodPowerHom_ofAdd_intCast ha, zpow_natCast, zpow_natCast]
    have hval :
        (((ModularMaximalCyclicGroup.scaleUnit p k ^ j :
          (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) * (z : ZMod (p ^ (k + 2)))) =
          (((((1 + p ^ (k + 1) : ℕ) : ℤ) ^ j * z : ℤ)) : ZMod (p ^ (k + 2))) := by
      rw [ModularMaximalCyclicGroup.val_scaleUnit_pow]
      push_cast
      rw [one_add_pow_of_sq_eq_zero prime_pow_pred_sq_eq_zero j]
    rw [hval, zmodPowerHom_ofAdd_intCast ha]
    have hbj := conj_pow_eq_zpow hconj j
    have hmap := map_zpow (MulAut.conj (b ^ j)) a z
    simp only [MulAut.conj_apply, hbj, ← zpow_mul] at hmap
    exact hmap.symm

private lemma liftModularHom_a {G : Type*} [Group G] {p k : ℕ} (hp : p ≠ 0) {a b : G}
    (ha : a ^ (p ^ (k + 2)) = 1) (hb : b ^ p = 1)
    (hconj : b * a * b⁻¹ = a ^ ((1 + p ^ (k + 1) : ℕ) : ℤ)) :
    liftModularHom hp ha hb hconj (SplitMetacyclicGroup.a _ _ _ _) = a := by
  rw [liftModularHom, SplitMetacyclicGroup.a_def, SemidirectProduct.lift_inl,
    zmodPowerHom_ofAdd_one]

private lemma liftModularHom_s {G : Type*} [Group G] {p k : ℕ} (hp : p ≠ 0) {a b : G}
    (ha : a ^ (p ^ (k + 2)) = 1) (hb : b ^ p = 1)
    (hconj : b * a * b⁻¹ = a ^ ((1 + p ^ (k + 1) : ℕ) : ℤ)) :
    liftModularHom hp ha hb hconj (SplitMetacyclicGroup.s _ _ _ _) = b := by
  rw [liftModularHom, SplitMetacyclicGroup.s_def, SemidirectProduct.lift_inr,
    zmodPowerHom_ofAdd_one]

private lemma liftModularHom_surjective {G : Type*} [Group G] {p k : ℕ} (hp : p ≠ 0) {a b : G}
    (ha : a ^ (p ^ (k + 2)) = 1) (hb : b ^ p = 1)
    (hconj : b * a * b⁻¹ = a ^ ((1 + p ^ (k + 1) : ℕ) : ℤ))
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    Function.Surjective (liftModularHom hp ha hb hconj) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact ⟨SplitMetacyclicGroup.a _ _ _ _, liftModularHom_a hp ha hb hconj⟩
  · exact ⟨SplitMetacyclicGroup.s _ _ _ _, liftModularHom_s hp ha hb hconj⟩

end UniversalHom

/-! ### 4. Classification of Odd-Prime $p$-Groups with a Cyclic Maximal Subgroup -/

/-- Every finite non-abelian group $G$ of order $p^n$ ($p$ an odd prime) containing a cyclic
subgroup $A \le G$ of index $p$ satisfies $3 \le n$ and is isomorphic to the modular
maximal-cyclic $p$-group `ModularMaximalCyclicGroup p (n - 3)`. -/
theorem nonempty_mulEquiv_modularMaximalCyclicGroup_of_odd_prime
    {G : Type*} [Group G] [Finite G] {p n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ n)
    (hnc : ¬ IsMulCommutative G)
    {A : Subgroup G} (hA_cyc : IsCyclic A) (hA_idx : A.index = p) :
    3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn3 : 3 ≤ n := three_le_of_card_prime_pow_not_isMulCommutative hp hcard hnc
  refine ⟨hn3, ?_⟩
  set k : ℕ := n - 3
  have hn_eq : n = k + 3 := by omega
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have : Group.IsNilpotent G := hG.isNilpotent
  have hA_max : IsCoatom A := hG.isCoatom_iff_index_eq_prime.mpr hA_idx
  have : A.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom A
      Group.normalizerCondition_of_isNilpotent hA_max
  have hcardA : Nat.card A = p ^ (k + 2) := by
    have hmul := A.card_mul_index
    rw [hA_idx, hcard, hn_eq, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  obtain ⟨a₀, ha₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hA_cyc
  let a : G := a₀.1
  have hA_eq : A = Subgroup.zpowers a := by
    ext g
    refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr a₀.2 hg⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (ha₀.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : A))
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, congrArg Subtype.val hm⟩
  have hord : orderOf a = p ^ (k + 2) := by rw [← Nat.card_zpowers, ← hA_eq, hcardA]
  have hclosure_top : ∀ x : G, x ∉ A → Subgroup.closure ({a, x} : Set G) = ⊤ := fun x hx ↦ by
    have hlt : A < Subgroup.closure ({a, x} : Set G) :=
      lt_of_le_of_ne
        (by rw [hA_eq, Subgroup.zpowers_le]; exact Subgroup.subset_closure (by simp))
        (fun heq ↦ hx (heq ▸ Subgroup.subset_closure (by simp)))
    exact hA_max.2 _ hlt
  have hpow_mem : ∀ x : G, x ^ p ∈ A := fun x ↦ by
    have : Fintype (G ⧸ A) := Fintype.ofFinite _
    have hqcard : Fintype.card (G ⧸ A) = p := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hA_idx]
    have hq : (QuotientGroup.mk x : G ⧸ A) ^ p = 1 := by
      rw [← hqcard]
      exact pow_card_eq_one
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
  obtain ⟨b, hb_notA⟩ : ∃ b : G, b ∉ A := by
    by_contra hall
    push Not at hall
    exact hA_max.1 (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨r₀, hr₀⟩ := Subgroup.mem_zpowers_iff.mp
    (hA_eq ▸ (inferInstance : A.Normal).conj_mem a (hA_eq ▸ Subgroup.mem_zpowers a) b)
  let u : ZMod (p ^ (k + 2)) := r₀
  have hu_pow : u ^ p = 1 := by
    have hcomm_bp : b ^ p * a * (b ^ p)⁻¹ = a := by
      obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.mp (hA_eq ▸ hpow_mem b)
      rw [← he]
      group
    have hmod : a ^ (r₀ ^ p) = a ^ (1 : ℤ) :=
      (conj_pow_eq_zpow hr₀.symm p).symm.trans (hcomm_bp.trans (zpow_one a).symm)
    rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff] at hmod
    simpa only [u, Int.cast_pow, Int.cast_one] using hmod
  have hu_ne_one : u ≠ 1 := by
    intro hu1
    have hba : b * a * b⁻¹ = a := by
      rw [← hr₀]
      conv_rhs => rw [← zpow_one a]
      rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff, Int.cast_one]
      exact hu1
    exact hnc (isMulCommutative_of_closure_pair_eq_top (hclosure_top b hb_notA)
      (mul_inv_eq_iff_eq_mul.mp hba).symm)
  obtain ⟨t, ht_lt, hu_eq⟩ := odd_prime_pow_eq_one_zmod hp hp2 (by omega : 2 ≤ k + 2) hu_pow
  rw [show k + 2 - 1 = k + 1 by omega] at hu_eq
  have ht_ne : t ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_mul, add_zero] at hu_eq
    exact hu_ne_one hu_eq
  have ht_zmod_ne : (t : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
    exact ht_ne (Nat.eq_zero_of_dvd_of_lt hdvd ht_lt)
  let s : ℕ := ((t : ZMod p)⁻¹).val
  have hs_lt : s < p := ((t : ZMod p)⁻¹).val_lt
  have hst_mod : (s : ZMod p) * (t : ZMod p) = 1 := by
    simp only [s, ZMod.natCast_zmod_val, inv_mul_cancel₀ ht_zmod_ne]
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, Nat.cast_zero, zero_mul] at hst_mod
    exact zero_ne_one hst_mod
  have hst_pos : 1 ≤ s * t := Nat.mul_pos (Nat.pos_of_ne_zero hs_ne) (Nat.pos_of_ne_zero ht_ne)
  have hst_dvd : p ∣ s * t - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hst_pos, Nat.cast_mul, Nat.cast_one, hst_mod,
      sub_self]
  let b₁ : G := b ^ s
  have hb₁_notA : b₁ ∉ A := by
    intro hmem
    have hq_ne : (QuotientGroup.mk b : G ⧸ A) ≠ 1 := by
      rwa [ne_eq, QuotientGroup.eq_one_iff]
    have hq_ord_dvd : orderOf (QuotientGroup.mk b : G ⧸ A) ∣ p := by
      have hdvd := orderOf_dvd_natCard (QuotientGroup.mk b : G ⧸ A)
      rwa [← Subgroup.index_eq_card, hA_idx] at hdvd
    have hq_ord : orderOf (QuotientGroup.mk b : G ⧸ A) = p :=
      (hp.eq_one_or_self_of_dvd _ hq_ord_dvd).resolve_left (by
        rw [orderOf_eq_one_iff]
        exact hq_ne)
    have hq_pow : (QuotientGroup.mk b : G ⧸ A) ^ s = 1 := by
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have hp_dvd_s : p ∣ s := hq_ord ▸ orderOf_dvd_of_pow_eq_one hq_pow
    exact hs_ne (Nat.eq_zero_of_dvd_of_lt hp_dvd_s hs_lt)
  have hb₁_conj : b₁ * a * b₁⁻¹ = a ^ ((1 + p ^ (k + 1) : ℕ) : ℤ) := by
    dsimp only [b₁]
    rw [conj_pow_eq_zpow hr₀.symm s, zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff,
      Int.cast_pow, Int.cast_natCast]
    change u ^ s = ((1 + p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2)))
    have hsq0 := prime_pow_pred_sq_eq_zero (p := p) (k := k)
    have htx_sq :
        ((t : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 = 0 := by
      rw [mul_pow, hsq0, mul_zero]
    rw [hu_eq, one_add_pow_of_sq_eq_zero htx_sq s]
    obtain ⟨q, hq⟩ := hst_dvd
    have hst_eq : s * t = 1 + p * q := by omega
    have hst_cast :
        (s : ZMod (p ^ (k + 2))) *
            ((t : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) =
          (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
      have hp_zero : (p : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) = 0 := by
        rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]
      calc (s : ZMod (p ^ (k + 2))) *
              ((t : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))
          = ((s * t : ℕ) : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
              push_cast; ring
        _ = (1 + (q : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2)))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
              rw [hst_eq]; push_cast; ring
        _ = (p : ZMod (p ^ (k + 2))) ^ (k + 1) +
              (q : ZMod (p ^ (k + 2))) *
                ((p : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) := by ring
        _ = (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by rw [hp_zero, mul_zero, add_zero]
    rw [hst_cast]
    push_cast
    rfl
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hA_eq ▸ hpow_mem b₁)
  have hpdvd_j : (p : ℤ) ∣ j := by
    have hconj_j : a ^ (((1 + p ^ (k + 1) : ℕ) : ℤ) * j) = a ^ j := by
      have h := map_zpow (MulAut.conj b₁) a j
      simp only [MulAut.conj_apply, hb₁_conj, ← zpow_mul] at h
      exact h.symm.trans (by rw [hj]; group)
    rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff] at hconj_j
    have hzmod : ((((p ^ (k + 1) : ℕ) : ℤ) * j : ℤ) : ZMod (p ^ (k + 2))) = 0 := by
      push_cast at hconj_j ⊢
      linear_combination hconj_j
    have hdvd_int : ((p ^ (k + 2) : ℕ) : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) * j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzmod
    rw [show ((p ^ (k + 2) : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) * (p : ℤ) by
      rw [pow_succ]; push_cast; ring] at hdvd_int
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))).mp hdvd_int
  obtain ⟨m, rfl⟩ := hpdvd_j
  let b₂ : G := a ^ (-m) * b₁
  have hb₂_notA : b₂ ∉ A := by
    intro hmem
    have h1 : a ^ m * b₂ ∈ A := mul_mem (hA_eq ▸ Subgroup.zpow_mem_zpowers a m) hmem
    dsimp only [b₂] at h1
    rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at h1
    exact hb₁_notA h1
  have hb₂_conj : b₂ * a * b₂⁻¹ = a ^ ((1 + p ^ (k + 1) : ℕ) : ℤ) := by
    dsimp only [b₂]
    calc a ^ (-m) * b₁ * a * (a ^ (-m) * b₁)⁻¹
        = a ^ (-m) * (b₁ * a * b₁⁻¹) * a ^ m := by group
      _ = a ^ (-m) * a ^ ((1 + p ^ (k + 1) : ℕ) : ℤ) * a ^ m := by rw [hb₁_conj]
      _ = a ^ (-m + ((1 + p ^ (k + 1) : ℕ) : ℤ) + m) := by rw [← zpow_add, ← zpow_add]
      _ = a ^ ((1 + p ^ (k + 1) : ℕ) : ℤ) := by congr 1; ring
  have hb₂_pow : b₂ ^ p = 1 := by
    dsimp only [b₂]
    rw [zpow_mul_pow_eq_of_conj_one_add hord hb₁_conj (-m) p, ← hj, ← zpow_add]
    have hp_choose : p ∣ p.choose 2 :=
      hp.dvd_choose_self (by decide : 2 ≠ 0) (by have := hp.two_le; omega)
    obtain ⟨d, hd⟩ := hp_choose
    have hexp :
        -m * ((p : ℤ) + (p.choose 2 : ℕ) * (p ^ (k + 1) : ℕ)) + (p : ℤ) * m =
          ((p ^ (k + 2) : ℕ) : ℤ) * (-m * (d : ℤ)) := by
      rw [hd, show p ^ (k + 2) = p * p ^ (k + 1) by rw [pow_succ']]
      push_cast
      ring
    rw [hexp, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
  have ha_pow : a ^ (p ^ (k + 2)) = 1 := hord ▸ pow_orderOf_eq_one a
  let φ : ModularMaximalCyclicGroup p k →* G :=
    liftModularHom hp.ne_zero ha_pow hb₂_pow hb₂_conj
  have hsurj : Function.Surjective φ :=
    liftModularHom_surjective hp.ne_zero ha_pow hb₂_pow hb₂_conj (hclosure_top b₂ hb₂_notA)
  have hfin_mod : Finite (ModularMaximalCyclicGroup p k) := ModularMaximalCyclicGroup.finite hp k
  have hcard_eq : Nat.card (ModularMaximalCyclicGroup p k) = Nat.card G := by
    rw [ModularMaximalCyclicGroup.nat_card, hcard, hn_eq]
  have hbij : Function.Bijective φ :=
    (Nat.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard_eq⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩

/-- Every finite non-abelian $p$-group $G$ ($p$ an odd prime) containing a maximal proper cyclic
subgroup (`IsCoatom A`) is isomorphic to `ModularMaximalCyclicGroup p k` for some
$k \in \mathbb{N}$. -/
theorem exists_mulEquiv_modularMaximalCyclicGroup_of_odd_prime_isCoatom
    {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (hnc : ¬ IsMulCommutative G)
    {A : Subgroup G} (hA_cyc : IsCyclic A) (hA_max : IsCoatom A) :
    ∃ k : ℕ, Nonempty (G ≃* ModularMaximalCyclicGroup p k) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := isPGroup_iff_card_dvd_pow.mp hG
  obtain ⟨n, -, hcard⟩ := (Nat.dvd_prime_pow hp).mp hm
  have : Group.IsNilpotent G := hG.isNilpotent
  have hA_idx : A.index = p := hG.isCoatom_iff_index_eq_prime.mp hA_max
  obtain ⟨_, heq⟩ :=
    nonempty_mulEquiv_modularMaximalCyclicGroup_of_odd_prime hp hp2 hcard hnc hA_cyc hA_idx
  exact ⟨n - 3, heq⟩

end Papers.arxiv_2408_16242
