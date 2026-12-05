module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings Whose Non-Invertible Elements are Weakly Nil-Clean",
   arXiv:2407.10232 (v1), https://arxiv.org/abs/2407.10232v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2407_10232.Defs
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.GroupTheory.LocallyFinite

import PaperLib.LinearAlgebra.Matrix.NilClean.FieldMatrix
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Papers.arxiv_2407_10232.ProductRings
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# GWNC Group Rings and Uniquely Weakly Nil-Clean Rings

Formalization under standard Lean axioms of the group-ring theory of generalized weakly nil-clean
(`IsGWNCRing`) rings, including Connell's nilpotency criterion for augmentation ideals of locally
finite $p$-groups, the $2$/$6$ nilpotency trichotomy, the splitting equivalence between GWNC, GNC,
and weakly nil-clean rings when $2 \notin U(R)$, the Chen–Sheibani characterization of IU rings,
the classification of GWNC group rings over non-trivial abelian groups when $2 \notin U(R)$, and
uniquely nil-clean elements (`IsUniquelyNilCleanElement`) and uniquely weakly nil-clean rings
(`IsUniquelyWeaklyNilCleanRing`) together with concrete separation benchmarks.

## Main declarations

* `isGWNCRing_of_isGWNCRing_monoidAlgebra_monoid`, `isGWNCRing_of_isGWNCRing_monoidAlgebra`:
  descent of the GWNC property from a monoid or group ring `MonoidAlgebra R G` to `R`.
* `isNilpotent_ker_augmentation_of_finite_isPGroup`,
  `isNilpotent_mem_ker_augmentation_of_isPGroup`: nilpotency of the augmentation ideal for finite
  and locally finite $p$-groups when `(p : R)` is nilpotent.
* `isGWNCRing_monoidAlgebra_of_isPGroup`, `isGWNCRing_monoidAlgebra_iff_of_isPGroup`: a group ring
  `MonoidAlgebra R G` over a locally finite $p$-group `G` with `(p : R)` nilpotent is GWNC if and
  only if `R` is GWNC.
* `isUnit_two_or_isNilpotent_two_or_six_of_isGWNCRing`: in any GWNC ring `R`, either `2` is a unit,
  `2` is nilpotent, or `6` is nilpotent.
* `isGWNCRing_iff_isGNCRing_or_isWeaklyNilCleanRing_of_not_isUnit_two`: when `¬ IsUnit (2 : R)`,
  `R` is GWNC if and only if `R` is GNC or weakly nil-clean.
* `isIURing_iff_isWeaklyNilCleanRing_and_isUnit_two`: `R` is an IU ring if and only if `R` is
  weakly nil-clean and `2` is a unit in `R`.
* `isPGroup_two_and_isNilpotent_two_of_isGWNCRing_monoidAlgebra`,
  `isGWNCRing_monoidAlgebra_commGroup_iff`: when `¬ IsUnit (2 : R)` and `G` is a non-trivial
  abelian group, `MonoidAlgebra R G` is GWNC only if `G` is a $2$-group and `(2 : R)` is nilpotent
  (giving a complete characterization together with the sufficient condition).
* `nonvacuity_groupRing_zmod_four_c2`, `nonvacuity_groupRing_zmod_nine_c3`: intended-domain
  non-vacuity witnesses on concrete group rings.
* `IsUniquelyNilCleanElement`, `IsUniquelyWeaklyNilCleanRing`,
  `instIsUniquelyWeaklyNilCleanRingZModThree`,
  `isUniquelyWeaklyNilCleanRing_zmod_three_and_not_isNilCleanRing`,
  `not_isUniquelyWeaklyNilCleanRing_matrix_fin_two_zmod_two`,
  `isNilCleanRing_and_not_isUniquelyWeaklyNilCleanRing_matrix_fin_two_zmod_two`: uniquely nil-clean
  elements, uniquely weakly nil-clean rings, and concrete separation benchmarks.

## Source correspondence

In `main.tex` (`arXiv:2407.10232v1`, Sections 3–4, lines 1313–1404):

* `\label{R is GWNC}` (line 1325): `isGWNCRing_of_isGWNCRing_monoidAlgebra`,
  `isGWNCRing_of_isGWNCRing_monoidAlgebra_monoid`.
* `\label{rg}` (line 1333): `isNilpotent_ker_augmentation_of_finite_isPGroup`,
  `isNilpotent_mem_ker_augmentation_of_isPGroup`, `isGWNCRing_monoidAlgebra_of_isPGroup`,
  `isGWNCRing_monoidAlgebra_iff_of_isPGroup`.
* `\label{2 and 6}` (line 1347): `isUnit_two_or_isNilpotent_two_or_six_of_isGWNCRing`.
* `\label{gwnc and gnc and wnc}` (line 1355):
  `isGWNCRing_iff_isGNCRing_or_isWeaklyNilCleanRing_of_not_isUnit_two`.
* `\label{shaibani}` (line 1371): `isIURing_iff_isWeaklyNilCleanRing_and_isUnit_two`.
* `\label{gr}` (line 1381): `isPGroup_two_and_isNilpotent_two_of_isGWNCRing_monoidAlgebra`,
  `isGWNCRing_monoidAlgebra_commGroup_iff`.
* Section 4 inline definition of uniquely weakly nil-clean rings (line 1399):
  `IsUniquelyNilCleanElement`, `IsUniquelyWeaklyNilCleanRing`,
  `instIsUniquelyWeaklyNilCleanRingZModThree`,
  `isUniquelyWeaklyNilCleanRing_zmod_three_and_not_isNilCleanRing`,
  `not_isUniquelyWeaklyNilCleanRing_matrix_fin_two_zmod_two`,
  `isNilCleanRing_and_not_isUniquelyWeaklyNilCleanRing_matrix_fin_two_zmod_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_10232

open PaperLib

universe u v

/-! ### Augmentation Surjectivity and Coefficient-Ring Descent -/

section CoefficientDescent

private theorem augmentation_surjective (R M : Type*) [Semiring R] [Monoid M] :
    Function.Surjective (MonoidAlgebra.augmentation R M) :=
  fun r ↦ ⟨MonoidAlgebra.single 1 r, MonoidAlgebra.augmentation_single R 1 r⟩

private instance instIsTwoSidedKerAugmentation (R M : Type*) [Ring R] [Monoid M] :
    (RingHom.ker (MonoidAlgebra.augmentation R M)).IsTwoSided where
  mul_mem_of_left {x} b hx := by
    rw [RingHom.mem_ker, map_mul, RingHom.mem_ker.mp hx, zero_mul]

/-- If the monoid ring `MonoidAlgebra R M` is GWNC, then the coefficient ring `R` is GWNC. -/
theorem isGWNCRing_of_isGWNCRing_monoidAlgebra_monoid {R M : Type*} [Ring R] [Monoid M]
    [IsGWNCRing (MonoidAlgebra R M)] : IsGWNCRing R :=
  IsGWNCRing.of_surjective (MonoidAlgebra.augmentation R M) (augmentation_surjective R M)

/-- If the group ring `MonoidAlgebra R G` is GWNC, then the coefficient ring `R` is GWNC. -/
theorem isGWNCRing_of_isGWNCRing_monoidAlgebra {R G : Type*} [Ring R] [Group G]
    [IsGWNCRing (MonoidAlgebra R G)] : IsGWNCRing R :=
  isGWNCRing_of_isGWNCRing_monoidAlgebra_monoid (M := G)

private theorem isGNCRing_of_isGNCRing_monoidAlgebra {R M : Type*} [Ring R] [Monoid M]
    [IsGNCRing (MonoidAlgebra R M)] : IsGNCRing R :=
  IsGNCRing.of_surjective (MonoidAlgebra.augmentation R M) (augmentation_surjective R M)

private theorem mapRingHom_surjective {R S M : Type*} [Semiring R] [Semiring S] [Monoid M]
    (φ : R →+* S) (hφ : Function.Surjective φ) :
    Function.Surjective (MonoidAlgebra.mapRingHom M φ) :=
  MonoidAlgebra.map_surjective φ.toAddMonoidHom hφ

end CoefficientDescent

/-! ### Prime-Power Binomial Identities and Ideal Power Helpers -/

section BinomialAndIdealPowers

private theorem commute_natCast_left {A : Type*} [Ring A] (n : ℕ) (x : A) :
    Commute (n : A) x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact ih.add_left (Commute.one_left x)

private theorem commute_intCast_left {A : Type*} [Ring A] (z : ℤ) (x : A) :
    Commute (z : A) x := by
  rcases z with n | n
  · simpa using commute_natCast_left n x
  · rw [Int.cast_negSucc]
    exact (commute_natCast_left (n + 1) x).neg_left

private instance instIsTwoSidedSpanNatCast (A : Type*) [Ring A] (p : ℕ) :
    (Ideal.span ({(p : A)} : Set A)).IsTwoSided where
  mul_mem_of_left {x} b hx := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, mul_assoc, (commute_natCast_left p b).eq, ← mul_assoc]
    exact Submodule.mem_span_singleton.mpr ⟨a * b, rfl⟩

private theorem add_one_pow_prime_of_natCast_eq_zero {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : A) = 0) (v : A) :
    (v + 1) ^ p = v ^ p + 1 := by
  classical
  rw [(Commute.one_right v).add_pow p, Finset.sum_range_succ,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
  have hmid : ∑ m ∈ (Finset.range p).erase 0, v ^ m * (1 : A) ^ (p - m) * (p.choose m : A) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hmp : m < p := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
    obtain ⟨d, hd⟩ := hp.dvd_choose_self hm0 hmp
    have hcast : (p.choose m : A) = 0 := by rw [hd, Nat.cast_mul, hp0, zero_mul]
    rw [hcast, mul_zero]
  rw [hmid, add_zero]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self,
    Nat.sub_self, Nat.cast_one]
  abel

private theorem add_one_pow_prime_pow_of_natCast_eq_zero {A : Type*} [Ring A] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : A) = 0) (v : A) :
    ∀ k : ℕ, (v + 1) ^ (p ^ k) = v ^ (p ^ k) + 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, add_one_pow_prime_pow_of_natCast_eq_zero hp hp0 v k,
      add_one_pow_prime_of_natCast_eq_zero hp hp0, ← pow_mul]

private theorem sub_one_pow_prime_of_natCast_eq_zero {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : A) = 0) (v : A) :
    (v - 1) ^ p = v ^ p - 1 := by
  classical
  rw [sub_eq_add_neg, (Commute.one_right v).neg_right.add_pow p, Finset.sum_range_succ,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
  have hmid :
      ∑ m ∈ (Finset.range p).erase 0, v ^ m * (-1 : A) ^ (p - m) * (p.choose m : A) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hmp : m < p := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
    obtain ⟨d, hd⟩ := hp.dvd_choose_self hm0 hmp
    have hcast : (p.choose m : A) = 0 := by rw [hd, Nat.cast_mul, hp0, zero_mul]
    rw [hcast, mul_zero]
  rw [hmid, add_zero]
  simp only [pow_zero, one_mul, mul_one, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self,
    Nat.sub_zero, Nat.cast_one]
  rcases hp.eq_two_or_odd' with rfl | ⟨t, rfl⟩
  · have h2 : (2 : A) = 0 := by simpa using hp0
    calc (-1 : A) ^ 2 + v ^ 2 = v ^ 2 + (2 : A) - 1 := by
          rw [sq (-1 : A), sq v, ← one_add_one_eq_two]; noncomm_ring
      _ = v ^ 2 - 1 := by rw [h2, add_zero]
  · have hodd : (-1 : A) ^ (2 * t + 1) = -1 := by
      rw [pow_add, pow_mul, show (-1 : A) ^ 2 = 1 by norm_num, one_pow, pow_one, one_mul]
    rw [hodd]
    abel

private theorem sub_one_pow_prime_pow_of_natCast_eq_zero {A : Type*} [Ring A] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : A) = 0) (v : A) :
    ∀ k : ℕ, (v - 1) ^ (p ^ k) = v ^ (p ^ k) - 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, sub_one_pow_prime_pow_of_natCast_eq_zero hp hp0 v k,
      sub_one_pow_prime_of_natCast_eq_zero hp hp0, ← pow_mul]

private theorem submodule_pow_mono {A : Type*} [Ring A] {I J : Ideal A} (hIJ : I ≤ J) :
    ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => le_rfl
  | n + 1 => by
    rw [Submodule.pow_succ, Submodule.pow_succ]
    exact Submodule.smul_mono (submodule_pow_mono hIJ n) hIJ

private theorem submodule_pow_mul {A : Type*} [Ring A] (I : Ideal A) {m : ℕ} (hm : 1 ≤ m) :
    ∀ n : ℕ, 1 ≤ n → I ^ (m * n) = (I ^ m) ^ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by rw [mul_one, Submodule.pow_one]
  | n + 2, _ => by
    have hn1 : 1 ≤ n + 1 := by omega
    calc I ^ (m * (n + 2)) = I ^ (m * (n + 1) + m) := by ring_nf
      _ = I ^ (m * (n + 1)) * I ^ m := Submodule.pow_add _ (by omega : m ≠ 0)
      _ = (I ^ m) ^ (n + 1) * I ^ m := by rw [submodule_pow_mul I hm (n + 1) hn1]
      _ = (I ^ m) ^ (n + 2) := rfl

private theorem map_mem_pow_of_map_mem {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {I : Ideal A} {J : Ideal B} (hIJ : ∀ x ∈ I, φ x ∈ J) :
    ∀ m : ℕ, 1 ≤ m → ∀ x ∈ I ^ m, φ x ∈ J ^ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    rw [Submodule.pow_one, Submodule.pow_one]
    exact hIJ
  | m + 2, _ => by
    intro x hx
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Submodule.mul_mem_mul (map_mem_pow_of_map_mem φ hIJ (m + 1) (by omega) a ha) (hIJ b hb)
    · intro u v hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv

private theorem span_singleton_pow_le_of_commute {A : Type*} [Ring A] {w : A}
    (hw : ∀ u : A, Commute w u) :
    ∀ L : ℕ, 1 ≤ L → (Ideal.span ({w} : Set A)) ^ L ≤ Ideal.span ({w ^ L} : Set A)
  | 0, hL => absurd hL (by omega)
  | 1, _ => by rw [Submodule.pow_one, pow_one]
  | L + 2, _ => by
    have ih := span_singleton_pow_le_of_commute hw (L + 1) (by omega)
    rw [Submodule.pow_succ]
    refine (Submodule.smul_mono ih le_rfl).trans (Submodule.mul_le.mpr ?_)
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_eq_mul, smul_eq_mul]
    have hcomm : w ^ (L + 1) * b = b * w ^ (L + 1) := ((hw b).pow_left (L + 1)).eq
    refine Submodule.mem_span_singleton.mpr ⟨a * b, ?_⟩
    calc (a * b) • w ^ (L + 2) = a * b * (w ^ (L + 1) * w) := by rw [smul_eq_mul, pow_succ]
      _ = a * (b * w ^ (L + 1)) * w := by simp only [mul_assoc]
      _ = a * (w ^ (L + 1) * b) * w := by rw [hcomm]
      _ = (a * w ^ (L + 1)) * (b * w) := by simp only [mul_assoc]

end BinomialAndIdealPowers

/-! ### Augmentation Ideals of Finite and Locally Finite $p$-Groups -/

section LocallyFinitePGroups

private theorem sub_one_pow_prime_pow_mem_span_natCast {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime)
    {u : A} {k : ℕ} (huk : u ^ (p ^ k) = 1) :
    ∃ a : A, (u - 1) ^ (p ^ k) = a * (p : A) := by
  let I : Ideal A := Ideal.span ({(p : A)} : Set A)
  let π : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hp0 : (p : A ⧸ I) = 0 := by
    rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton (p : A))
  have hq : π ((u - 1) ^ (p ^ k)) = 0 := by
    rw [map_pow, map_sub, map_one, sub_one_pow_prime_pow_of_natCast_eq_zero hp hp0,
      ← map_pow, huk, map_one, sub_self]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  rw [smul_eq_mul] at ha
  exact ⟨a, ha.symm⟩

private theorem ker_augmentation_eq_bot_of_subsingleton (R H : Type*) [Ring R] [Group H]
    [Subsingleton H] :
    RingHom.ker (MonoidAlgebra.augmentation R H) = ⊥ := by
  rw [TauCeti.MonoidAlgebra.ker_augmentation_eq_span, Ideal.span_eq_bot]
  rintro _ ⟨h, rfl⟩
  dsimp only
  rw [Subsingleton.elim h 1, MonoidAlgebra.one_def, sub_self]

/-- **Connell's Nilpotency Theorem for Finite $p$-Groups**: if `R` is a ring in which `(p : R)` is
nilpotent for a prime `p` and `H` is a finite $p$-group, then the augmentation ideal
`RingHom.ker (TauCeti.MonoidAlgebra.augmentation R H)` is nilpotent (`I ^ M = ⊥` for some
`M ≥ 1`). -/
theorem isNilpotent_ker_augmentation_of_finite_isPGroup {R : Type u} [Ring R] {p : ℕ}
    (hp : p.Prime) (hp_nil : IsNilpotent (p : R)) {H : Type v} [Group H] [Finite H]
    (hH : IsPGroup p H) :
    ∃ M : ℕ, 1 ≤ M ∧ (RingHom.ker (MonoidAlgebra.augmentation R H)) ^ M = ⊥ := by
  suffices hmain : ∀ (n : ℕ) (K : Type v) [Group K] [Finite K], Nat.card K = n → IsPGroup p K →
      ∃ M : ℕ, 1 ≤ M ∧ (RingHom.ker (MonoidAlgebra.augmentation R K)) ^ M = ⊥ from
    hmain (Nat.card H) H rfl hH
  intro n
  refine Nat.strongRecOn n fun n ih K _ _ hcard hK ↦ ?_
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · refine ⟨1, le_rfl, ?_⟩
    rw [Submodule.pow_one, ker_augmentation_eq_bot_of_subsingleton]
  · let _ : Fact p.Prime := ⟨hp⟩
    have _ : Nontrivial (Subgroup.center K) := IsPGroup.center_nontrivial hK
    obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center K)
    have hz_ne : (z : K) ≠ 1 := fun h ↦ hz1 (Subtype.ext h)
    let N : Subgroup K := Subgroup.zpowers (z : K)
    have hN_norm : N.Normal := ⟨fun x hx g ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hcomm : Commute g ((z : K) ^ m) :=
        Commute.zpow_right (Subgroup.mem_center_iff.mp z.2 g) m
      rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩⟩
    have hcard_lt : Nat.card (K ⧸ N) < n := by
      have hN_nt : Nontrivial N :=
        ⟨⟨1, ⟨(z : K), Subgroup.mem_zpowers (z : K)⟩, fun h ↦ hz_ne (congrArg Subtype.val h).symm⟩⟩
      have hN_gt : 1 < Nat.card N := Finite.one_lt_card
      have hQ_pos : 0 < Nat.card (K ⧸ N) := Nat.card_pos
      have hmul : Nat.card N * Nat.card (K ⧸ N) = n := by
        rw [← N.index_eq_card, N.card_mul_index, hcard]
      calc Nat.card (K ⧸ N) = 1 * Nat.card (K ⧸ N) := (one_mul _).symm
        _ < Nat.card N * Nat.card (K ⧸ N) := Nat.mul_lt_mul_of_pos_right hN_gt hQ_pos
        _ = n := hmul
    obtain ⟨M₁, hM₁_pos, hM₁⟩ := ih (Nat.card (K ⧸ N)) hcard_lt (K ⧸ N) rfl (hK.to_quotient N)
    let q : K →* K ⧸ N := QuotientGroup.mk' N
    let π : MonoidAlgebra R K →+* MonoidAlgebra R (K ⧸ N) := MonoidAlgebra.mapDomainRingHom R q
    have hcomp :
        (MonoidAlgebra.augmentation R (K ⧸ N)).comp π =
          MonoidAlgebra.augmentation R K :=
      MonoidAlgebra.augmentation_comp_mapDomainRingHom R q
    have hker_map :
        ∀ x ∈ RingHom.ker (MonoidAlgebra.augmentation R K),
          π x ∈ RingHom.ker (MonoidAlgebra.augmentation R (K ⧸ N)) := fun x hx ↦ by
      rw [RingHom.mem_ker] at hx ⊢
      have h := RingHom.congr_fun hcomp x
      simpa [RingHom.comp_apply, hx] using h
    have hpow_ker_π :
        (RingHom.ker (MonoidAlgebra.augmentation R K)) ^ M₁ ≤ RingHom.ker π := by
      intro x hx
      have hmem := map_mem_pow_of_map_mem π hker_map M₁ hM₁_pos x hx
      rw [hM₁, Submodule.mem_bot] at hmem
      exact RingHom.mem_ker.mpr hmem
    let u : MonoidAlgebra R K := MonoidAlgebra.single (z : K) (1 : R)
    let w : MonoidAlgebra R K := u - 1
    have hker_π_le : RingHom.ker π ≤ Ideal.span ({w} : Set (MonoidAlgebra R K)) := by
      rw [TauCeti.MonoidAlgebra.ker_mapDomainRingHom_eq_span R q, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      have hkN : (k : K) ∈ Subgroup.closure ({(z : K)} : Set K) := by
        have hkmem : (k : K) ∈ N := (SetLike.ext_iff.mp (QuotientGroup.ker_mk' N) k.1).mp k.2
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hkmem
        rw [← hm]
        exact zpow_mem (Subgroup.subset_closure (Set.mem_singleton (z : K))) m
      simpa [Set.image_singleton] using
        TauCeti.MonoidAlgebra.single_sub_one_mem_span_of_mem_closure R hkN
    have hw_comm : ∀ y : MonoidAlgebra R K, Commute w y := fun y ↦ by
      have hu_comm : Commute u y :=
        MonoidAlgebra.single_commute (fun g ↦ (Subgroup.mem_center_iff.mp z.2 g).symm)
          (fun r ↦ Commute.one_left r) y
      exact hu_comm.sub_left (Commute.one_left y)
    obtain ⟨k, hk⟩ := hK (z : K)
    have huk : u ^ (p ^ k) = 1 := by
      rw [MonoidAlgebra.single_pow, hk, one_pow, MonoidAlgebra.one_def]
    obtain ⟨a, ha⟩ := sub_one_pow_prime_pow_mem_span_natCast hp huk
    obtain ⟨r₀, hr₀⟩ := hp_nil
    let r : ℕ := max r₀ 1
    have hr_pos : 1 ≤ r := le_max_right r₀ 1
    have hpr : (p : MonoidAlgebra R K) ^ r = 0 := by
      have hprR : (p : R) ^ r = 0 := pow_eq_zero_of_le (le_max_left r₀ 1) hr₀
      rw [MonoidAlgebra.natCast_def, MonoidAlgebra.single_pow, one_pow, hprR,
        MonoidAlgebra.single_zero]
    let L : ℕ := p ^ k * r
    have hL_pos : 1 ≤ L := Nat.mul_pos (pow_pos hp.pos k) hr_pos
    have hwL : w ^ L = 0 := by
      calc w ^ L = (w ^ (p ^ k)) ^ r := pow_mul w (p ^ k) r
        _ = (a * (p : MonoidAlgebra R K)) ^ r := by rw [ha]
        _ = a ^ r * (p : MonoidAlgebra R K) ^ r := (commute_natCast_left p a).symm.mul_pow r
        _ = 0 := by rw [hpr, mul_zero]
    have hspan_bot : (Ideal.span ({w} : Set (MonoidAlgebra R K))) ^ L = ⊥ := by
      refine le_bot_iff.mp ((span_singleton_pow_le_of_commute hw_comm L hL_pos).trans ?_)
      rw [hwL, Ideal.span_singleton_eq_bot.mpr rfl]
    refine ⟨M₁ * L, Nat.mul_pos hM₁_pos hL_pos, le_bot_iff.mp ?_⟩
    rw [submodule_pow_mul _ hM₁_pos L hL_pos]
    exact (submodule_pow_mono (hpow_ker_π.trans hker_π_le) L).trans hspan_bot.le

/-- **Connell's Nil Augmentation Ideal Criterion for Locally Finite $p$-Groups**: if `R` is a ring
in which `(p : R)` is nilpotent for a prime `p` and `G` is a locally finite $p$-group, then every
element of the augmentation ideal `RingHom.ker (TauCeti.MonoidAlgebra.augmentation R G)` is
nilpotent. -/
theorem isNilpotent_mem_ker_augmentation_of_isPGroup {R G : Type*} [Ring R] {p : ℕ}
    (hp : p.Prime) (hp_nil : IsNilpotent (p : R)) [Group G] [TauCeti.Group.IsLocallyFinite G]
    (hG : IsPGroup p G) {x : MonoidAlgebra R G}
    (hx : x ∈ RingHom.ker (MonoidAlgebra.augmentation R G)) :
    IsNilpotent x := by
  let H : Subgroup G := Subgroup.closure (x.coeff.support : Set G)
  have _ : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset x.coeff.support
  let y : MonoidAlgebra R H := MonoidAlgebra.comapDomain H.subtype Subtype.val_injective x
  have hsupp : (x.coeff.support : Set G) ⊆ Set.range H.subtype := fun g hg ↦
    ⟨⟨g, Subgroup.subset_closure hg⟩, rfl⟩
  have hmap : MonoidAlgebra.mapDomainRingHom R H.subtype y = x :=
    MonoidAlgebra.mapDomain_comapDomain hsupp Subtype.val_injective
  have hy_ker : y ∈ RingHom.ker (MonoidAlgebra.augmentation R H) := by
    rw [RingHom.mem_ker]
    have hcomp :=
      RingHom.congr_fun (MonoidAlgebra.augmentation_comp_mapDomainRingHom R H.subtype) y
    rw [← hcomp, RingHom.comp_apply, hmap]
    exact RingHom.mem_ker.mp hx
  obtain ⟨M, _, hM⟩ :=
    isNilpotent_ker_augmentation_of_finite_isPGroup hp hp_nil (hG.to_subgroup H)
  have hyM : y ^ M = 0 := by
    have hmem : y ^ M ∈ (RingHom.ker (MonoidAlgebra.augmentation R H)) ^ M :=
      Submodule.pow_mem_pow _ hy_ker M
    rwa [hM, Submodule.mem_bot] at hmem
  exact hmap ▸ (IsNilpotent.map ⟨M, hyM⟩ (MonoidAlgebra.mapDomainRingHom R H.subtype))

/-- If `R` is a GWNC ring with `(p : R)` nilpotent for a prime `p` and `G` is a locally finite
$p$-group, then the group ring `MonoidAlgebra R G` is GWNC. -/
theorem isGWNCRing_monoidAlgebra_of_isPGroup {R G : Type*} [Ring R] [IsGWNCRing R] {p : ℕ}
    (hp : p.Prime) (hp_nil : IsNilpotent (p : R)) [Group G] [TauCeti.Group.IsLocallyFinite G]
    (hG : IsPGroup p G) :
    IsGWNCRing (MonoidAlgebra R G) := by
  have hnil : ∀ x ∈ RingHom.ker (MonoidAlgebra.augmentation R G), IsNilpotent x :=
    fun _ hx ↦ isNilpotent_mem_ker_augmentation_of_isPGroup hp hp_nil hG hx
  have hq :
      IsGWNCRing (MonoidAlgebra R G ⧸ RingHom.ker (MonoidAlgebra.augmentation R G)) :=
    (isGWNCRing_iff_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (augmentation_surjective R G))).mpr inferInstance
  exact (isGWNCRing_iff_quotient_of_isNil _ hnil).mpr hq

/-- Over a locally finite $p$-group `G` and a ring `R` in which `(p : R)` is nilpotent for a prime
`p`, the group ring `MonoidAlgebra R G` is GWNC if and only if `R` is GWNC. -/
theorem isGWNCRing_monoidAlgebra_iff_of_isPGroup {R G : Type*} [Ring R] {p : ℕ}
    (hp : p.Prime) (hp_nil : IsNilpotent (p : R)) [Group G] [TauCeti.Group.IsLocallyFinite G]
    (hG : IsPGroup p G) :
    IsGWNCRing (MonoidAlgebra R G) ↔ IsGWNCRing R :=
  ⟨fun _ ↦ isGWNCRing_of_isGWNCRing_monoidAlgebra (G := G),
    fun _ ↦ isGWNCRing_monoidAlgebra_of_isPGroup hp hp_nil hG⟩

end LocallyFinitePGroups

/-! ### The $2$/$6$ Nilpotency Trichotomy and Splitting Equivalence for GWNC Rings -/

section TwoAndSixSplitting

/-- In any GWNC ring `R`, either `2` is a unit, `2` is nilpotent, or `6` is nilpotent. -/
theorem isUnit_two_or_isNilpotent_two_or_six_of_isGWNCRing {R : Type*} [Ring R] [IsGWNCRing R] :
    IsUnit (2 : R) ∨ IsNilpotent (2 : R) ∨ IsNilpotent (6 : R) := by
  by_cases h2 : IsUnit (2 : R)
  · exact Or.inl h2
  · obtain ⟨e, he, hsub | hadd⟩ := IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit h2
    · have h1eu : IsUnit (1 - e) := by
        have h : 1 - e = (2 - e) - 1 := by rw [← one_add_one_eq_two]; noncomm_ring
        exact h ▸ hsub.isUnit_sub_one
      have he0 : e = 0 :=
        sub_eq_self.mp ((IsIdempotentElem.iff_eq_one_of_isUnit h1eu).mp he.one_sub)
      rw [he0, sub_zero] at hsub
      exact Or.inr (Or.inl hsub)
    · have hprod : (2 + e) * (3 - e) = (6 : R) := by
        calc (2 + e) * (3 - e) = 6 + e - e * e := by
              rw [← one_add_one_eq_two, show (3 : R) = 1 + 1 + 1 by norm_num,
                show (6 : R) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
              noncomm_ring
          _ = 6 := by rw [he.eq, add_sub_cancel_right]
      have hcomm : Commute (2 + e) (3 - e) :=
        ((Commute.ofNat_left 2 3).sub_right (Commute.ofNat_left 2 e)).add_left
          ((Commute.ofNat_right e 3).sub_right (Commute.refl e))
      exact Or.inr (Or.inr (hprod ▸ hcomm.isNilpotent_mul_right hadd))

private def centralCornerProdEquiv {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)
    (hce : ∀ x : R, Commute e x) : R ≃+* he.Corner × he.one_sub.Corner where
  toFun a := (he.compress a, he.one_sub.compress a)
  invFun p := p.1.1 + p.2.1
  left_inv a := by
    simp only [IsIdempotentElem.val_compress]
    have hc1 : ∀ x : R, Commute (1 - e) x := fun x ↦ (Commute.one_left x).sub_left (hce x)
    have h1 : e * a * e = (e * e) * a := by rw [mul_assoc, ← (hce a).eq, mul_assoc]
    have h2 : (1 - e) * a * (1 - e) = ((1 - e) * (1 - e)) * a := by
      rw [mul_assoc (1 - e) a (1 - e), ← (hc1 a).eq, mul_assoc]
    rw [h1, h2, he.eq, he.one_sub.eq, ← add_mul, add_sub_cancel, one_mul]
  right_inv p := Prod.ext (Subtype.ext <| by
    simp only [IsIdempotentElem.val_compress]
    rw [mul_add, add_mul, he.mul_corner_val, he.corner_val_mul]
    have h0 : e * p.2.1 * e = 0 := by
      rw [← he.one_sub.mul_corner_val p.2, ← mul_assoc e (1 - e), he.mul_one_sub_self,
        zero_mul, zero_mul]
    rw [h0, add_zero]) (Subtype.ext <| by
    simp only [IsIdempotentElem.val_compress]
    rw [mul_add, add_mul, he.one_sub.mul_corner_val, he.one_sub.corner_val_mul]
    have h0 : (1 - e) * p.1.1 * (1 - e) = 0 := by
      rw [← he.mul_corner_val p.1, ← mul_assoc (1 - e) e, he.one_sub_mul_self,
        zero_mul, zero_mul]
    rw [h0, zero_add])
  map_mul' a b := Prod.ext (Subtype.ext <| by
    rw [Prod.fst_mul, IsIdempotentElem.Corner.val_mul, he.val_compress, he.val_compress,
      he.val_compress]
    have hc : ∀ x : R, e * x * e = e * x := fun x ↦ by
      rw [mul_assoc, ← (hce x).eq, ← mul_assoc, he.eq]
    rw [hc, hc, hc, mul_assoc e a (e * b), ← mul_assoc a e b, ← (hce a).eq,
      ← mul_assoc e (e * a) b, ← mul_assoc e e a, he.eq, mul_assoc]) (Subtype.ext <| by
    rw [Prod.snd_mul, IsIdempotentElem.Corner.val_mul, he.one_sub.val_compress,
      he.one_sub.val_compress, he.one_sub.val_compress]
    have hc1 : ∀ x : R, Commute (1 - e) x := fun x ↦ (Commute.one_left x).sub_left (hce x)
    have hc : ∀ x : R, (1 - e) * x * (1 - e) = (1 - e) * x := fun x ↦ by
      rw [mul_assoc, ← (hc1 x).eq, ← mul_assoc, he.one_sub.eq]
    rw [hc, hc, hc, mul_assoc (1 - e) a ((1 - e) * b), ← mul_assoc a (1 - e) b,
      ← (hc1 a).eq, ← mul_assoc (1 - e) ((1 - e) * a) b, ← mul_assoc (1 - e) (1 - e) a,
      he.one_sub.eq, mul_assoc])
  map_add' a b := Prod.ext (he.compress_add a b) (he.one_sub.compress_add a b)

private theorem exists_prod_split_of_isNilpotent_six {R : Type u} [Ring R]
    (h2 : ¬ IsUnit (2 : R)) (h6 : IsNilpotent (6 : R)) :
    ∃ (R₁ R₂ : Type u) (_ : Ring R₁) (_ : Ring R₂) (_ : R ≃+* R₁ × R₂),
      Nontrivial R₁ ∧ IsNilpotent (2 : R₁) ∧ IsNilpotent (3 : R₂) ∧
        (Subsingleton R₂ → IsNilpotent (2 : R)) := by
  obtain ⟨n, hn⟩ := h6
  let m : ℕ := max n 1
  have h6m : (6 : R) ^ m = 0 := pow_eq_zero_of_le (le_max_left n 1) hn
  have h23m : (2 : R) ^ m * (3 : R) ^ m = 0 := by
    rw [← (Commute.ofNat_left 2 (3 : R)).mul_pow m, show (2 : R) * 3 = 6 by norm_num, h6m]
  have hcop0 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hcop : IsCoprime ((2 : ℤ) ^ m) ((3 : ℤ) ^ m) := hcop0.pow
  obtain ⟨a, b, hab⟩ := hcop
  have habR : (a : R) * (2 : R) ^ m + (b : R) * (3 : R) ^ m = 1 := by
    have hmap := congrArg (Int.castRingHom R) hab
    simpa [map_add, map_mul, map_pow] using hmap
  let c : R := (b : R) * (3 : R) ^ m
  have h1c : 1 - c = (a : R) * (2 : R) ^ m := (eq_sub_of_add_eq habR).symm
  have hcc : ∀ x : R, Commute c x := fun x ↦
    (commute_intCast_left b x).mul_left ((Commute.ofNat_left 3 x).pow_left m)
  have hc_mul_1c : c * (1 - c) = 0 := by
    rw [h1c]
    have hc3a : (3 : R) ^ m * (a : R) = (a : R) * (3 : R) ^ m :=
      ((commute_intCast_left a (3 : R)).pow_right m).symm.eq
    calc ((b : R) * (3 : R) ^ m) * ((a : R) * (2 : R) ^ m)
        = (b : R) * ((3 : R) ^ m * (a : R)) * (2 : R) ^ m := by simp only [mul_assoc]
      _ = (b : R) * (a : R) * ((2 : R) ^ m * (3 : R) ^ m) := by
          rw [hc3a, ← mul_assoc (b : R) (a : R), mul_assoc ((b : R) * (a : R)),
            ((Commute.ofNat_left 2 (3 : R)).pow_left m |>.pow_right m).eq]
      _ = 0 := by rw [h23m, mul_zero]
  have hc : IsIdempotentElem c := isIdempotentElem_iff_mul_one_sub_self.mpr hc_mul_1c
  let eqv : R ≃+* hc.Corner × hc.one_sub.Corner := centralCornerProdEquiv hc hcc
  have h2R1 : (2 : hc.Corner) ^ m = 0 := by
    have hfst : hc.compress ((2 : R) ^ m) = (2 : hc.Corner) ^ m := by
      change (eqv ((2 : R) ^ m)).1 = (2 : hc.Corner) ^ m
      rw [map_pow, map_ofNat]; rfl
    rw [← hfst]
    apply Subtype.ext
    rw [hc.val_compress, IsIdempotentElem.Corner.val_zero]
    calc c * (2 : R) ^ m * c = (b : R) * (((3 : R) ^ m * (2 : R) ^ m) * c) := by
          simp only [c, mul_assoc]
      _ = (b : R) * (((2 : R) ^ m * (3 : R) ^ m) * c) := by
          rw [((Commute.ofNat_left 2 (3 : R)).pow_left m |>.pow_right m).eq]
      _ = 0 := by rw [h23m, zero_mul, mul_zero]
  have h3R2 : (3 : hc.one_sub.Corner) ^ m = 0 := by
    have hsnd : hc.one_sub.compress ((3 : R) ^ m) = (3 : hc.one_sub.Corner) ^ m := by
      change (eqv ((3 : R) ^ m)).2 = (3 : hc.one_sub.Corner) ^ m
      rw [map_pow, map_ofNat]; rfl
    rw [← hsnd]
    apply Subtype.ext
    rw [hc.one_sub.val_compress, IsIdempotentElem.Corner.val_zero, h1c]
    calc ((a : R) * (2 : R) ^ m) * (3 : R) ^ m * ((a : R) * (2 : R) ^ m)
        = (a : R) * ((2 : R) ^ m * (3 : R) ^ m) * ((a : R) * (2 : R) ^ m) := by
          simp only [mul_assoc]
      _ = 0 := by rw [h23m, mul_zero, zero_mul]
  have h3nil_R2 : IsNilpotent (3 : hc.one_sub.Corner) := ⟨m, h3R2⟩
  have h2u_R2 : IsUnit (2 : hc.one_sub.Corner) := by
    have heq : -(1 - (3 : hc.one_sub.Corner)) = 2 := by norm_num
    exact heq ▸ h3nil_R2.isUnit_one_sub.neg
  have hnt_R1 : Nontrivial hc.Corner := by
    rcases subsingleton_or_nontrivial hc.Corner with hsub1 | hnt1
    · exfalso
      have h2u_R1 : IsUnit (2 : hc.Corner) := Subsingleton.elim (2 : hc.Corner) 1 ▸ isUnit_one
      have h2u_prod : IsUnit (eqv (2 : R)) := by
        rw [map_ofNat]
        exact Prod.isUnit_iff.mpr ⟨h2u_R1, h2u_R2⟩
      exact h2 (by simpa using h2u_prod.map eqv.symm.toRingHom)
    · exact hnt1
  refine ⟨hc.Corner, hc.one_sub.Corner, inferInstance, inferInstance, eqv, hnt_R1,
    ⟨m, h2R1⟩, h3nil_R2, fun hsub2 ↦ ⟨m, eqv.injective ?_⟩⟩
  rw [map_pow, map_ofNat, map_zero]
  exact Prod.ext h2R1 (@Subsingleton.elim _ hsub2 _ _)

private theorem two_mem_jacobson_of_isNilpotent_two {R : Type*} [Ring R]
    (h2 : IsNilpotent (2 : R)) : (2 : R) ∈ Ring.jacobson R :=
  TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
    (Commute.ofNat_left 2 y).symm.isNilpotent_mul_left h2

private theorem isNilCleanRing_of_isWeaklyNilCleanRing_of_isNilpotent_two {R : Type*} [Ring R]
    [IsWeaklyNilCleanRing R] (h2 : IsNilpotent (2 : R)) : Ring.IsNilCleanRing R where
  isNilCleanElement a := by
    have h2J : (2 : R) ∈ Ring.jacobson R := two_mem_jacobson_of_isNilpotent_two h2
    obtain ⟨e, he, hsub | hadd⟩ := IsWeaklyNilCleanRing.isWeaklyNilCleanElem a
    · exact ⟨e, a - e, he, hsub, (add_sub_cancel e a).symm⟩
    · have h2e : -(2 * e) ∈ Ring.jacobson R :=
        (Ring.jacobson R).neg_mem ((Ring.jacobson R).mul_mem_right e h2J)
      have hnil : IsNilpotent (a - e) := by
        have heq : (a + e) + -(2 * e) = a - e := by rw [two_mul]; abel
        exact heq ▸ isNilpotent_add_of_mem_jacobson hadd h2e
      exact ⟨e, a - e, he, hnil, (add_sub_cancel e a).symm⟩

/-- For any ring `R` in which `2` is not a unit, `R` is GWNC if and only if either `R` is GNC or
`R` is weakly nil-clean. -/
theorem isGWNCRing_iff_isGNCRing_or_isWeaklyNilCleanRing_of_not_isUnit_two {R : Type u} [Ring R]
    (h2 : ¬ IsUnit (2 : R)) :
    IsGWNCRing R ↔ IsGNCRing R ∨ IsWeaklyNilCleanRing R := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · rcases isUnit_two_or_isNilpotent_two_or_six_of_isGWNCRing (R := R) with h2u | h2nil | h6nil
    · exact absurd h2u h2
    · exact Or.inl ((isGWNCRing_iff_isGNCRing_of_two_mem_jacobson
        (two_mem_jacobson_of_isNilpotent_two h2nil)).mp inferInstance)
    · obtain ⟨R₁, R₂, _, _, eqv, hnt1, h2R1, _, hsub2_imp⟩ :=
        exists_prod_split_of_isNilpotent_six h2 h6nil
      rcases subsingleton_or_nontrivial R₂ with hsub2 | hnt2
      · exact Or.inl ((isGWNCRing_iff_isGNCRing_of_two_mem_jacobson
          (two_mem_jacobson_of_isNilpotent_two (hsub2_imp hsub2))).mp inferInstance)
      · have hprod_gwnc : IsGWNCRing (R₁ × R₂) :=
          (isGWNCRing_iff_of_ringEquiv eqv).mp inferInstance
        obtain ⟨hwnc1, hwnc2⟩ :=
          @isWeaklyNilCleanRing_of_isGWNCRing_prod R₁ R₂ _ _ hnt1 hnt2 hprod_gwnc
        have hnc1 : Ring.IsNilCleanRing R₁ :=
          @isNilCleanRing_of_isWeaklyNilCleanRing_of_isNilpotent_two R₁ _ hwnc1 h2R1
        have hwnc_prod : IsWeaklyNilCleanRing (R₁ × R₂) :=
          @isWeaklyNilCleanRing_prod_of_isNilCleanRing_left R₁ R₂ _ _ hnc1 hwnc2
        exact Or.inr ((isWeaklyNilCleanRing_iff_of_ringEquiv eqv).mpr hwnc_prod)
  · rcases h with _ | _ <;> exact inferInstance

end TwoAndSixSplitting

/-! ### Characterization of IU Rings (Chen–Sheibani) -/

section IURings

/-- A ring `R` is an IU ring (every element or its negation is the sum of an involution and a
unipotent element) if and only if `R` is weakly nil-clean and `2` is a unit in `R`. -/
theorem isIURing_iff_isWeaklyNilCleanRing_and_isUnit_two {R : Type*} [Ring R] :
    IsIURing R ↔ IsWeaklyNilCleanRing R ∧ IsUnit (2 : R) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, h2⟩ ↦ ⟨fun a ↦ ?_⟩⟩
  · have h2 : IsUnit (2 : R) := by
      rcases subsingleton_or_nontrivial R with hsub | hnt
      · exact Subsingleton.elim (2 : R) 1 ▸ isUnit_one
      · rcases IsIURing.exists_involution_unipotent (1 : R) with
          ⟨v, u, hv, ⟨n, hn, rfl⟩, h1⟩ | ⟨v, u, hv, ⟨n, hn, rfl⟩, hm1⟩
        · exfalso
          have hvn : v = -n := by
            have h0 : v + n = 0 := by
              calc v + n = (v + (1 + n)) - 1 := by abel
                _ = 0 := by rw [← h1, sub_self]
            exact eq_neg_of_add_eq_zero_left h0
          obtain ⟨k, hk⟩ := hvn ▸ hn.neg
          have hvu : IsUnit v := isUnit_iff_exists.mpr ⟨v, sq v ▸ hv, sq v ▸ hv⟩
          exact not_isUnit_zero (hk ▸ hvu.pow k)
        · have h2n_eq : (2 : R) + n = -v := by
            calc (2 : R) + n = 1 - (-1) + n := by rw [← one_add_one_eq_two]; noncomm_ring
              _ = 1 - (v + (1 + n)) + n := by rw [hm1]
              _ = -v := by abel
          have h2n_sq : ((2 : R) + n) * ((2 : R) + n) = 1 := by
            rw [h2n_eq, neg_mul_neg, ← sq, hv]
          have h2n_unit : IsUnit ((2 : R) + n) := isUnit_iff_exists.mpr ⟨2 + n, h2n_sq, h2n_sq⟩
          have hcomm : Commute ((2 : R) + n) (-n) :=
            ((Commute.ofNat_left 2 n).add_left (Commute.refl n)).neg_right
          have h2_sum : (2 : R) = ((2 : R) + n) + (-n) := by abel
          exact h2_sum ▸ hn.neg.isUnit_add_left_of_commute h2n_unit hcomm.symm
    refine ⟨⟨fun b ↦ ?_⟩, h2⟩
    obtain ⟨u₂, hu₂⟩ := h2
    have hcomm_u2inv : ∀ x : R, Commute (↑u₂⁻¹ : R) x := fun x ↦
      (hu₂.symm ▸ Commute.ofNat_left 2 x).units_inv_left
    have hhalf_two : (↑u₂⁻¹ : R) * 2 = 1 := hu₂ ▸ u₂.inv_mul
    have hidem_of_inv : ∀ v : R, IsInvolutionElem v → IsIdempotentElem ((↑u₂⁻¹ : R) * (v + 1)) :=
      fun v hv ↦ by
        rw [IsIdempotentElem]
        have hv1 : (v + 1) * (v + 1) = 2 * (v + 1) := by
          calc (v + 1) * (v + 1) = v ^ 2 + 2 * v + 1 := by rw [sq]; noncomm_ring
            _ = 2 * (v + 1) := by rw [isInvolutionElem_iff.mp hv]; noncomm_ring
        calc ((↑u₂⁻¹ : R) * (v + 1)) * ((↑u₂⁻¹ : R) * (v + 1))
            = (↑u₂⁻¹ : R) * (((v + 1) * (↑u₂⁻¹ : R)) * (v + 1)) := by simp only [mul_assoc]
          _ = (↑u₂⁻¹ : R) * ((↑u₂⁻¹ : R) * ((v + 1) * (v + 1))) := by
              rw [← (hcomm_u2inv (v + 1)).eq, mul_assoc (↑u₂⁻¹ : R) (v + 1) (v + 1)]
          _ = (↑u₂⁻¹ : R) * (((↑u₂⁻¹ : R) * 2) * (v + 1)) := by rw [hv1, mul_assoc]
          _ = (↑u₂⁻¹ : R) * (v + 1) := by rw [hhalf_two, one_mul]
    rcases IsIURing.exists_involution_unipotent (2 * b) with
      ⟨v, u, hv, ⟨n, hn, rfl⟩, hpos⟩ | ⟨v, u, hv, ⟨n, hn, rfl⟩, hneg⟩
    · refine ⟨(↑u₂⁻¹ : R) * (v + 1), hidem_of_inv v hv, Or.inl ?_⟩
      have hdiff : b - (↑u₂⁻¹ : R) * (v + 1) = (↑u₂⁻¹ : R) * n := by
        calc b - (↑u₂⁻¹ : R) * (v + 1)
            = ((↑u₂⁻¹ : R) * 2) * b - (↑u₂⁻¹ : R) * (v + 1) := by rw [hhalf_two, one_mul]
          _ = (↑u₂⁻¹ : R) * (2 * b - (v + 1)) := by rw [mul_assoc, mul_sub]
          _ = (↑u₂⁻¹ : R) * n := by rw [hpos]; congr 1; abel
      exact hdiff ▸ (hcomm_u2inv n).isNilpotent_mul_left hn
    · refine ⟨(↑u₂⁻¹ : R) * (v + 1), hidem_of_inv v hv, Or.inr ?_⟩
      have hsum : b + (↑u₂⁻¹ : R) * (v + 1) = -((↑u₂⁻¹ : R) * n) := by
        calc b + (↑u₂⁻¹ : R) * (v + 1)
            = ((↑u₂⁻¹ : R) * 2) * b + (↑u₂⁻¹ : R) * (v + 1) := by rw [hhalf_two, one_mul]
          _ = (↑u₂⁻¹ : R) * (-(2 * b) - (v + 1)) * (-1) := by noncomm_ring
          _ = -((↑u₂⁻¹ : R) * n) := by
              rw [hneg]
              have hsub : (v + (1 + n)) - (v + 1) = n := by abel
              rw [hsub]
              noncomm_ring
      exact hsum ▸ ((hcomm_u2inv n).isNilpotent_mul_left hn).neg
  · obtain ⟨u₂, hu₂⟩ := h2
    have ha_eq : a = 2 * ((↑u₂⁻¹ : R) * a) := by
      calc a = ((u₂ : R) * (↑u₂⁻¹ : R)) * a := by rw [u₂.mul_inv, one_mul]
        _ = 2 * ((↑u₂⁻¹ : R) * a) := by rw [hu₂, mul_assoc]
    have hinv_of_idem : ∀ e : R, IsIdempotentElem e → IsInvolutionElem (2 * e - 1) :=
      fun e he ↦ by
        rw [isInvolutionElem_iff, sq]
        calc (2 * e - 1) * (2 * e - 1) = 4 * (e * e) - 4 * e + 1 := by noncomm_ring
          _ = 1 := by rw [he.eq]; noncomm_ring
    obtain ⟨q, e, hq, he, hdecomp | hdecomp⟩ :=
      isWeaklyNilCleanElem_iff_exists_nilpotent.mp
        (IsWeaklyNilCleanRing.isWeaklyNilCleanElem ((↑u₂⁻¹ : R) * a))
    · refine Or.inl ⟨2 * e - 1, 1 + 2 * q, hinv_of_idem e he,
        ⟨2 * q, (Commute.ofNat_left 2 q).isNilpotent_mul_left hq, rfl⟩, ?_⟩
      rw [ha_eq, hdecomp]
      noncomm_ring
    · refine Or.inr ⟨2 * e - 1, 1 + -(2 * q), hinv_of_idem e he,
        ⟨-(2 * q), ((Commute.ofNat_left 2 q).isNilpotent_mul_left hq).neg, rfl⟩, ?_⟩
      rw [ha_eq, hdecomp]
      noncomm_ring

end IURings

/-! ### GWNC Group Rings over Non-Trivial Abelian Groups -/

section AbelianGroupRings

private theorem nontrivial_quotient_span_natCast_of_isNilpotent {R : Type*} [Ring R] [Nontrivial R]
    {p : ℕ} (hp : IsNilpotent (p : R)) :
    Nontrivial (R ⧸ Ideal.span ({(p : R)} : Set R)) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  have h1 : (1 : R) ∈ Ideal.span ({(p : R)} : Set R) := htop ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h1
  rw [smul_eq_mul] at ha
  obtain ⟨k, hk⟩ := hp
  have h10 : (1 : R) = 0 := by
    calc (1 : R) = 1 ^ k := (one_pow k).symm
      _ = (a * (p : R)) ^ k := by rw [ha]
      _ = a ^ k * (p : R) ^ k := (commute_natCast_left p a).symm.mul_pow k
      _ = 0 := by rw [hk, mul_zero]
  exact one_ne_zero h10

private theorem isPGroup_two_of_charTwo_isGNCRing {S G : Type*} [Ring S] [Nontrivial S]
    (hchar2 : (2 : S) = 0) [CommGroup G] [IsGNCRing (MonoidAlgebra S G)] :
    IsPGroup 2 G := fun g ↦ by
  classical
  let u : MonoidAlgebra S G := MonoidAlgebra.single g (1 : S)
  have hu_comm : ∀ x : MonoidAlgebra S G, Commute u x :=
    MonoidAlgebra.single_commute (fun m' ↦ Commute.all g m') (fun r' ↦ Commute.one_left r')
  have hnu : ¬ IsUnit (1 + u) := fun hu ↦ by
    have haug : MonoidAlgebra.augmentation S G (1 + u) = 0 := by
      rw [map_add, map_one, MonoidAlgebra.augmentation_single, one_add_one_eq_two, hchar2]
    exact not_isUnit_zero (haug ▸ hu.map (MonoidAlgebra.augmentation S G))
  obtain ⟨e, q, he, ⟨m, hm⟩, h1u⟩ := IsGNCRing.isNilCleanElement_of_not_isUnit hnu
  have hcomm_1u_e : Commute (1 + u) e := (Commute.one_left e).add_left (hu_comm e)
  have hcomm_eq : Commute e q := by
    have hq_eq : q = (1 + u) - e := eq_sub_of_add_eq' h1u.symm
    exact hq_eq ▸ hcomm_1u_e.symm.sub_right (Commute.refl e)
  have heu_eq_eq : e * u = e * q := by
    have hmul := congrArg (e * ·) h1u
    rw [mul_add, mul_one, mul_add, he.eq] at hmul
    exact add_left_cancel hmul
  let k : ℕ := max m 1
  have hqk : q ^ k = 0 := pow_eq_zero_of_le (le_max_left m 1) hm
  have hek : e ^ k = e := by
    have hk1 : k = (k - 1) + 1 := by omega
    exact hk1 ▸ he.pow_succ_eq (k - 1)
  have heuk0 : e * u ^ k = 0 := by
    calc e * u ^ k = e ^ k * u ^ k := by rw [hek]
      _ = (e * u) ^ k := ((hu_comm e).symm.mul_pow k).symm
      _ = (e * q) ^ k := by rw [heu_eq_eq]
      _ = e ^ k * q ^ k := hcomm_eq.mul_pow k
      _ = 0 := by rw [hqk, mul_zero]
  have huk_inv : u ^ k * MonoidAlgebra.single (g⁻¹ ^ k) (1 : S) = 1 := by
    rw [MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, mul_one,
      ← mul_pow, mul_inv_cancel, one_pow, MonoidAlgebra.one_def]
  have he0 : e = 0 := by
    calc e = e * (u ^ k * MonoidAlgebra.single (g⁻¹ ^ k) (1 : S)) := by rw [huk_inv, mul_one]
      _ = (e * u ^ k) * MonoidAlgebra.single (g⁻¹ ^ k) (1 : S) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [heuk0, zero_mul]
  rw [he0, zero_add] at h1u
  have h1u_pow : (u + 1) ^ (2 ^ k) = 0 := by
    rw [add_comm, h1u]
    exact pow_eq_zero_of_le Nat.lt_two_pow_self.le hqk
  have hchar2_alg : ((2 : ℕ) : MonoidAlgebra S G) = 0 := by
    rw [MonoidAlgebra.natCast_def, Nat.cast_ofNat, hchar2, MonoidAlgebra.single_zero]
  rw [add_one_pow_prime_pow_of_natCast_eq_zero Nat.prime_two hchar2_alg u k,
    MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.one_def] at h1u_pow
  refine ⟨k, ?_⟩
  by_contra hne
  have hcoeff :
      (MonoidAlgebra.single (g ^ (2 ^ k)) (1 : S) + MonoidAlgebra.single 1 1).coeff 1 = 0 := by
    rw [h1u_pow]; rfl
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_add] at hcoeff
  exact one_ne_zero hcoeff

private theorem isPGroup_two_of_isNilpotent_two_of_isWeaklyNilCleanRing {T G : Type*} [Ring T]
    [Nontrivial T] (h2 : IsNilpotent (2 : T)) [CommGroup G]
    [IsWeaklyNilCleanRing (MonoidAlgebra T G)] :
    IsPGroup 2 G := by
  let I : Ideal T := Ideal.span ({((2 : ℕ) : T)} : Set T)
  have h2cast : ((2 : ℕ) : T) = (2 : T) := Nat.cast_ofNat
  have _ : Nontrivial (T ⧸ I) := nontrivial_quotient_span_natCast_of_isNilpotent (h2cast.symm ▸ h2)
  have hchar2 : (2 : T ⧸ I) = 0 := by
    rw [← Nat.cast_ofNat, ← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton ((2 : ℕ) : T))
  have hwnc : IsWeaklyNilCleanRing (MonoidAlgebra (T ⧸ I) G) :=
    IsWeaklyNilCleanRing.of_surjective (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I))
      (mapRingHom_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)
  have h2alg : (2 : MonoidAlgebra (T ⧸ I) G) = 0 := by
    rw [MonoidAlgebra.ofNat_def, hchar2, MonoidAlgebra.single_zero]
  have h2J : (2 : MonoidAlgebra (T ⧸ I) G) ∈ Ring.jacobson (MonoidAlgebra (T ⧸ I) G) :=
    h2alg ▸ (Ring.jacobson _).zero_mem
  have hgnc : IsGNCRing (MonoidAlgebra (T ⧸ I) G) :=
    (isGWNCRing_iff_isGNCRing_of_two_mem_jacobson h2J).mp inferInstance
  exact isPGroup_two_of_charTwo_isGNCRing hchar2

private theorem isPGroup_three_of_charThree_isWeaklyNilCleanRing {S G : Type*} [Ring S]
    [Nontrivial S] (hchar3 : (3 : S) = 0) [CommGroup G]
    [IsWeaklyNilCleanRing (MonoidAlgebra S G)] :
    IsPGroup 3 G := fun g ↦ by
  classical
  let u : MonoidAlgebra S G := MonoidAlgebra.single g (1 : S)
  have hu_comm : ∀ x : MonoidAlgebra S G, Commute u x :=
    MonoidAlgebra.single_commute (fun m' ↦ Commute.all g m') (fun r' ↦ Commute.one_left r')
  have hu_unit : IsUnit u := isUnit_iff_exists.mpr
    ⟨MonoidAlgebra.single g⁻¹ 1,
      by rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, MonoidAlgebra.one_def],
      by rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]⟩
  have hchar3_alg : ((3 : ℕ) : MonoidAlgebra S G) = 0 := by
    rw [MonoidAlgebra.natCast_def, Nat.cast_ofNat, hchar3, MonoidAlgebra.single_zero]
  have hpow3_ge : ∀ k : ℕ, k ≤ 3 ^ k := fun k ↦
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) k)
  obtain ⟨q, e, hq, he, hpos | hneg⟩ :=
    isWeaklyNilCleanElem_iff_exists_nilpotent.mp (IsWeaklyNilCleanRing.isWeaklyNilCleanElem u)
  · have hcomm_eq : Commute e q := by
      have hq_eq : q = u - e := (sub_eq_of_eq_add hpos).symm
      exact hq_eq ▸ (hu_comm e).symm.sub_right (Commute.refl e)
    have hsnc : Ring.IsStronglyNilCleanElement u := ⟨e, q, he, hq, hcomm_eq, add_comm q e ▸ hpos⟩
    obtain ⟨n, ⟨k, hk⟩, hun⟩ :=
      (Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hu_unit).mp hsnc
    have hu1_pow : (u - 1) ^ (3 ^ k) = 0 := by
      have hu1_eq : u - 1 = n := sub_eq_of_eq_add' hun
      exact hu1_eq ▸ pow_eq_zero_of_le (hpow3_ge k) hk
    rw [sub_one_pow_prime_pow_of_natCast_eq_zero Nat.prime_three hchar3_alg u k,
      MonoidAlgebra.single_pow, one_pow, sub_eq_zero, MonoidAlgebra.one_def] at hu1_pow
    exact ⟨k, MonoidAlgebra.of_injective (by simpa using hu1_pow)⟩
  · exfalso
    have hcomm_enegq : Commute e (-q) := by
      have hq_eq : q = u + e := eq_add_of_sub_eq hneg.symm
      exact (hq_eq ▸ ((hu_comm e).symm.add_right (Commute.refl e))).neg_right
    have hsnc : Ring.IsStronglyNilCleanElement (-u) :=
      ⟨e, -q, he, hq.neg, hcomm_enegq, by rw [hneg]; abel⟩
    obtain ⟨n, ⟨k, hk⟩, hnegu⟩ :=
      (Ring.isStronglyNilCleanElement_iff_isUnipotentElement_of_isUnit hu_unit.neg).mp hsnc
    have hu1_pow : (u + 1) ^ (3 ^ k) = 0 := by
      have hu1_eq : u + 1 = -n := by
        calc u + 1 = -(-u) + 1 := by rw [neg_neg]
          _ = -(1 + n) + 1 := by rw [hnegu]
          _ = -n := by abel
      exact hu1_eq ▸ pow_eq_zero_of_le (hpow3_ge k) ((neg_pow n k).trans (by rw [hk, mul_zero]))
    rw [add_one_pow_prime_pow_of_natCast_eq_zero Nat.prime_three hchar3_alg u k,
      MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.one_def] at hu1_pow
    have hcoeff :
        (MonoidAlgebra.single (g ^ (3 ^ k)) (1 : S) + MonoidAlgebra.single 1 1).coeff 1 = 0 := by
      rw [hu1_pow]; rfl
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_apply] at hcoeff
    split_ifs at hcoeff with hg1
    · rw [one_add_one_eq_two] at hcoeff
      have h10 : (1 : S) = 0 := by
        calc (1 : S) = (3 : S) - (2 : S) := by norm_num
          _ = 0 := by rw [hchar3, hcoeff, sub_self]
      exact one_ne_zero h10
    · rw [zero_add] at hcoeff
      exact one_ne_zero hcoeff

private theorem isNilpotent_two_of_isGNCRing_of_not_isUnit_two {R : Type*} [Ring R] [IsGNCRing R]
    (h2 : ¬ IsUnit (2 : R)) : IsNilpotent (2 : R) := by
  obtain ⟨e, q, he, hq, h2eq⟩ := IsGNCRing.isNilCleanElement_of_not_isUnit h2
  have hq_eq : q = 2 - e := eq_sub_of_add_eq' h2eq.symm
  have he_mul : e * (1 - q) = 0 := by
    rw [hq_eq]
    calc e * (1 - (2 - e)) = e * e - e := by rw [← one_add_one_eq_two]; noncomm_ring
      _ = 0 := by rw [he.eq, sub_self]
  obtain ⟨u, hu⟩ := hq.isUnit_one_sub
  have he0 : e = 0 := by
    calc e = e * ((u : R) * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
      _ = (e * (1 - q)) * ↑u⁻¹ := by rw [hu, mul_assoc]
      _ = 0 := by rw [he_mul, zero_mul]
  rw [he0, zero_add] at h2eq
  exact h2eq ▸ hq

/-- If `R` is a ring in which `2` is not a unit and `G` is a non-trivial abelian group such that
the group ring `MonoidAlgebra R G` is GWNC, then `G` is a $2$-group and `(2 : R)` is nilpotent. -/
theorem isPGroup_two_and_isNilpotent_two_of_isGWNCRing_monoidAlgebra {R : Type u} {G : Type v}
    [Ring R] (h2 : ¬ IsUnit (2 : R)) [CommGroup G] [Nontrivial G]
    [IsGWNCRing (MonoidAlgebra R G)] :
    IsPGroup 2 G ∧ IsNilpotent (2 : R) := by
  have _ : Nontrivial R := by
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · exact absurd (Subsingleton.elim (2 : R) 1 ▸ isUnit_one) h2
    · exact hnt
  have h2_alg : ¬ IsUnit (2 : MonoidAlgebra R G) := fun hu ↦ by
    have huR := hu.map (MonoidAlgebra.augmentation R G)
    rw [map_ofNat] at huR
    exact h2 huR
  rcases (isGWNCRing_iff_isGNCRing_or_isWeaklyNilCleanRing_of_not_isUnit_two h2_alg).mp
      inferInstance with hgnc_alg | hwnc_alg
  · have hgnc_R : IsGNCRing R := isGNCRing_of_isGNCRing_monoidAlgebra (M := G)
    have h2nil : IsNilpotent (2 : R) := isNilpotent_two_of_isGNCRing_of_not_isUnit_two h2
    let I : Ideal R := Ideal.span ({((2 : ℕ) : R)} : Set R)
    have h2cast : ((2 : ℕ) : R) = (2 : R) := Nat.cast_ofNat
    have _ : Nontrivial (R ⧸ I) :=
      nontrivial_quotient_span_natCast_of_isNilpotent (h2cast.symm ▸ h2nil)
    have hchar2 : (2 : R ⧸ I) = 0 := by
      rw [← Nat.cast_ofNat, ← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton ((2 : ℕ) : R))
    have hgnc_S : IsGNCRing (MonoidAlgebra (R ⧸ I) G) :=
      IsGNCRing.of_surjective (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I))
        (mapRingHom_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)
    exact ⟨isPGroup_two_of_charTwo_isGNCRing hchar2, h2nil⟩
  · have _ : IsGWNCRing R := isGWNCRing_of_isGWNCRing_monoidAlgebra (G := G)
    rcases isUnit_two_or_isNilpotent_two_or_six_of_isGWNCRing (R := R) with h2u | h2nil | h6nil
    · exact absurd h2u h2
    · exact ⟨isPGroup_two_of_isNilpotent_two_of_isWeaklyNilCleanRing h2nil, h2nil⟩
    · obtain ⟨R₁, R₂, _, _, eqv, hnt1, h2R1, h3R2, hsub2_imp⟩ :=
        exists_prod_split_of_isNilpotent_six h2 h6nil
      rcases subsingleton_or_nontrivial R₂ with hsub2 | hnt2
      · have h2nil : IsNilpotent (2 : R) := hsub2_imp hsub2
        exact ⟨isPGroup_two_of_isNilpotent_two_of_isWeaklyNilCleanRing h2nil, h2nil⟩
      · exfalso
        let φ₁ : R →+* R₁ := (RingHom.fst R₁ R₂).comp eqv.toRingHom
        have hφ₁ : Function.Surjective φ₁ := Prod.fst_surjective.comp eqv.surjective
        have hwnc1 : IsWeaklyNilCleanRing (MonoidAlgebra R₁ G) :=
          IsWeaklyNilCleanRing.of_surjective (MonoidAlgebra.mapRingHom G φ₁)
            (mapRingHom_surjective φ₁ hφ₁)
        have hP2 : IsPGroup 2 G :=
          @isPGroup_two_of_isNilpotent_two_of_isWeaklyNilCleanRing R₁ G _ hnt1 h2R1 _ hwnc1
        let φ₂ : R →+* R₂ := (RingHom.snd R₁ R₂).comp eqv.toRingHom
        have hφ₂ : Function.Surjective φ₂ := Prod.snd_surjective.comp eqv.surjective
        have hwnc2 : IsWeaklyNilCleanRing (MonoidAlgebra R₂ G) :=
          IsWeaklyNilCleanRing.of_surjective (MonoidAlgebra.mapRingHom G φ₂)
            (mapRingHom_surjective φ₂ hφ₂)
        let J : Ideal R₂ := Ideal.span ({((3 : ℕ) : R₂)} : Set R₂)
        have h3cast : ((3 : ℕ) : R₂) = (3 : R₂) := Nat.cast_ofNat
        have _ : Nontrivial (R₂ ⧸ J) :=
          @nontrivial_quotient_span_natCast_of_isNilpotent R₂ _ hnt2 3 (h3cast.symm ▸ h3R2)
        have hchar3 : (3 : R₂ ⧸ J) = 0 := by
          rw [← Nat.cast_ofNat, ← map_natCast (Ideal.Quotient.mk J),
            Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Set.mem_singleton ((3 : ℕ) : R₂))
        have hwnc_S2 : IsWeaklyNilCleanRing (MonoidAlgebra (R₂ ⧸ J) G) :=
          IsWeaklyNilCleanRing.of_surjective (MonoidAlgebra.mapRingHom G (Ideal.Quotient.mk J))
            (mapRingHom_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective)
        have hP3 : IsPGroup 3 G :=
          @isPGroup_three_of_charThree_isWeaklyNilCleanRing (R₂ ⧸ J) G _ _ hchar3 _ hwnc_S2
        obtain ⟨g, hg⟩ := exists_ne (1 : G)
        have hdisj :=
          IsPGroup.disjoint_of_coprime (hP2.to_subgroup ⊤) (hP3.to_subgroup ⊤) (by decide)
        exact hg (Subgroup.disjoint_def.mp hdisj (Subgroup.mem_top g) (Subgroup.mem_top g))

/-- Over any ring `R` in which `2` is not a unit and any non-trivial abelian group `G`, the group
ring `MonoidAlgebra R G` is GWNC if and only if `R` is GWNC, `G` is a $2$-group, and `(2 : R)` is
nilpotent. -/
theorem isGWNCRing_monoidAlgebra_commGroup_iff {R G : Type*} [Ring R] (h2 : ¬ IsUnit (2 : R))
    [CommGroup G] [Nontrivial G] :
    IsGWNCRing (MonoidAlgebra R G) ↔ IsGWNCRing R ∧ IsPGroup 2 G ∧ IsNilpotent (2 : R) := by
  refine ⟨fun _ ↦ ⟨isGWNCRing_of_isGWNCRing_monoidAlgebra (G := G),
    isPGroup_two_and_isNilpotent_two_of_isGWNCRing_monoidAlgebra h2⟩,
    fun ⟨_, hP2, h2nil⟩ ↦ ?_⟩
  have hlf : TauCeti.Group.IsLocallyFinite G :=
    TauCeti.Group.isLocallyFinite_iff_isMulTorsion.mpr (hP2.isOfFinOrder two_ne_zero)
  exact isGWNCRing_monoidAlgebra_of_isPGroup Nat.prime_two h2nil hP2

end AbelianGroupRings

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness on `R = ZMod 4` and `G = Multiplicative (ZMod 2)` simultaneously
inhabiting all hypotheses and conclusions of the abelian GWNC group-ring theorem:
`¬ IsUnit (2 : ZMod 4)`, `Nontrivial (Multiplicative (ZMod 2))`,
`IsGWNCRing (MonoidAlgebra (ZMod 4) (Multiplicative (ZMod 2)))`,
`IsPGroup 2 (Multiplicative (ZMod 2))`, and `IsNilpotent (2 : ZMod 4)`. -/
theorem nonvacuity_groupRing_zmod_four_c2 :
    ¬ IsUnit (2 : ZMod 4) ∧
      Nontrivial (Multiplicative (ZMod 2)) ∧
      IsGWNCRing (MonoidAlgebra (ZMod 4) (Multiplicative (ZMod 2))) ∧
      IsPGroup 2 (Multiplicative (ZMod 2)) ∧
      IsNilpotent (2 : ZMod 4) := by
  have h2nu : ¬ IsUnit (2 : ZMod 4) := by decide
  have hnt : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have _ : Ring.IsStronglyNilCleanRing (ZMod 4) := Ring.isStronglyNilCleanRing_zmod_four.2
  have h2nil : IsNilpotent (2 : ZMod 4) := ⟨2, by decide⟩
  have hP2 : IsPGroup 2 (Multiplicative (ZMod 2)) := ZModModule.isPGroup_multiplicative 2 (ZMod 2)
  exact ⟨h2nu, hnt, isGWNCRing_monoidAlgebra_of_isPGroup Nat.prime_two h2nil hP2, hP2, h2nil⟩

/-- Concrete odd-prime non-vacuity witness on `R = ZMod 9` and `G = Multiplicative (ZMod 3)`
showing that when `2` is a unit in `R`, a group ring over a non-trivial $3$-group can be GWNC:
`IsUnit (2 : ZMod 9)`, `Nontrivial (Multiplicative (ZMod 3))`,
`IsGWNCRing (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 3)))`,
`IsPGroup 3 (Multiplicative (ZMod 3))`, and `IsNilpotent (3 : ZMod 9)`. -/
theorem nonvacuity_groupRing_zmod_nine_c3 :
    IsUnit (2 : ZMod 9) ∧
      Nontrivial (Multiplicative (ZMod 3)) ∧
      IsGWNCRing (MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 3))) ∧
      IsPGroup 3 (Multiplicative (ZMod 3)) ∧
      IsNilpotent (3 : ZMod 9) := by
  have h2u : IsUnit (2 : ZMod 9) := by decide
  have hnt : Nontrivial (Multiplicative (ZMod 3)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hgwnc_R : IsGWNCRing (ZMod 9) := ⟨fun a ha ↦ by
    fin_cases a
    · exact ⟨0, IsIdempotentElem.zero, Or.inl ⟨1, by decide⟩⟩
    · exact absurd (by decide : IsUnit (1 : ZMod 9)) ha
    · exact absurd (by decide : IsUnit (2 : ZMod 9)) ha
    · exact ⟨0, IsIdempotentElem.zero, Or.inl ⟨2, by decide⟩⟩
    · exact absurd (by decide : IsUnit (4 : ZMod 9)) ha
    · exact absurd (by decide : IsUnit (5 : ZMod 9)) ha
    · exact ⟨0, IsIdempotentElem.zero, Or.inl ⟨2, by decide⟩⟩
    · exact absurd (by decide : IsUnit (7 : ZMod 9)) ha
    · exact absurd (by decide : IsUnit (8 : ZMod 9)) ha⟩
  have h3nil : IsNilpotent (3 : ZMod 9) := ⟨2, by decide⟩
  have hP3 : IsPGroup 3 (Multiplicative (ZMod 3)) := ZModModule.isPGroup_multiplicative 3 (ZMod 3)
  exact ⟨h2u, hnt, isGWNCRing_monoidAlgebra_of_isPGroup Nat.prime_three h3nil hP3, hP3, h3nil⟩

end NonVacuity

/-! ### Uniquely Nil-Clean Elements and Uniquely Weakly Nil-Clean Rings -/

section UniquelyWeaklyNilClean

/-- An element `a` of a ring `R` is *uniquely nil-clean* if there exists a unique idempotent
`e : R` such that `a - e` is nilpotent. -/
def IsUniquelyNilCleanElement {R : Type*} [Ring R] (a : R) : Prop :=
  ∃! e : R, IsIdempotentElem e ∧ IsNilpotent (a - e)

/-- Definitional unfolding of `IsUniquelyNilCleanElement`. -/
theorem isUniquelyNilCleanElement_def {R : Type*} [Ring R] (a : R) :
    IsUniquelyNilCleanElement a = (∃! e : R, IsIdempotentElem e ∧ IsNilpotent (a - e)) :=
  rfl

/-- Characterization of `IsUniquelyNilCleanElement`. -/
@[simp, grind =]
theorem isUniquelyNilCleanElement_iff {R : Type*} [Ring R] {a : R} :
    IsUniquelyNilCleanElement a ↔ ∃! e : R, IsIdempotentElem e ∧ IsNilpotent (a - e) :=
  Iff.rfl

/-- Every uniquely nil-clean element is nil-clean. -/
theorem IsUniquelyNilCleanElement.isNilCleanElement {R : Type*} [Ring R] {a : R}
    (ha : IsUniquelyNilCleanElement a) : Ring.IsNilCleanElement a := by
  obtain ⟨e, ⟨he, hn⟩, _⟩ := ha
  exact ⟨e, a - e, he, hn, (add_sub_cancel e a).symm⟩

/-- Equivalence between `IsUniquelyNilCleanElement a` and the existence of a unique pair
`(e, n) : R × R` with `e` idempotent, `n` nilpotent, and `a = e + n`. -/
theorem isUniquelyNilCleanElement_iff_existsUnique_prod {R : Type*} [Ring R] {a : R} :
    IsUniquelyNilCleanElement a ↔
      ∃! p : R × R, IsIdempotentElem p.1 ∧ IsNilpotent p.2 ∧ a = p.1 + p.2 := by
  refine ⟨fun ⟨e, ⟨he, hnil⟩, huniq⟩ ↦ ?_, fun ⟨⟨e, n⟩, ⟨he, hn, ha⟩, huniq⟩ ↦ ?_⟩
  · refine ⟨(e, a - e), ⟨he, hnil, (add_sub_cancel e a).symm⟩, fun ⟨e', n'⟩ ⟨he', hn', ha'⟩ ↦ ?_⟩
    have hn'_eq : n' = a - e' := eq_sub_of_add_eq' ha'.symm
    have he'_eq : e' = e := huniq e' ⟨he', hn'_eq ▸ hn'⟩
    exact Prod.ext he'_eq (hn'_eq.trans (he'_eq ▸ rfl))
  · refine ⟨e, ⟨he, (sub_eq_of_eq_add' ha) ▸ hn⟩, fun e' ⟨he', hnil'⟩ ↦ ?_⟩
    exact congrArg Prod.fst (huniq (e', a - e') ⟨he', hnil', (add_sub_cancel e' a).symm⟩)

/-- Explicit uniqueness characterization of `IsUniquelyNilCleanElement`: `a` is nil-clean and any
two decompositions `a = e₁ + n₁ = e₂ + n₂` into an idempotent and a nilpotent satisfy
`e₁ = e₂` and `n₁ = n₂`. -/
theorem isUniquelyNilCleanElement_iff_isNilCleanElement_and_unique {R : Type*} [Ring R] {a : R} :
    IsUniquelyNilCleanElement a ↔
      Ring.IsNilCleanElement a ∧
        ∀ e₁ n₁ e₂ n₂ : R,
          IsIdempotentElem e₁ → IsNilpotent n₁ → a = e₁ + n₁ →
          IsIdempotentElem e₂ → IsNilpotent n₂ → a = e₂ + n₂ →
          e₁ = e₂ ∧ n₁ = n₂ := by
  rw [isUniquelyNilCleanElement_iff_existsUnique_prod]
  refine ⟨fun ⟨⟨e, n⟩, ⟨he, hn, ha⟩, huniq⟩ ↦ ⟨⟨e, n, he, hn, ha⟩, ?_⟩,
    fun ⟨⟨e, n, he, hn, ha⟩, huniq⟩ ↦ ⟨(e, n), ⟨he, hn, ha⟩, fun ⟨e', n'⟩ ⟨he', hn', ha'⟩ ↦ ?_⟩⟩
  · intro e₁ n₁ e₂ n₂ he₁ hn₁ ha₁ he₂ hn₂ ha₂
    have h12 : (e₁, n₁) = (e₂, n₂) :=
      (huniq (e₁, n₁) ⟨he₁, hn₁, ha₁⟩).trans (huniq (e₂, n₂) ⟨he₂, hn₂, ha₂⟩).symm
    exact ⟨congrArg Prod.fst h12, congrArg Prod.snd h12⟩
  · obtain ⟨he_eq, hn_eq⟩ := huniq e' n' e n he' hn' ha' he hn ha
    exact Prod.ext he_eq hn_eq

/-- A ring `R` is *uniquely weakly nil-clean* if `R` is weakly nil-clean and every nil-clean
element of `R` is uniquely nil-clean. -/
class IsUniquelyWeaklyNilCleanRing (R : Type*) [Ring R] : Prop extends IsWeaklyNilCleanRing R where
  /-- Every nil-clean element of `R` is uniquely nil-clean. -/
  isUniquelyNilCleanElement_of_isNilCleanElement :
    ∀ ⦃a : R⦄, Ring.IsNilCleanElement a → IsUniquelyNilCleanElement a

/-- Characterization of `IsUniquelyWeaklyNilCleanRing`. -/
theorem isUniquelyWeaklyNilCleanRing_iff {R : Type*} [Ring R] :
    IsUniquelyWeaklyNilCleanRing R ↔
      IsWeaklyNilCleanRing R ∧
        ∀ ⦃a : R⦄, Ring.IsNilCleanElement a → IsUniquelyNilCleanElement a :=
  ⟨fun h ↦ ⟨h.toIsWeaklyNilCleanRing, h.isUniquelyNilCleanElement_of_isNilCleanElement⟩,
    fun ⟨hwnc, huniq⟩ ↦
      { toIsWeaklyNilCleanRing := hwnc
        isUniquelyNilCleanElement_of_isNilCleanElement := huniq }⟩

/-- Every subsingleton ring is uniquely weakly nil-clean. -/
instance instIsUniquelyWeaklyNilCleanRingOfSubsingleton {R : Type*} [Ring R] [Subsingleton R] :
    IsUniquelyWeaklyNilCleanRing R where
  isUniquelyNilCleanElement_of_isNilCleanElement _ _ :=
    ⟨0, ⟨IsIdempotentElem.zero, ⟨1, Subsingleton.elim _ 0⟩⟩, fun e _ ↦ Subsingleton.elim e 0⟩

private theorem eq_zero_of_isNilpotent_zmod_three {x : ZMod 3} (hx : IsNilpotent x) : x = 0 := by
  have hred : IsReduced (ZMod 3) :=
    (isReduced_iff_pow_one_lt 2 (by decide)).mpr fun y hy ↦ by
      fin_cases y <;> first | rfl | exact absurd hy (by decide)
  exact hred.eq_zero x hx

/-- `ZMod 3` is a uniquely weakly nil-clean ring. -/
instance instIsUniquelyWeaklyNilCleanRingZModThree : IsUniquelyWeaklyNilCleanRing (ZMod 3) where
  toIsWeaklyNilCleanRing :=
    { isWeaklyNilCleanElem := fun a ↦ by
        fin_cases a
        · exact IsWeaklyNilCleanElem.zero
        · exact IsWeaklyNilCleanElem.one
        · exact ⟨1, IsIdempotentElem.one, Or.inr ⟨1, by decide⟩⟩ }
  isUniquelyNilCleanElement_of_isNilCleanElement a := by
    rintro ⟨e, n, he, hn, rfl⟩
    rw [eq_zero_of_isNilpotent_zmod_three hn, add_zero]
    refine ⟨e, ⟨he, by rw [sub_self]; exact IsNilpotent.zero⟩, fun e' ⟨_, hn'⟩ ↦ ?_⟩
    exact (sub_eq_zero.mp (eq_zero_of_isNilpotent_zmod_three hn')).symm

/-- Separation witness: `ZMod 3` is uniquely weakly nil-clean, yet not nil-clean. -/
theorem isUniquelyWeaklyNilCleanRing_zmod_three_and_not_isNilCleanRing :
    IsUniquelyWeaklyNilCleanRing (ZMod 3) ∧ ¬ Ring.IsNilCleanRing (ZMod 3) :=
  ⟨instIsUniquelyWeaklyNilCleanRingZModThree, Ring.not_isNilCleanRing_zmod_three⟩

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is not uniquely weakly nil-clean, witnessed by the two
distinct nil-clean decompositions
`Matrix.single 0 0 1 = Matrix.single 0 0 1 + 0 =
  (Matrix.single 0 0 1 + Matrix.single 0 1 1) + (-Matrix.single 0 1 1)`. -/
theorem not_isUniquelyWeaklyNilCleanRing_matrix_fin_two_zmod_two :
    ¬ IsUniquelyWeaklyNilCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro h
  let e₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let n : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let e₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := e₁ + n
  have he₁ : IsIdempotentElem e₁ := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have he₂ : IsIdempotentElem e₂ := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hnil₂ : IsNilpotent (e₁ - e₂) := by
    rw [show e₁ - e₂ = -n by dsimp [e₂]; abel]
    exact ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  have huniq : IsUniquelyNilCleanElement e₁ :=
    h.isUniquelyNilCleanElement_of_isNilCleanElement
      ⟨e₁, 0, he₁, IsNilpotent.zero, (add_zero e₁).symm⟩
  have heq : e₁ = e₂ :=
    huniq.unique ⟨he₁, by rw [sub_self]; exact IsNilpotent.zero⟩ ⟨he₂, hnil₂⟩
  exact absurd (congrFun (congrFun heq 0) 1) (by decide)

/-- Separation witness: `Matrix (Fin 2) (Fin 2) (ZMod 2)` is a nil-clean (hence weakly nil-clean)
ring that is not uniquely weakly nil-clean. -/
theorem isNilCleanRing_and_not_isUniquelyWeaklyNilCleanRing_matrix_fin_two_zmod_two :
    Ring.IsNilCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ IsUniquelyWeaklyNilCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ⟨inferInstance, not_isUniquelyWeaklyNilCleanRing_matrix_fin_two_zmod_two⟩

end UniquelyWeaklyNilClean

end Papers.arxiv_2407_10232

end
