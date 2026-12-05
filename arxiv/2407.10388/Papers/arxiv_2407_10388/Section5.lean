module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Dong Hou, Yan-Quan Feng, Dimitri
   Leemans, Hai-Peng Qu, "String C-groups of order $4p^m$", arXiv:2407.10388,
   https://arxiv.org/abs/2407.10388, DOI: https://doi.org/10.1080/00927872.2025.2459858.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.StringCGroup.RankThree
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2407_10388.Section5Automorphisms

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Explicit Nonabelian-Sylow Rank-Three String C-Groups of Order $4p^m$

Formalization of Theorems 4 and 3 of Section 5 of Hou, Feng, Leemans, and Qu, *String C-groups
of order $4p^m$* (`arXiv:2407.10388`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Starting from `MaximalClassPGroup p m` of order $p^m$ ($p$ odd prime, $m \ge 3$) and the Klein
four-group `section5AutSubgroup p m hp` $= \langle \sigma, \tau \rangle \le \mathrm{Aut}(P)$
constructed in `Section5Automorphisms.lean`, we define
`Section5Group p m hp` $= P \rtimes \langle \sigma, \tau \rangle$, the generating involution
triple `section5Tuple p m hp` $= (s_1 \tau \sigma, \beta \tau \sigma, \sigma)$, and the normal
Sylow $p$-subgroup `section5Sylow p m hp`, proving Theorems 4 (`maintheorem4`) and 3
(`maintheorem3`).

## Main declarations

* `Section5Group`, `section5Tuple`, `section5Tuple_zero`, `section5Tuple_one`,
  `section5Tuple_two`, `natCard_section5Group`.
* `schlafliType_section5Tuple_zero`, `schlafliType_section5Tuple_one`,
  `isStringCGroup_section5Tuple`, `section5Sylow`, `not_isMulCommutative_section5Sylow`,
  `not_isMulCommutative_sylow_section5Group`, `maintheorem4`, `maintheorem3`.

## Source correspondence

* `main.tex` (`arXiv:2407.10388`):
  * `\label{maintheorem4}` (lines 492–496, proof lines 666–687): `Section5Group`,
    `section5Tuple`, `maintheorem4`.
  * `\label{maintheorem3}` (lines 223–225): `maintheorem3`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2407_10388

open PaperLib

private lemma prime_two_le {p : ℕ} [Fact p.Prime] : 2 ≤ p := (Fact.out : p.Prime).two_le

private lemma prime_sub_one_pos {p : ℕ} [Fact p.Prime] : 0 < p - 1 := by
  have := prime_two_le (p := p); omega

private lemma three_le_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) : 3 ≤ p :=
  (eq_or_lt_of_le (prime_two_le (p := p))).elim (fun h2 ↦ absurd (h2 ▸ hp) (by decide)) id

/-- The explicit group $G = P \rtimes \langle \sigma, \tau \rangle$ of order $4p^m$ from
Section 5 of `arXiv:2407.10388`. -/
abbrev Section5Group (p m : ℕ) [Fact p.Prime] (hp : Odd p) : Type :=
  MaximalClassPGroup p m ⋊[(section5AutSubgroup p m hp).subtype]
    ↥(section5AutSubgroup p m hp)

/-- The generating involution triple $(\rho_0, \rho_1, \rho_2) =
(s_1 \tau \sigma, \beta \tau \sigma, \sigma)$ in `Section5Group p m hp`. -/
def section5Tuple (p m : ℕ) [Fact p.Prime] (hp : Odd p) : Fin 3 → Section5Group p m hp :=
  ![SemidirectProduct.inl (mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩) *
      SemidirectProduct.inr (section5Tau p m hp) *
      SemidirectProduct.inr (section5Sigma p m hp),
    SemidirectProduct.inl (mcBeta p m) *
      SemidirectProduct.inr (section5Tau p m hp) *
      SemidirectProduct.inr (section5Sigma p m hp),
    SemidirectProduct.inr (section5Sigma p m hp)]

/-- Formula for $\rho_0 = s_1 \tau \sigma$. -/
@[simp] theorem section5Tuple_zero (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    section5Tuple p m hp 0 =
      SemidirectProduct.inl (mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩) *
        SemidirectProduct.inr (section5Tau p m hp) *
        SemidirectProduct.inr (section5Sigma p m hp) := by rfl

/-- Formula for $\rho_1 = \beta \tau \sigma$. -/
@[simp] theorem section5Tuple_one (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    section5Tuple p m hp 1 =
      SemidirectProduct.inl (mcBeta p m) *
        SemidirectProduct.inr (section5Tau p m hp) *
        SemidirectProduct.inr (section5Sigma p m hp) := by rfl

/-- Formula for $\rho_2 = \sigma$. -/
@[simp] theorem section5Tuple_two (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    section5Tuple p m hp 2 = SemidirectProduct.inr (section5Sigma p m hp) := by rfl

/-- The order of `Section5Group p m hp` is $4p^m$ for $m \ge 3$. -/
theorem natCard_section5Group {p m : ℕ} [Fact p.Prime] (hp : Odd p) (hm : 3 ≤ m) :
    Nat.card (Section5Group p m hp) = 4 * p ^ m := by
  rw [SemidirectProduct.card, natCard_maximalClassPGroup p m hm,
    (isKleinFour_section5AutSubgroup p m hp).card_four, mul_comm]

private lemma finite_section5Group {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    Finite (Section5Group p m hp) :=
  let _ := finite_maximalClassPGroup p m
  let _ := (isKleinFour_section5AutSubgroup p m hp).instFinite
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

private lemma inr_mul_inl_section5 {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    (g : ↥(section5AutSubgroup p m hp)) (x : MaximalClassPGroup p m) :
    (SemidirectProduct.inr g : Section5Group p m hp) * SemidirectProduct.inl x =
      SemidirectProduct.inl (g.1 x) * SemidirectProduct.inr g := by
  have h := SemidirectProduct.inl_aut g x (φ := (section5AutSubgroup p m hp).subtype)
  rw [Subgroup.coe_subtype] at h
  calc (SemidirectProduct.inr g : Section5Group p m hp) * SemidirectProduct.inl x
    _ = (SemidirectProduct.inr g * SemidirectProduct.inl x * SemidirectProduct.inr g⁻¹) *
          SemidirectProduct.inr g := by rw [mul_assoc, map_inv, inv_mul_cancel, mul_one]
    _ = SemidirectProduct.inl (g.1 x) * SemidirectProduct.inr g := by rw [← h]

private lemma inl_mul_inr_mul_inl_mul_inr {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    (x y : MaximalClassPGroup p m) {g : ↥(section5AutSubgroup p m hp)} (hg : g ^ 2 = 1) :
    (SemidirectProduct.inl x * SemidirectProduct.inr g : Section5Group p m hp) *
        (SemidirectProduct.inl y * SemidirectProduct.inr g) =
      SemidirectProduct.inl (x * g.1 y) := by
  calc (SemidirectProduct.inl x * SemidirectProduct.inr g : Section5Group p m hp) *
        (SemidirectProduct.inl y * SemidirectProduct.inr g)
    _ = SemidirectProduct.inl x * (SemidirectProduct.inr g * SemidirectProduct.inl y) *
          SemidirectProduct.inr g := by group
    _ = SemidirectProduct.inl x * (SemidirectProduct.inl (g.1 y) * SemidirectProduct.inr g) *
          SemidirectProduct.inr g := by rw [inr_mul_inl_section5 hp]
    _ = (SemidirectProduct.inl x * SemidirectProduct.inl (g.1 y)) *
          SemidirectProduct.inr (g ^ 2) := by rw [sq, map_mul]; group
    _ = SemidirectProduct.inl (x * g.1 y) := by rw [hg, map_one, mul_one, ← map_mul]

private lemma orderOf_eq_two_of_sq {G : Type*} [Group G] {g : G} (hsq : g ^ 2 = 1)
    (hne : g ≠ 1) : orderOf g = 2 :=
  (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hsq)).resolve_left
    (mt orderOf_eq_one_iff.mp hne)

private lemma section5Tuple_isInvolutionTuple {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    Group.IsInvolutionTuple (section5Tuple p m hp) := by
  have hgs2 : section5Sigma p m hp ^ 2 = 1 := section5Sigma_sq p m hp
  have hgt2 : section5Tau p m hp ^ 2 = 1 := section5Tau_sq p m hp
  have hgst2 : (section5Tau p m hp * section5Sigma p m hp) ^ 2 = 1 := by
    rw [Commute.mul_pow (commute_section5Sigma_section5Tau p m hp).symm, hgt2, hgs2, one_mul]
  have hgs_ne1 : section5Sigma p m hp ≠ 1 := fun h ↦
    sigmaAut_ne_one hp (by simpa using congrArg Subtype.val h)
  have hgt_ne1 : section5Tau p m hp ≠ 1 := fun h ↦
    tauAut_ne_one hp (by simpa using congrArg Subtype.val h)
  have hgst_ne1 : section5Tau p m hp * section5Sigma p m hp ≠ 1 := fun h ↦ by
    have hgseq : (section5Sigma p m hp)⁻¹ = section5Sigma p m hp :=
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hgs2)
    exact sigmaAut_ne_tauAut hp
      (by simpa using (congrArg Subtype.val ((eq_inv_of_mul_eq_one_left h).trans hgseq)).symm)
  have hr0_sq : section5Tuple p m hp 0 ^ 2 = 1 := by
    rw [section5Tuple_zero, sq, mul_assoc (SemidirectProduct.inl _),
      ← map_mul (SemidirectProduct.inr : ↥(section5AutSubgroup p m hp) →* _),
      inl_mul_inr_mul_inl_mul_inr hp _ _ hgst2]
    simp only [Subgroup.coe_mul, MulAut.mul_apply, section5Tau_coe, section5Sigma_coe,
      sigmaAut_mcGenS_zero, tauAut_mcGenS_zero, mul_inv_cancel, map_one]
  have hr1_sq : section5Tuple p m hp 1 ^ 2 = 1 := by
    rw [section5Tuple_one, sq, mul_assoc (SemidirectProduct.inl _),
      ← map_mul (SemidirectProduct.inr : ↥(section5AutSubgroup p m hp) →* _),
      inl_mul_inr_mul_inl_mul_inr hp _ _ hgst2]
    simp only [Subgroup.coe_mul, MulAut.mul_apply, section5Tau_coe, section5Sigma_coe,
      sigmaAut_mcBeta, map_inv, tauAut_mcBeta, mul_inv_cancel, map_one]
  have hr2_sq : section5Tuple p m hp 2 ^ 2 = 1 := by
    rw [section5Tuple_two, ← map_pow, hgs2, map_one]
  have hr0_ne1 : section5Tuple p m hp 0 ≠ 1 := fun h ↦
    hgst_ne1 (by simpa [section5Tuple_zero] using congrArg SemidirectProduct.right h)
  have hr1_ne1 : section5Tuple p m hp 1 ≠ 1 := fun h ↦
    hgst_ne1 (by simpa [section5Tuple_one] using congrArg SemidirectProduct.right h)
  have hr2_ne1 : section5Tuple p m hp 2 ≠ 1 := fun h ↦
    hgs_ne1 (by simpa [section5Tuple_two] using congrArg SemidirectProduct.right h)
  refine Group.isInvolutionTuple_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ by
    fin_cases i
    · exact orderOf_eq_two_of_sq hr0_sq hr0_ne1
    · exact orderOf_eq_two_of_sq hr1_sq hr1_ne1
    · exact orderOf_eq_two_of_sq hr2_sq hr2_ne1⟩
  have h01 : section5Tuple p m hp 0 ≠ section5Tuple p m hp 1 := fun h ↦ by
    have hl := congrArg SemidirectProduct.left h
    simp only [section5Tuple_zero, section5Tuple_one, mul_assoc, SemidirectProduct.mul_left,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      map_one, mul_one] at hl
    exact mcBeta_notMem_mcMaximalAbelian p m (hl ▸ mcGenS_mem_mcMaximalAbelian p m _)
  have h02 : section5Tuple p m hp 0 ≠ section5Tuple p m hp 2 := fun h ↦
    hgt_ne1 (by
      simpa [section5Tuple_zero, section5Tuple_two] using congrArg SemidirectProduct.right h)
  have h12 : section5Tuple p m hp 1 ≠ section5Tuple p m hp 2 := fun h ↦
    hgt_ne1 (by
      simpa [section5Tuple_one, section5Tuple_two] using congrArg SemidirectProduct.right h)
  fin_cases i <;> fin_cases j <;> simp_all

private lemma section5Tuple_one_mul_two {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    section5Tuple p m hp 1 * section5Tuple p m hp 2 =
      SemidirectProduct.inl (mcBeta p m) * SemidirectProduct.inr (section5Tau p m hp) := by
  have hgs2 : section5Sigma p m hp * section5Sigma p m hp = 1 := by
    rw [← sq]; exact section5Sigma_sq p m hp
  rw [section5Tuple_one, section5Tuple_two, mul_assoc, mul_assoc,
    ← map_mul (SemidirectProduct.inr : ↥(section5AutSubgroup p m hp) →* _),
    hgs2, map_one, mul_one]

private lemma commute_inl_mcBeta_inr_tau {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    Commute (SemidirectProduct.inl (mcBeta p m) : Section5Group p m hp)
      (SemidirectProduct.inr (section5Tau p m hp)) := by
  change SemidirectProduct.inl (mcBeta p m) * SemidirectProduct.inr (section5Tau p m hp) =
    SemidirectProduct.inr (section5Tau p m hp) * SemidirectProduct.inl (mcBeta p m)
  rw [inr_mul_inl_section5 hp, section5Tau_coe, tauAut_mcBeta]

private lemma section5Tuple_one_mul_two_pow_prime {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    (section5Tuple p m hp 1 * section5Tuple p m hp 2) ^ p =
      SemidirectProduct.inr (section5Tau p m hp) := by
  rw [section5Tuple_one_mul_two, (commute_inl_mcBeta_inr_tau hp).mul_pow, ← map_pow]
  have hbp : mcBeta p m ^ p = 1 := by
    conv_lhs => arg 2; rw [← orderOf_mcBeta p m]
    exact pow_orderOf_eq_one _
  rw [hbp, map_one, one_mul, ← map_pow]
  have ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := hp
  have hgt2 : section5Tau p m hp ^ 2 = 1 := section5Tau_sq p m hp
  have hpow_tau : section5Tau p m hp ^ p = section5Tau p m hp := by
    conv_lhs => arg 2; rw [hk]
    rw [pow_add, pow_mul, hgt2, one_pow, one_mul, pow_one]
  rw [hpow_tau]

private lemma section5Tuple_closure_eq_top {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    Subgroup.closure {section5Tuple p m hp 0, section5Tuple p m hp 1, section5Tuple p m hp 2} =
      ⊤ := by
  let H := Subgroup.closure
    {section5Tuple p m hp 0, section5Tuple p m hp 1, section5Tuple p m hp 2}
  have hr0 : section5Tuple p m hp 0 ∈ H := Subgroup.subset_closure (by simp)
  have hr1 : section5Tuple p m hp 1 ∈ H := Subgroup.subset_closure (by simp)
  have hr2 : section5Tuple p m hp 2 ∈ H := Subgroup.subset_closure (by simp)
  have hτ : SemidirectProduct.inr (section5Tau p m hp) ∈ H := by
    rw [← section5Tuple_one_mul_two_pow_prime hp]; exact Subgroup.pow_mem H (mul_mem hr1 hr2) p
  have hβ : SemidirectProduct.inl (mcBeta p m) ∈ H := by
    have hgt2 : section5Tau p m hp ^ 2 = 1 := section5Tau_sq p m hp
    have hmul : (section5Tuple p m hp 1 * section5Tuple p m hp 2) ^ (p + 1) =
        SemidirectProduct.inl (mcBeta p m) := by
      rw [pow_succ, section5Tuple_one_mul_two_pow_prime hp, section5Tuple_one_mul_two hp,
        ← mul_assoc, (commute_inl_mcBeta_inr_tau hp).symm.eq, mul_assoc, ← map_mul, ← sq, hgt2,
        map_one, mul_one]
    rw [← hmul]; exact Subgroup.pow_mem H (mul_mem hr1 hr2) (p + 1)
  have hs0 : SemidirectProduct.inl (mcGenS p m ⟨0, prime_sub_one_pos⟩) ∈ H := by
    rw [show SemidirectProduct.inl (mcGenS p m ⟨0, prime_sub_one_pos⟩) =
      section5Tuple p m hp 0 * (SemidirectProduct.inr (section5Sigma p m hp))⁻¹ *
        (SemidirectProduct.inr (section5Tau p m hp))⁻¹ by rw [section5Tuple_zero]; group]
    exact mul_mem (mul_mem hr0 (inv_mem hr2)) (inv_mem hτ)
  have hinl : (SemidirectProduct.inl :
      MaximalClassPGroup p m →* Section5Group p m hp).range ≤ H := by
    rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap, ← closure_mcGenS_zero_mcBeta p m,
      Subgroup.closure_le]
    rintro x (rfl | rfl) <;> assumption
  have hinr : (SemidirectProduct.inr :
      ↥(section5AutSubgroup p m hp) →* Section5Group p m hp).range ≤ H := by
    rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap]
    have hcl : Subgroup.closure {section5Sigma p m hp, section5Tau p m hp} = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      have hsub : section5AutSubgroup p m hp ≤
          (Subgroup.closure {section5Sigma p m hp, section5Tau p m hp}).map
            (section5AutSubgroup p m hp).subtype := by
        conv_lhs => rw [section5AutSubgroup_def]
        rw [Subgroup.closure_le]; rintro y (rfl | rfl)
        · exact ⟨section5Sigma p m hp, Subgroup.subset_closure (by simp), section5Sigma_coe p m hp⟩
        · exact ⟨section5Tau p m hp, Subgroup.subset_closure (by simp), section5Tau_coe p m hp⟩
      rcases hsub hx with ⟨⟨y, hy⟩, hycl, rfl⟩; exact hycl
    rw [← hcl, Subgroup.closure_le]; rintro g (rfl | rfl) <;> [exact hr2; exact hτ]
  rw [eq_top_iff]; intro x _; rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact mul_mem (hinl ⟨x.left, rfl⟩) (hinr ⟨x.right, rfl⟩)

/-- Schläfli type $p_1 = p$ for `section5Tuple p m hp`. -/
theorem schlafliType_section5Tuple_zero (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    Group.schlafliType (section5Tuple p m hp) 0 = p := by
  rw [Group.schlafliType_three_zero]
  have hgt2 : section5Tau p m hp ^ 2 = 1 := section5Tau_sq p m hp
  have hgs2 : section5Sigma p m hp ^ 2 = 1 := section5Sigma_sq p m hp
  have hgst2 : (section5Tau p m hp * section5Sigma p m hp) ^ 2 = 1 := by
    rw [Commute.mul_pow (commute_section5Sigma_section5Tau p m hp).symm, hgt2, hgs2, one_mul]
  have hprod : section5Tuple p m hp 0 * section5Tuple p m hp 1 =
      SemidirectProduct.inl (mcGenS p m ⟨0, prime_sub_one_pos⟩ * (mcBeta p m)⁻¹) := by
    rw [section5Tuple_zero, section5Tuple_one,
      mul_assoc (SemidirectProduct.inl (mcGenS p m _)),
      mul_assoc (SemidirectProduct.inl (mcBeta p m)),
      ← map_mul (SemidirectProduct.inr : ↥(section5AutSubgroup p m hp) →* _),
      inl_mul_inr_mul_inl_mul_inr hp _ _ hgst2]
    simp only [Subgroup.coe_mul, MulAut.mul_apply, section5Tau_coe, section5Sigma_coe,
      sigmaAut_mcBeta, map_inv, tauAut_mcBeta]
  rw [hprod, orderOf_injective _ SemidirectProduct.inl_injective]
  refine orderOf_eq_prime_of_notMem_mcMaximalAbelian fun hmem ↦ ?_
  have hβinv := (mcMaximalAbelian p m).mul_mem
    ((mcMaximalAbelian p m).inv_mem (mcGenS_mem_mcMaximalAbelian p m ⟨0, prime_sub_one_pos⟩))
    hmem
  rw [← mul_assoc, inv_mul_cancel, one_mul] at hβinv
  exact mcBeta_notMem_mcMaximalAbelian p m ((mcMaximalAbelian p m).inv_mem_iff.mp hβinv)

/-- Schläfli type $p_2 = 2p$ for `section5Tuple p m hp`. -/
theorem schlafliType_section5Tuple_one (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    Group.schlafliType (section5Tuple p m hp) 1 = 2 * p := by
  rw [Group.schlafliType_three_one, section5Tuple_one_mul_two hp]
  have hord1 : orderOf (SemidirectProduct.inl (mcBeta p m) : Section5Group p m hp) = p := by
    rw [orderOf_injective _ SemidirectProduct.inl_injective, orderOf_mcBeta]
  have hord2 :
      orderOf (SemidirectProduct.inr (section5Tau p m hp) : Section5Group p m hp) = 2 := by
    rw [orderOf_injective _ SemidirectProduct.inr_injective]
    exact orderOf_eq_two_of_sq (section5Tau_sq p m hp)
      fun h ↦ tauAut_ne_one hp (by simpa using congrArg Subtype.val h)
  have hcop : p.Coprime 2 := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd ↦ by
    have hp3 := three_le_of_odd_prime hp; have := Nat.le_of_dvd (by decide) hd; omega
  rw [(commute_inl_mcBeta_inr_tau hp).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [hord1, hord2]; exact hcop), hord1, hord2, mul_comm]

private lemma natCard_closure_dihedral {G : Type*} [Group G] {a b : G} {n : ℕ}
    (ha : a * a = 1) (hb : b * b = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hord : orderOf (a * b) = n) :
    Nat.card ↥(Subgroup.closure {a, b}) = 2 * n := by
  let K := Subgroup.closure {a, b}
  let r0 : ↥K := ⟨a, Subgroup.subset_closure (by simp)⟩
  let r1 : ↥K := ⟨b, Subgroup.subset_closure (by simp)⟩
  have e : DihedralGroup n ≃* ↥K :=
    TauCeti.dihedralGroupMulEquiv (Subtype.ext ha) (Subtype.ext hb)
      (fun h ↦ ha1 (congrArg Subtype.val h)) (fun h ↦ hb1 (congrArg Subtype.val h))
      (by rw [show r0 * r1 = ⟨a * b, mul_mem r0.2 r1.2⟩ from rfl, Subgroup.orderOf_mk, hord])
      (by
        rw [eq_top_iff]; rintro ⟨x, hx⟩ _
        have hle : K ≤ (Subgroup.closure ({r0, r1} : Set ↥K)).map K.subtype := by
          rw [Subgroup.closure_le]; rintro y (rfl | rfl)
          · exact ⟨r0, Subgroup.subset_closure (by simp), rfl⟩
          · exact ⟨r1, Subgroup.subset_closure (by simp), rfl⟩
        rcases hle hx with ⟨⟨z, hz⟩, hzcl, rfl⟩; exact hzcl)
  rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]

/-- `section5Tuple p m hp` is a string C-group representation of `Section5Group p m hp`
for $m \ge 3$. -/
theorem isStringCGroup_section5Tuple {p m : ℕ} [Fact p.Prime] (hp : Odd p) (hm : 3 ≤ m) :
    Group.IsStringCGroup (section5Tuple p m hp) := by
  have hinv := section5Tuple_isInvolutionTuple (m := m) hp
  refine (Group.isStringCGroup_fin_three_iff hinv).mpr ⟨section5Tuple_closure_eq_top hp, ?_, ?_⟩
  · have hgs2 : section5Sigma p m hp * section5Sigma p m hp = 1 := by
      rw [← sq]; exact section5Sigma_sq p m hp
    have hgt2 : section5Tau p m hp ^ 2 = 1 := section5Tau_sq p m hp
    have hr02_sq : (section5Tuple p m hp 0 * section5Tuple p m hp 2) ^ 2 = 1 := by
      rw [section5Tuple_zero, section5Tuple_two, mul_assoc, mul_assoc,
        ← map_mul (SemidirectProduct.inr : ↥(section5AutSubgroup p m hp) →* _),
        hgs2, map_one, mul_one, sq, inl_mul_inr_mul_inl_mul_inr hp _ _ hgt2]
      simp only [section5Tau_coe, tauAut_mcGenS_zero, mul_inv_cancel, map_one]
    calc section5Tuple p m hp 0 * section5Tuple p m hp 2
      _ = section5Tuple p m hp 0 * (section5Tuple p m hp 0 * section5Tuple p m hp 2) ^ 2 *
            section5Tuple p m hp 2 := by rw [hr02_sq, mul_one]
      _ = (section5Tuple p m hp 0 * section5Tuple p m hp 0) *
            (section5Tuple p m hp 2 * section5Tuple p m hp 0) *
            (section5Tuple p m hp 2 * section5Tuple p m hp 2) := by rw [sq]; group
      _ = section5Tuple p m hp 2 * section5Tuple p m hp 0 := by
          rw [hinv.mul_self_eq_one 0, hinv.mul_self_eq_one 2, one_mul, mul_one]
  · let K₁ := Subgroup.closure {section5Tuple p m hp 0, section5Tuple p m hp 1}
    let K₂ := Subgroup.closure {section5Tuple p m hp 1, section5Tuple p m hp 2}
    let K := Subgroup.closure {section5Tuple p m hp 1}
    have _ : Finite (Section5Group p m hp) := finite_section5Group hp
    have hK_le : K ≤ K₁ ⊓ K₂ :=
      le_inf (Subgroup.closure_mono (by simp)) (Subgroup.closure_mono (by simp))
    have hK₁_card : Nat.card ↥K₁ = 2 * p :=
      natCard_closure_dihedral (hinv.mul_self_eq_one 0) (hinv.mul_self_eq_one 1)
        (hinv.ne_one 0) (hinv.ne_one 1)
        (by rw [← Group.schlafliType_three_zero]; exact schlafliType_section5Tuple_zero p m hp)
    have hK₂_card : Nat.card ↥K₂ = 4 * p := by
      have h := natCard_closure_dihedral (n := 2 * p) (hinv.mul_self_eq_one 1)
        (hinv.mul_self_eq_one 2) (hinv.ne_one 1) (hinv.ne_one 2)
        (by rw [← Group.schlafliType_three_one]; exact schlafliType_section5Tuple_one p m hp)
      rw [h]; ring
    have hK_card : Nat.card ↥K = 2 := by
      rw [show K = Subgroup.zpowers (section5Tuple p m hp 1) from
        (Subgroup.zpowers_eq_closure _).symm, Nat.card_zpowers, hinv.orderOf_eq_two 1]
    have hdvd1 : 2 ∣ Nat.card ↥(K₁ ⊓ K₂) := hK_card ▸ Subgroup.card_dvd_of_le hK_le
    have hdvd2 : Nat.card ↥(K₁ ⊓ K₂) ∣ 2 * p := hK₁_card ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases hdvd1 with ⟨q, hq⟩; rw [hq] at hdvd2
    have hqp : q ∣ p := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd2
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd q hqp with hq1 | hqp_eq
    · exact (Subgroup.eq_of_le_of_card_ge hK_le (by rw [hq, hq1, mul_one, hK_card])).symm
    · exfalso; rw [hqp_eq] at hq
      have hK₁_le_K₂ : K₁ ≤ K₂ :=
        inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hq, hK₁_card]))
      have htop_le : (⊤ : Subgroup (Section5Group p m hp)) ≤ K₂ := by
        rw [← section5Tuple_closure_eq_top hp, Subgroup.closure_le]
        rintro x (rfl | rfl | rfl)
        · exact hK₁_le_K₂ (Subgroup.subset_closure (by simp))
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
      have hcard_le : Nat.card (Section5Group p m hp) ≤ Nat.card ↥K₂ := by
        rw [← Subgroup.card_top]; exact Subgroup.card_le_of_le htop_le
      rw [natCard_section5Group hp hm, hK₂_card] at hcard_le
      have hp3 := three_le_of_odd_prime hp
      have hpm : p ^ 1 < p ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [pow_one] at hpm; nlinarith

private lemma section5_inl_range_isPGroup {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    IsPGroup p (SemidirectProduct.inl :
      MaximalClassPGroup p m →* Section5Group p m hp).range := by
  intro ⟨x, y, hy⟩; obtain ⟨k, hk⟩ := isPGroup_maximalClassPGroup p m y
  refine ⟨k, Subtype.ext ?_⟩; subst hy
  change (SemidirectProduct.inl y : Section5Group p m hp) ^ p ^ k = 1
  rw [← map_pow, hk, map_one]

private lemma section5_inl_range_not_dvd_index {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    ¬ p ∣ (SemidirectProduct.inl :
      MaximalClassPGroup p m →* Section5Group p m hp).range.index := by
  have _ : (SemidirectProduct.rightHom (N := MaximalClassPGroup p m)
      (G := ↥(section5AutSubgroup p m hp))
      (φ := (section5AutSubgroup p m hp).subtype)).ker.Normal := MonoidHom.normal_ker _
  let e := QuotientGroup.quotientKerEquivOfSurjective
    (SemidirectProduct.rightHom (N := MaximalClassPGroup p m)
      (G := ↥(section5AutSubgroup p m hp)) (φ := (section5AutSubgroup p m hp).subtype))
    SemidirectProduct.rightHom_surjective
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, Subgroup.index_eq_card,
    Nat.card_congr e.toEquiv, (isKleinFour_section5AutSubgroup p m hp).card_four]
  intro hdvd
  have hp2 : p ∣ 2 :=
    ((Fact.out : p.Prime).dvd_mul.mp (by simpa [show (4 : ℕ) = 2 * 2 by decide] using hdvd)).elim
      id id
  have hp3 := three_le_of_odd_prime hp; have := Nat.le_of_dvd (by decide) hp2; omega

/-- The canonical normal Sylow $p$-subgroup $P \trianglelefteq G$ of `Section5Group p m hp`. -/
def section5Sylow (p m : ℕ) [Fact p.Prime] (hp : Odd p) : Sylow p (Section5Group p m hp) :=
  (section5_inl_range_isPGroup hp).toSylow (section5_inl_range_not_dvd_index hp)

/-- The canonical Sylow $p$-subgroup `section5Sylow p m hp` is nonabelian for $m \ge 3$. -/
theorem not_isMulCommutative_section5Sylow {p m : ℕ} [Fact p.Prime] (hp : Odd p) (hm : 3 ≤ m) :
    ¬ IsMulCommutative ↥(section5Sylow p m hp : Subgroup (Section5Group p m hp)) := by
  intro hcomm; refine not_isMulCommutative_maximalClassPGroup hp hm ⟨⟨fun x y ↦ ?_⟩⟩
  apply SemidirectProduct.inl_injective (φ := (section5AutSubgroup p m hp).subtype)
  have hx : SemidirectProduct.inl x ∈ (section5Sylow p m hp : Subgroup (Section5Group p m hp)) :=
    (IsPGroup.mem_toSylow _ _).mpr ⟨x, rfl⟩
  have hy : SemidirectProduct.inl y ∈ (section5Sylow p m hp : Subgroup (Section5Group p m hp)) :=
    (IsPGroup.mem_toSylow _ _).mpr ⟨y, rfl⟩
  rw [map_mul, map_mul]; exact congrArg Subtype.val (hcomm.is_comm.comm ⟨_, hx⟩ ⟨_, hy⟩)

/-- Every Sylow $p$-subgroup of `Section5Group p m hp` is nonabelian for $m \ge 3$. -/
theorem not_isMulCommutative_sylow_section5Group {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    (hm : 3 ≤ m) (P : Sylow p (Section5Group p m hp)) :
    ¬ IsMulCommutative ↥(P : Subgroup (Section5Group p m hp)) := by
  have _ : (SemidirectProduct.inl :
      MaximalClassPGroup p m →* Section5Group p m hp).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]; exact MonoidHom.normal_ker _
  have hle := (section5_inl_range_isPGroup hp).le_sylow_of_normal P
  intro hcomm; refine not_isMulCommutative_maximalClassPGroup hp hm ⟨⟨fun x y ↦ ?_⟩⟩
  apply SemidirectProduct.inl_injective (φ := (section5AutSubgroup p m hp).subtype)
  rw [map_mul, map_mul]
  exact congrArg Subtype.val (hcomm.is_comm.comm ⟨_, hle ⟨x, rfl⟩⟩ ⟨_, hle ⟨y, rfl⟩⟩)

/-- **Theorem 4** (`\label{maintheorem4}` of `arXiv:2407.10388`, lines 492–496): for an odd prime
$p$ and $m \ge 3$, $(G, \{\rho_0, \rho_1, \rho_2\}) = (P \rtimes \langle \sigma, \tau \rangle,
\{s_1 \tau \sigma, \beta \tau \sigma, \sigma\})$ is a non-degenerate string C-group of order
$4p^m$ with Schläfli type $\{p, 2p\}$ and nonabelian Sylow $p$-subgroup. -/
theorem maintheorem4 {p m : ℕ} [Fact p.Prime] (hp : Odd p) (hm : 3 ≤ m) :
    Group.IsNondegenerateStringCGroup (section5Tuple p m hp) ∧
      Nat.card (Section5Group p m hp) = 4 * p ^ m ∧
      Group.schlafliType (section5Tuple p m hp) 0 = p ∧
      Group.schlafliType (section5Tuple p m hp) 1 = 2 * p ∧
      ¬ IsMulCommutative ↥(section5Sylow p m hp : Subgroup (Section5Group p m hp)) := by
  have hp3 := three_le_of_odd_prime hp
  have hs0 := schlafliType_section5Tuple_zero p m hp
  have hs1 := schlafliType_section5Tuple_one p m hp
  have hnd : Group.IsNondegenerateStringCGroup (section5Tuple p m hp) := by
    refine Group.isNondegenerateStringCGroup_iff.mpr
      ⟨isStringCGroup_section5Tuple hp hm, fun i ↦ ?_⟩
    fin_cases i
    · change Group.schlafliType (section5Tuple p m hp) 0 ≠ 2; rw [hs0]; omega
    · change Group.schlafliType (section5Tuple p m hp) 1 ≠ 2; rw [hs1]; omega
  exact ⟨hnd, natCard_section5Group hp hm, hs0, hs1, not_isMulCommutative_section5Sylow hp hm⟩

/-- **Theorem 3** (`\label{maintheorem3}` of `arXiv:2407.10388`, lines 223–225): for every odd
prime $p$ and $m \ge 3$, there exists a non-degenerate rank-$3$ string C-group
$(G, \{\rho_0, \rho_1, \rho_2\})$ of order $4p^m$ and Schläfli type $\{p, 2p\}$ with a
nonabelian Sylow $p$-subgroup. -/
theorem maintheorem3 {p m : ℕ} [Fact p.Prime] (hp : Odd p) (hm : 3 ≤ m) :
    ∃ (G : Type) (_ : Group G) (ρ : Fin 3 → G) (P : Sylow p G),
      Group.IsNondegenerateStringCGroup ρ ∧ Nat.card G = 4 * p ^ m ∧
        Group.schlafliType ρ 0 = p ∧ Group.schlafliType ρ 1 = 2 * p ∧
        ¬ IsMulCommutative ↥(P : Subgroup G) :=
  ⟨Section5Group p m hp, inferInstance, section5Tuple p m hp, section5Sylow p m hp,
    maintheorem4 hp hm⟩

end Papers.arxiv_2407_10388
