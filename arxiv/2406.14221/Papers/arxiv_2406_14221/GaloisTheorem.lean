module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliusz Brzeziński, Jan Stevens, "On
   unsolvable equations of prime degree", arXiv:2406.14221, https://arxiv.org/abs/2406.14221v3,
   DOI: https://doi.org/10.1080/00029890.2026.2660614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2406_14221.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.GaloisGroups.Stabilizer
import TauCeti.FieldTheory.IsAlgClosed.OddDegreeRoot

/-!
# Galois' Theorem for Prime-Degree Equations and Kronecker's Theorem

This module proves Galois' characterization of solvable irreducible polynomials of prime degree
over subfields of `ℂ`, together with its group-theoretic core on solvable transitive permutation
groups of prime degree and Kronecker's immediate deduction for real odd-prime-degree polynomials,
under standard Lean axioms.

## Main declarations

- `isSolvable_transitive_perm_prime_iff_two_point_stabilizer_eq_bot`: a transitive subgroup `G` of
  `Equiv.Perm (Fin p)` (`p` prime) is solvable if and only if every two-point stabilizer in `G` is
  trivial.
- `exists_normal_prime_order_cyclic_quotient_of_transitive_perm_prime`: a solvable transitive
  subgroup `G` of `Equiv.Perm (Fin p)` (`p` prime) possesses a normal cyclic subgroup `N` of order
  `p` whose quotient `G ⧸ N` is cyclic of order dividing `p - 1`.
- `isPolySolvableByRadicals_iff_isSolvable_gal_prime_degree`: an irreducible polynomial `f : K[X]`
  of prime degree over `K : Subfield ℂ` is solvable by radicals if and only if `f.Gal` is
  solvable.
- `galois_theorem_prime_degree`: Galois' Theorem over `K : Subfield ℂ` — an irreducible polynomial
  `f : K[X]` of prime degree is solvable by radicals if and only if its splitting field in `ℂ` is
  generated over `K` by any two distinct roots of `f`.
- `galois_theorem_prime_degree_splittingField`: the corresponding characterization inside
  `f.SplittingField`.
- `kronecker_of_galois`: Kronecker's Theorem deduced from Galois' Theorem — an irreducible
  polynomial `f : K[X]` of odd prime degree over a real subfield `K ⊆ ℝ` that is solvable by
  radicals has either exactly one real root or all roots real.

## Source correspondence

- `Kronecker-Weber-final.tex` (`arXiv:2406.14221`):
  - Section 1 (`lines 257–263`, Theorem 2, `\label{galois}`): `galois_theorem_prime_degree`,
    `galois_theorem_prime_degree_splittingField`.
  - Section 1 (`lines 215–220`, `265–267`, Kronecker's Theorem via Galois' Theorem):
    `kronecker_of_galois`.
-/

public section

open Polynomial IntermediateField
open scoped commutatorElement

namespace Papers.arxiv_2406_14221

/-! ### Part 1: Solvable transitive permutation groups of prime degree -/

private lemma mul_comm_of_isCyclic {G : Type*} [Group G] [IsCyclic G] (x y : G) :
    x * y = y * x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨a, rfl⟩ := hg x
  obtain ⟨b, rfl⟩ := hg y
  rw [← zpow_add, add_comm, zpow_add]

private lemma isSolvable_of_isCyclic {G : Type*} [Group G] [IsCyclic G] : Group.IsSolvable G :=
  Group.isSolvable_of_comm mul_comm_of_isCyclic

private lemma card_dvd_of_forall_orbit_card_eq {H X : Type*} [Group H] [Fintype X]
    [MulAction H X] (m : ℕ) (hm : ∀ x : X, Nat.card (MulAction.orbit H x) = m) :
    m ∣ Fintype.card X := by
  classical
  have hfiber : ∀ q : MulAction.orbitRel.Quotient H X,
      Fintype.card {y : X // Quotient.mk (MulAction.orbitRel H X) y = q} = m := by
    intro q
    induction q using Quotient.inductionOn' with
    | h x =>
      have heq : {y : X // Quotient.mk (MulAction.orbitRel H X) y =
          Quotient.mk (MulAction.orbitRel H X) x} ≃ MulAction.orbit H x :=
        Equiv.subtypeEquivRight fun y ↦ by rw [Quotient.eq]; rfl
      rw [Fintype.card_congr heq, ← Nat.card_eq_fintype_card, hm x]
  have hpart : Fintype.card X =
      ∑ q : MulAction.orbitRel.Quotient H X,
        Fintype.card {y : X // Quotient.mk (MulAction.orbitRel H X) y = q} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel H X))).symm
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hpart
  exact ⟨Fintype.card (MulAction.orbitRel.Quotient H X), by linarith⟩

private lemma card_dvd_card_of_free_action {H X : Type*} [Group H] [Fintype H] [Fintype X]
    [MulAction H X] (hfree : ∀ (x : X) (h : H), h • x = x → h = 1) :
    Fintype.card H ∣ Fintype.card X := by
  apply card_dvd_of_forall_orbit_card_eq (H := H) (X := X) (Fintype.card H)
  intro x
  classical
  have hstab : MulAction.stabilizer H x = ⊥ := eq_bot_iff.mpr fun h hh ↦ hfree x h hh
  have hcard := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x
  simp_rw [← Nat.card_eq_fintype_card] at hcard
  rw [hstab, Subgroup.card_bot, mul_one] at hcard
  exact hcard.trans Nat.card_eq_fintype_card

/-- A subgroup of `Equiv.Perm (Fin p)` of prime order `p` acts transitively and freely on
`Fin p`. -/
private lemma isPretransitive_and_free_of_card_prime {p : ℕ} (hp : p.Prime)
    {G : Subgroup (Equiv.Perm (Fin p))} (P : Subgroup G) (hP : Nat.card P = p) :
    MulAction.IsPretransitive P (Fin p) ∧ ∀ (x : P) (a : Fin p), x • a = a → x = 1 := by
  classical
  have hord : ∀ x : P, x ≠ 1 → orderOf x = p := by
    intro x hx1
    have hdvd : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
    rw [hP] at hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hfree : ∀ (x : P) (a : Fin p), x • a = a → x = 1 := by
    intro x a hxa
    by_contra hx1
    have htop : Subgroup.zpowers x = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord x hx1, hP])
    have hstab_all : ∀ y : P, y • a = a := fun y ↦
      (Subgroup.zpowers_le.mpr (show x ∈ MulAction.stabilizer P a from hxa))
        (htop ▸ Subgroup.mem_top y)
    have hex : ∃ b : Fin p, x • b ≠ b := by
      by_contra hall
      push Not at hall
      exact hx1 (Subtype.ext (Subtype.ext (Equiv.ext fun b ↦ hall b)))
    obtain ⟨b, hb⟩ := hex
    have hstab_b : MulAction.stabilizer P b = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      by_contra hy1
      have hy_top : Subgroup.zpowers y = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord y hy1, hP])
      exact hb ((Subgroup.zpowers_le.mpr hy) (hy_top ▸ Subgroup.mem_top x))
    have horb_card : Fintype.card (MulAction.orbit P b) = p := by
      have hcard := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P b
      simp_rw [← Nat.card_eq_fintype_card] at hcard
      rw [hstab_b, Subgroup.card_bot, mul_one, hP] at hcard
      rwa [← Nat.card_eq_fintype_card]
    have hnotmem : a ∉ MulAction.orbit P b := by
      rintro ⟨y, hy⟩
      have hya : y⁻¹ • a = b := by rw [← hy, inv_smul_smul]
      rw [hstab_all y⁻¹] at hya
      subst hya
      exact hb (hstab_all x)
    have hssub : (MulAction.orbit P b).toFinset ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro huniv
      exact hnotmem (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ a))
    have hlt := Finset.card_lt_card hssub
    rw [Set.toFinset_card, horb_card, Finset.card_univ, Fintype.card_fin] at hlt
    exact lt_irrefl p hlt
  refine ⟨⟨fun a b ↦ ?_⟩, hfree⟩
  have hstab_a : MulAction.stabilizer P a = ⊥ := eq_bot_iff.mpr fun y hy ↦ hfree y a hy
  have horb_card : (MulAction.orbit P a).toFinset.card = Fintype.card (Fin p) := by
    have hcard := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P a
    simp_rw [← Nat.card_eq_fintype_card] at hcard
    rw [hstab_a, Subgroup.card_bot, mul_one, hP] at hcard
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hcard, Fintype.card_fin]
  have huniv := Finset.eq_univ_of_card _ horb_card
  exact Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ b)

/-- Given a normal subgroup `P` of prime order `p` in `G ≤ Equiv.Perm (Fin p)`, conjugation on `P`
defines a homomorphism `φ : G →* (ZMod p)ˣ` with kernel `P`. -/
private lemma exists_conjHom_ker_eq_of_normal_card_prime {p : ℕ} (hp : p.Prime)
    {G : Subgroup (Equiv.Perm (Fin p))} (P : Subgroup G) [P.Normal] (hP : Nat.card P = p) :
    ∃ (φ : G →* (ZMod p)ˣ) (c : P),
      orderOf c = p ∧ φ.ker = P ∧
      ∀ (g : G), g * (c : G) * g⁻¹ = (c : G) ^ (φ g : ZMod p).val := by
  classical
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨hP_trans, -⟩ := isPretransitive_and_free_of_card_prime hp P hP
  have hP_cyc : IsCyclic P := isCyclic_of_prime_card hP
  obtain ⟨c, hc_gen⟩ := hP_cyc.exists_generator
  have hc_ord : orderOf c = p := by
    have htop : Subgroup.zpowers c = ⊤ := eq_top_iff.mpr fun x _ ↦ hc_gen x
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, hP]
  have hc_val_ord : orderOf (c : G) = p := by rw [Subgroup.orderOf_coe, hc_ord]
  have hpow_surj : ∀ y : P, ∃ k : ZMod p, c ^ k.val = y := by
    intro y
    obtain ⟨m, hm⟩ := hc_gen y
    refine ⟨(m : ZMod p), ?_⟩
    have hmod : ((m : ZMod p).val : ℤ) ≡ m [ZMOD (orderOf c : ℤ)] := by
      rw [hc_ord, ← ZMod.intCast_eq_intCast_iff]
      simp
    exact ((zpow_natCast c _).symm.trans (zpow_eq_zpow_iff_modEq.mpr hmod)).trans hm
  have hpow_inj : ∀ k₁ k₂ : ZMod p, c ^ k₁.val = c ^ k₂.val → k₁ = k₂ := by
    intro k₁ k₂ h
    have hmod : k₁.val ≡ k₂.val [MOD orderOf c] := pow_eq_pow_iff_modEq.mp h
    rw [hc_ord, ← ZMod.natCast_eq_natCast_iff] at hmod
    simpa using hmod
  have hconj_mem : ∀ g : G, g * (c : G) * g⁻¹ ∈ P := fun g ↦
    ‹P.Normal›.conj_mem (c : G) c.2 g
  let rFun : G → ZMod p := fun g ↦ (hpow_surj ⟨g * (c : G) * g⁻¹, hconj_mem g⟩).choose
  have hrFun_val : ∀ g : G, g * (c : G) * g⁻¹ = (c : G) ^ (rFun g).val := fun g ↦ by
    have h := congrArg Subtype.val (hpow_surj ⟨g * (c : G) * g⁻¹, hconj_mem g⟩).choose_spec
    simpa using h.symm
  have hrFun_ne : ∀ g : G, rFun g ≠ 0 := by
    intro g h0
    have h1 : g * (c : G) * g⁻¹ = 1 := by rw [hrFun_val g, h0, ZMod.val_zero, pow_zero]
    have hc1 : (c : G) = 1 := by
      have := congrArg (fun z ↦ g⁻¹ * z * g) h1
      simpa [mul_assoc] using this
    exact hp.ne_one (hc_val_ord.symm.trans (by rw [hc1, orderOf_one]))
  have hrFun_mul : ∀ g₁ g₂ : G, rFun (g₁ * g₂) = rFun g₁ * rFun g₂ := by
    intro g₁ g₂
    apply hpow_inj
    apply Subtype.ext
    change (c : G) ^ (rFun (g₁ * g₂)).val = (c : G) ^ (rFun g₁ * rFun g₂).val
    rw [← hrFun_val (g₁ * g₂)]
    have h1 : (g₁ * g₂) * (c : G) * (g₁ * g₂)⁻¹ = g₁ * (g₂ * (c : G) * g₂⁻¹) * g₁⁻¹ := by group
    have hcp : ∀ (x y : G) (n : ℕ), x * y ^ n * x⁻¹ = (x * y * x⁻¹) ^ n := by
      intro x y n
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, ← ih]; group
    rw [h1, hrFun_val g₂, hcp, hrFun_val g₁, ← pow_mul]
    have hmod : (rFun g₁).val * (rFun g₂).val ≡ (rFun g₁ * rFun g₂).val [MOD orderOf (c : G)] := by
      rw [hc_val_ord, ← ZMod.natCast_eq_natCast_iff]
      simp
    exact pow_eq_pow_iff_modEq.mpr hmod
  let φ : G →* (ZMod p)ˣ :=
    { toFun := fun g ↦ Units.mk0 (rFun g) (hrFun_ne g)
      map_one' := by
        apply Units.ext
        change rFun 1 = 1
        apply hpow_inj
        apply Subtype.ext
        rw [Subgroup.coe_pow, Subgroup.coe_pow, ← hrFun_val 1]
        simp [ZMod.val_one p]
      map_mul' := fun g₁ g₂ ↦ Units.ext (hrFun_mul g₁ g₂) }
  refine ⟨φ, c, hc_ord, ?_, hrFun_val⟩
  ext g
  simp only [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
  change rFun g = 1 ↔ g ∈ P
  constructor
  · intro hr1
    have hcomm_c : Commute g (c : G) := by
      change g * (c : G) = (c : G) * g
      have hc' : g * (c : G) * g⁻¹ = (c : G) := by rw [hrFun_val g, hr1, ZMod.val_one p, pow_one]
      calc g * (c : G) = g * (c : G) * g⁻¹ * g := by group
        _ = (c : G) * g := by rw [hc']
    have hcomm_P : ∀ y : P, g * (y : G) = (y : G) * g := by
      intro y
      obtain ⟨k, hk⟩ := hpow_surj y
      have hy : (y : G) = (c : G) ^ k.val := by simpa using (congrArg Subtype.val hk).symm
      rw [hy]
      exact hcomm_c.pow_right k.val
    let a : Fin p := ⟨0, hp.pos⟩
    obtain ⟨n, hn⟩ := hP_trans.exists_smul_eq a (g • a)
    have hfix : ∀ x : Fin p, ((n : G)⁻¹ * g) • x = x := by
      intro x
      obtain ⟨m, rfl⟩ := hP_trans.exists_smul_eq a x
      have hnm : (n : G) * (m : G) = (m : G) * (n : G) :=
        congrArg Subtype.val (mul_comm_of_isCyclic n m)
      have hcomm_inv : ((n : G)⁻¹ * g) * (m : G) = (m : G) * ((n : G)⁻¹ * g) := by
        calc ((n : G)⁻¹ * g) * (m : G)
            = (n : G)⁻¹ * ((m : G) * g) := by rw [mul_assoc, hcomm_P m]
          _ = ((n : G)⁻¹ * ((m : G) * (n : G)) * (n : G)⁻¹) * g := by group
          _ = ((n : G)⁻¹ * ((n : G) * (m : G)) * (n : G)⁻¹) * g := by rw [hnm]
          _ = (m : G) * ((n : G)⁻¹ * g) := by group
      calc ((n : G)⁻¹ * g) • (m • a)
          = (((n : G)⁻¹ * g) * (m : G)) • a := by rw [mul_smul]; rfl
        _ = ((m : G) * ((n : G)⁻¹ * g)) • a := by rw [hcomm_inv]
        _ = (m : G) • (((n : G)⁻¹ * g) • a) := by rw [mul_smul]
        _ = (m : G) • a := by
          congr 1
          rw [mul_smul]
          change (n : G)⁻¹ • (g • a) = a
          rw [← hn]
          exact inv_smul_smul (n : G) a
        _ = m • a := rfl
    have heq : (n : G)⁻¹ * g = 1 := Subtype.ext (Equiv.ext hfix)
    exact (eq_of_inv_mul_eq_one heq) ▸ n.2
  · intro hgP
    have hcomm : g * (c : G) = (c : G) * g :=
      congrArg Subtype.val (mul_comm_of_isCyclic (⟨g, hgP⟩ : P) c)
    have hconj : g * (c : G) * g⁻¹ = (c : G) := by
      rw [hcomm, mul_inv_cancel_right]
    apply hpow_inj
    apply Subtype.ext
    change (c : G) ^ (rFun g).val = (c : G) ^ (1 : ZMod p).val
    rw [← hrFun_val g, hconj, ZMod.val_one p, pow_one]

/-- If `G ≤ Equiv.Perm (Fin p)` (`p` prime) has a normal subgroup `P` of order `p`, then `G` is
solvable, `P` and `G ⧸ P` are cyclic with `Nat.card (G ⧸ P) ∣ p - 1`, and every two-point
stabilizer in `G` is trivial. -/
private lemma structure_and_two_point_stabilizer_of_normal_card_prime {p : ℕ} (hp : p.Prime)
    {G : Subgroup (Equiv.Perm (Fin p))} (P : Subgroup G) [P.Normal] (hP : Nat.card P = p) :
    Group.IsSolvable G ∧ IsCyclic P ∧ IsCyclic (G ⧸ P) ∧ Nat.card (G ⧸ P) ∣ p - 1 ∧
      ∀ a b : Fin p, a ≠ b → ∀ g ∈ G, g a = a → g b = b → g = 1 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨hP_trans, hP_free⟩ := isPretransitive_and_free_of_card_prime hp P hP
  obtain ⟨φ, c, hc_ord, hker, hconj⟩ := exists_conjHom_ker_eq_of_normal_card_prime hp P hP
  have hP_cyc : IsCyclic P := isCyclic_of_prime_card hP
  have hU_cyc : IsCyclic (ZMod p)ˣ :=
    isCyclic_of_injective_ringHom (Units.coeHom (ZMod p)) Units.val_injective
  have hquot_equiv : G ⧸ P ≃* φ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
  have hquot_cyc : IsCyclic (G ⧸ P) :=
    isCyclic_of_injective (φ.range.subtype.comp hquot_equiv.toMonoidHom)
      (Subtype.val_injective.comp hquot_equiv.injective)
  have hquot_dvd : Nat.card (G ⧸ P) ∣ p - 1 := by
    rw [Nat.card_congr hquot_equiv.toEquiv]
    have hdvd := Subgroup.card_subgroup_dvd_card φ.range
    have hcardU : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rwa [hcardU] at hdvd
  have hP_solv : Group.IsSolvable P := isSolvable_of_isCyclic
  have hquot_solv : Group.IsSolvable (G ⧸ P) := isSolvable_of_isCyclic
  have hG_solv : Group.IsSolvable G := Group.isSolvable_of_subgroup_quotient P
  refine ⟨hG_solv, hP_cyc, hquot_cyc, hquot_dvd, ?_⟩
  intro a b hab g hg hga hgb
  let g' : G := ⟨g, hg⟩
  have htop : Subgroup.zpowers c = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hc_ord, hP])
  obtain ⟨n, hn⟩ := hP_trans.exists_smul_eq a b
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top n)
  let k : ZMod p := (m : ZMod p)
  have hn_eq : c ^ k.val = n := by
    rw [← hm, ← zpow_natCast]
    apply zpow_eq_zpow_iff_modEq.mpr
    rw [hc_ord, ← ZMod.intCast_eq_intCast_iff]
    simp [k]
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hn1 : n = 1 := by rw [← hn_eq, hk0, ZMod.val_zero, pow_zero]
    rw [hn1, one_smul] at hn
    exact hab hn
  have hconj_pow : g' * (c : G) ^ k.val * g'⁻¹ = (c : G) ^ ((φ g' : ZMod p).val * k.val) := by
    have hcp : ∀ t : ℕ, g' * (c : G) ^ t * g'⁻¹ = (g' * (c : G) * g'⁻¹) ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ s ih => rw [pow_succ, pow_succ, ← ih]; group
    rw [hcp k.val, hconj g', ← pow_mul]
  have hb_eq1 : (c ^ k.val) • a = b := hn_eq.symm ▸ hn
  have hb_eq2 : (c ^ ((φ g' : ZMod p).val * k.val)) • a = b := by
    have hinv_a : g'⁻¹ • a = a := by
      have := congrArg (fun z ↦ g'⁻¹ • z) (show g' • a = a from hga)
      simpa using this.symm
    have hact : (g' * (c : G) ^ k.val * g'⁻¹) • a = b := by
      rw [mul_smul, mul_smul, hinv_a]
      change g' • ((c ^ k.val) • a) = b
      rw [hb_eq1]
      exact hgb
    change ((c ^ ((φ g' : ZMod p).val * k.val) : P) : G) • a = b
    rw [show ((c ^ ((φ g' : ZMod p).val * k.val) : P) : G) =
      g' * (c : G) ^ k.val * g'⁻¹ by rw [hconj_pow]; simp]
    exact hact
  have hc_pow_eq : c ^ ((φ g' : ZMod p).val * k.val) = c ^ k.val := by
    have hdiff : ((c ^ ((φ g' : ZMod p).val * k.val))⁻¹ * c ^ k.val) • a = a := by
      rw [mul_smul, hb_eq1, ← hb_eq2, inv_smul_smul]
    exact eq_of_inv_mul_eq_one (hP_free _ a hdiff)
  have hmod : (φ g' : ZMod p).val * k.val ≡ k.val [MOD orderOf c] :=
    pow_eq_pow_iff_modEq.mp hc_pow_eq
  rw [hc_ord, ← ZMod.natCast_eq_natCast_iff] at hmod
  have hzk : (φ g' : ZMod p) * k = k := by simpa using hmod
  have hφ1 : φ g' = 1 :=
    Units.ext (mul_right_cancel₀ hk_ne (by simpa using hzk))
  have hg'_mem : g' ∈ P := hker ▸ hφ1
  exact congrArg Subtype.val (congrArg Subtype.val (hP_free ⟨g', hg'_mem⟩ a hga))

/-- A solvable transitive subgroup of `Equiv.Perm (Fin p)` (`p` prime) has a normal subgroup of
order `p`. -/
private lemma exists_normal_card_prime_of_isSolvable {p : ℕ} (hp : p.Prime)
    (G : Subgroup (Equiv.Perm (Fin p))) [hG_trans : MulAction.IsPretransitive G (Fin p)]
    [hG_solv : Group.IsSolvable G] :
    ∃ (N : Subgroup G) (_ : N.Normal), Nat.card N = p := by
  classical
  have hG_nontriv : (⊤ : Subgroup G) ≠ ⊥ := by
    intro htop
    have ha : (⟨0, hp.pos⟩ : Fin p) ≠ ⟨1, hp.one_lt⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    obtain ⟨g, hg⟩ := hG_trans.exists_smul_eq ⟨0, hp.pos⟩ ⟨1, hp.one_lt⟩
    have hg1 : g = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top g)
    rw [hg1, one_smul] at hg
    exact ha hg
  obtain ⟨m, hm⟩ := hG_solv.solvable
  let S : Set ℕ := {n : ℕ | Subgroup.derivedSeries G n = ⊥}
  let n₀ := Nat.find (⟨m, hm⟩ : S.Nonempty)
  have hn₀ : Subgroup.derivedSeries G n₀ = ⊥ := Nat.find_spec (⟨m, hm⟩ : S.Nonempty)
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have hzero : n₀ = 0 := by omega
    rw [hzero, Subgroup.derivedSeries_zero] at hn₀
    exact hG_nontriv hn₀
  let k := n₀ - 1
  have hk_ne : Subgroup.derivedSeries G k ≠ ⊥ := Nat.find_min (⟨m, hm⟩ : S.Nonempty) (by omega)
  have hk_bot : Subgroup.derivedSeries G (k + 1) = ⊥ := by
    simpa [k, Nat.sub_add_cancel hn₀_pos] using hn₀
  let N : Subgroup G := Subgroup.derivedSeries G k
  have hN_norm : N.Normal := Subgroup.derivedSeries_normal (G := G) k
  have hN_comm : ∀ x y : N, x * y = y * x := by
    intro x y
    have hcomm_mem : ⁅(x : G), (y : G)⁆ ∈ Subgroup.derivedSeries G (k + 1) := by
      rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator x.2 y.2
    rw [hk_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm_mem
    exact Subtype.ext hcomm_mem
  have horb_eq : ∀ a b : Fin p,
      Nat.card (MulAction.orbit N a) = Nat.card (MulAction.orbit N b) := by
    intro a b
    obtain ⟨g, rfl⟩ := hG_trans.exists_smul_eq a b
    apply Nat.card_congr
    refine
      { toFun := fun ⟨x, hx⟩ ↦ ⟨g • x, ?_⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨g⁻¹ • y, ?_⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (inv_smul_smul g x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (smul_inv_smul g y) }
    · obtain ⟨n, rfl⟩ := hx
      refine ⟨⟨g * (n : G) * g⁻¹, hN_norm.conj_mem (n : G) n.2 g⟩, ?_⟩
      change (g * (n : G) * g⁻¹) • (g • a) = g • ((n : G) • a)
      simp [mul_smul]
    · obtain ⟨n, rfl⟩ := hy
      refine ⟨⟨g⁻¹ * (n : G) * g, by simpa using hN_norm.conj_mem (n : G) n.2 g⁻¹⟩, ?_⟩
      change (g⁻¹ * (n : G) * g) • a = g⁻¹ • ((n : G) • (g • a))
      simp [mul_smul]
  let a₀ : Fin p := ⟨0, hp.pos⟩
  have hdvd_p : Nat.card (MulAction.orbit N a₀) ∣ p := by
    have h := card_dvd_of_forall_orbit_card_eq (H := N) (X := Fin p)
      (Nat.card (MulAction.orbit N a₀)) fun b ↦ horb_eq b a₀
    rwa [Fintype.card_fin] at h
  have hgt1 : 1 < Nat.card (MulAction.orbit N a₀) := by
    have hex : ∃ n : N, n ≠ 1 := by
      by_contra h
      push Not at h
      exact hk_ne (eq_bot_iff.mpr fun x hx ↦ congrArg Subtype.val (h ⟨x, hx⟩))
    obtain ⟨n, hn1⟩ := hex
    have hmove : ∃ b : Fin p, n • b ≠ b := by
      by_contra hfix
      push Not at hfix
      exact hn1 (Subtype.ext (Subtype.ext (Equiv.ext hfix)))
    obtain ⟨b, hb⟩ := hmove
    rw [horb_eq a₀ b, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr
      ⟨⟨n • b, MulAction.mem_orbit b n⟩, ⟨b, MulAction.mem_orbit_self b⟩,
        fun h ↦ hb (congrArg Subtype.val h)⟩
  have horb_p : Nat.card (MulAction.orbit N a₀) = p := by
    rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hp'
    · omega
    · exact hp'
  have hN_trans : MulAction.IsPretransitive N (Fin p) := by
    constructor
    intro a b
    have hcard : (MulAction.orbit N a).toFinset.card = Fintype.card (Fin p) := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, horb_eq a a₀, horb_p, Fintype.card_fin]
    exact Set.mem_toFinset.mp (Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ b)
  have hstab_bot : MulAction.stabilizer N a₀ = ⊥ := by
    rw [eq_bot_iff]
    intro n hn
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨m, rfl⟩ := hN_trans.exists_smul_eq a₀ x
    change n • (m • a₀) = m • a₀
    rw [← mul_smul, hN_comm n m, mul_smul]
    congr 1
  have hN_card : Nat.card N = p := by
    have hcard := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N a₀
    simp_rw [← Nat.card_eq_fintype_card] at hcard
    rw [horb_p, hstab_bot, Subgroup.card_bot, mul_one] at hcard
    exact hcard.symm
  exact ⟨N, hN_norm, hN_card⟩

/-- If a transitive subgroup `G ≤ Equiv.Perm (Fin p)` (`p` prime) has trivial two-point
stabilizers, then `G` has a unique (hence normal) Sylow `p`-subgroup of order `p`. -/
private lemma exists_normal_card_prime_of_two_point_stabilizer_eq_bot {p : ℕ} (hp : p.Prime)
    (G : Subgroup (Equiv.Perm (Fin p))) [hG_trans : MulAction.IsPretransitive G (Fin p)]
    (h2 : ∀ a b : Fin p, a ≠ b → ∀ g ∈ G, g a = a → g b = b → g = 1) :
    ∃ (P : Subgroup G) (_ : P.Normal), Nat.card P = p := by
  classical
  have hfact : Fact p.Prime := ⟨hp⟩
  let a₀ : Fin p := ⟨0, hp.pos⟩
  let d : ℕ := Nat.card (MulAction.stabilizer G a₀)
  have hstab_card : ∀ a : Fin p, Nat.card (MulAction.stabilizer G a) = d := by
    intro a
    obtain ⟨g, rfl⟩ := hG_trans.exists_smul_eq a₀ a
    apply Nat.card_congr
    refine
      { toFun := fun ⟨x, hx⟩ ↦ ⟨g⁻¹ * x * g, ?_⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨g * y * g⁻¹, ?_⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by group)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by group) }
    · change (g⁻¹ * x * g) • a₀ = a₀
      rw [mul_smul, mul_smul, show x • (g • a₀) = g • a₀ from hx, inv_smul_smul]
    · change (g * y * g⁻¹) • (g • a₀) = g • a₀
      rw [mul_smul, mul_smul, inv_smul_smul, show y • a₀ = a₀ from hy]
  have hG_card : Nat.card G = p * d := by
    have horb : MulAction.orbit G a₀ = Set.univ := by
      ext b
      simp only [Set.mem_univ, iff_true]
      exact hG_trans.exists_smul_eq a₀ b
    have hcard := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G a₀
    simp_rw [← Nat.card_eq_fintype_card] at hcard
    rw [horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin] at hcard
    exact hcard.symm
  have hd_pos : 1 ≤ d := Nat.card_pos
  have hd_dvd : d ∣ p - 1 := by
    let H := MulAction.stabilizer G a₀
    let X := {b : Fin p // b ≠ a₀}
    let instAct : MulAction H X :=
      { smul := fun h b ↦ ⟨h.1 • b.1, fun heq ↦ b.2
          (MulAction.injective h.1 (heq.trans (show h.1 • a₀ = a₀ from h.2).symm))⟩
        one_smul := fun b ↦ Subtype.ext (one_smul _ _)
        mul_smul := fun h₁ h₂ b ↦ Subtype.ext (mul_smul _ _ _) }
    have hfree : ∀ (x : X) (h : H), instAct.smul h x = x → h = 1 := fun x h hh ↦
      Subtype.ext (Subtype.ext (h2 a₀ x.1 x.2.symm h.1.1 h.1.2 h.2 (congrArg Subtype.val hh)))
    have hdvd := @card_dvd_card_of_free_action H X _ _ _ instAct hfree
    have hX_card : Fintype.card X = p - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rwa [← Nat.card_eq_fintype_card, hX_card] at hdvd
  have hp_ndvd_d : ¬ p ∣ d := by
    intro hpd
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hpd.trans hd_dvd)
    exact (Nat.sub_lt hp.pos Nat.one_pos).not_ge hle
  obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card' p (⟨d, hG_card⟩ : p ∣ Nat.card G)
  let P : Subgroup G := Subgroup.zpowers c
  have hP_card : Nat.card P = p := by rw [Nat.card_zpowers, hc_ord]
  have hP_disj_stab : ∀ (x : G), x ∈ P → x ≠ 1 → ∀ a : Fin p, x ∉ MulAction.stabilizer G a := by
    intro x hxP hx1 a hxa
    have hx_ord : orderOf x = p := by
      have hdvd : orderOf (⟨x, hxP⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard (⟨x, hxP⟩ : P)
      rw [hP_card, ← Subgroup.orderOf_coe (H := P) ⟨x, hxP⟩] at hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
      · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
      · exact hp'
    have hdvd_d : orderOf x ∣ d := by
      have h1 :
          orderOf (⟨x, hxa⟩ : MulAction.stabilizer G a) ∣ Nat.card (MulAction.stabilizer G a) :=
        orderOf_dvd_natCard (⟨x, hxa⟩ : MulAction.stabilizer G a)
      rw [hstab_card a, ← Subgroup.orderOf_coe (H := MulAction.stabilizer G a) ⟨x, hxa⟩] at h1
      exact h1
    exact hp_ndvd_d (hx_ord ▸ hdvd_d)
  let S : Fin p → Finset G := fun a ↦ (MulAction.stabilizer G a : Set G).toFinset.erase 1
  let T : Finset G := (P : Set G).toFinset.erase 1
  have hS_card : ∀ a : Fin p, (S a).card = d - 1 := fun a ↦ by
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr (Subgroup.one_mem _)),
      Set.toFinset_card, ← Nat.card_eq_fintype_card]
    change Nat.card (MulAction.stabilizer G a) - 1 = d - 1
    rw [hstab_card a]
  have hT_card : T.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr (Subgroup.one_mem _)),
      Set.toFinset_card, ← Nat.card_eq_fintype_card]
    change Nat.card P - 1 = p - 1
    rw [hP_card]
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p)) S := by
    intro a _ b _ hab
    change Disjoint (S a) (S b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_erase, Set.mem_toFinset] at hxa hxb
    exact hxa.1 (Subtype.ext (h2 a b hab x.1 x.2 hxa.2 hxb.2))
  have hT_disj : Disjoint T (Finset.univ.biUnion S) := by
    rw [Finset.disjoint_left]
    intro x hxT hxS
    rw [Finset.mem_erase, Set.mem_toFinset] at hxT
    rw [Finset.mem_biUnion] at hxS
    obtain ⟨a, -, hxa⟩ := hxS
    rw [Finset.mem_erase, Set.mem_toFinset] at hxa
    exact hP_disj_stab x hxT.2 hxT.1 a hxa.2
  have hunion_card : (insert (1 : G) (T ∪ Finset.univ.biUnion S)).card = Fintype.card G := by
    rw [Finset.card_insert_of_notMem (by simp [T, S]), Finset.card_union_of_disjoint hT_disj,
      Finset.card_biUnion hS_disj, hT_card]
    simp_rw [hS_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, hG_card]
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc p - 1 + p * (d - 1) + 1 = (p - 1 + 1) + p * (d - 1) := by omega
      _ = p + p * (d - 1) := by rw [Nat.sub_add_cancel hp1]
      _ = p * (1 + (d - 1)) := by ring
      _ = p * d := by rw [Nat.add_sub_cancel' hd_pos]
  have hunion_univ : insert (1 : G) (T ∪ Finset.univ.biUnion S) = Finset.univ :=
    Finset.eq_univ_of_card _ hunion_card
  have hmem_P_iff : ∀ x : G, x ∈ P ↔ x = 1 ∨ ∀ a : Fin p, x • a ≠ a := by
    intro x
    constructor
    · intro hxP
      by_cases hx1 : x = 1
      · exact Or.inl hx1
      · exact Or.inr fun a hxa ↦ hP_disj_stab x hxP hx1 a hxa
    · rintro (rfl | hnofix)
      · exact P.one_mem
      · have hx_in : x ∈ insert (1 : G) (T ∪ Finset.univ.biUnion S) :=
          hunion_univ ▸ Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at hx_in
        rcases hx_in with rfl | hxT | ⟨a, hxa⟩
        · exact P.one_mem
        · exact Set.mem_toFinset.mp (Finset.mem_of_mem_erase hxT)
        · exact False.elim (hnofix a (Set.mem_toFinset.mp (Finset.mem_of_mem_erase hxa)))
  have hP_norm : P.Normal := by
    constructor
    intro x hx g
    rw [hmem_P_iff] at hx ⊢
    rcases hx with rfl | hnofix
    · exact Or.inl (by simp)
    · right
      intro a hfix
      have : x • (g⁻¹ • a) = g⁻¹ • a := by
        have h1 := congrArg (fun z ↦ g⁻¹ • z) hfix
        simpa [mul_smul] using h1
      exact hnofix (g⁻¹ • a) this
  exact ⟨P, hP_norm, hP_card⟩

/-- **Galois' characterization of solvable transitive permutation groups of prime degree**:
a transitive subgroup `G` of `Equiv.Perm (Fin p)` (`p` prime) is solvable if and only if every
non-identity element of `G` fixes at most one point of `Fin p` (i.e., every two-point stabilizer
is trivial). -/
theorem isSolvable_transitive_perm_prime_iff_two_point_stabilizer_eq_bot
    {p : ℕ} (hp : p.Prime) (G : Subgroup (Equiv.Perm (Fin p)))
    [MulAction.IsPretransitive G (Fin p)] :
    Group.IsSolvable G ↔
      ∀ a b : Fin p, a ≠ b → ∀ g ∈ G, g a = a → g b = b → g = 1 := by
  constructor
  · intro _
    obtain ⟨N, _, hN_card⟩ := exists_normal_card_prime_of_isSolvable hp G
    exact (structure_and_two_point_stabilizer_of_normal_card_prime hp N hN_card).2.2.2.2
  · intro h2
    obtain ⟨P, _, hP_card⟩ :=
      exists_normal_card_prime_of_two_point_stabilizer_eq_bot hp G h2
    exact (structure_and_two_point_stabilizer_of_normal_card_prime hp P hP_card).1

/-- Every solvable transitive subgroup `G` of `Equiv.Perm (Fin p)` (`p` prime) contains a normal
cyclic subgroup `N` of order `p` whose quotient `G ⧸ N` is cyclic of order dividing `p - 1`. -/
theorem exists_normal_prime_order_cyclic_quotient_of_transitive_perm_prime
    {p : ℕ} (hp : p.Prime) (G : Subgroup (Equiv.Perm (Fin p)))
    [MulAction.IsPretransitive G (Fin p)] [Group.IsSolvable G] :
    ∃ (N : Subgroup G) (_ : N.Normal),
      Nat.card N = p ∧ IsCyclic N ∧ IsCyclic (G ⧸ N) ∧ Nat.card (G ⧸ N) ∣ p - 1 := by
  obtain ⟨N, hN_norm, hN_card⟩ := exists_normal_card_prime_of_isSolvable hp G
  obtain ⟨-, hN_cyc, hQ_cyc, hQ_dvd, -⟩ :=
    structure_and_two_point_stabilizer_of_normal_card_prime hp N hN_card
  exact ⟨N, hN_norm, hN_card, hN_cyc, hQ_cyc, hQ_dvd⟩

/-! ### Part 2: Cyclic Galois extensions in `ℂ` lie in `solvableByRad` -/

/-- If `B / A` is a finite cyclic Galois extension embedded over `K : Subfield ℂ` into `ℂ` via
`φ : B →ₐ[K] ℂ` and the image of `A` lies in `solvableByRad K ℂ`, then the image of `B` also lies
in `solvableByRad K ℂ`. -/
private lemma map_le_solvableByRad_of_isGalois_isCyclic
    {K : Subfield ℂ} {A B : Type*} [Field A] [Field B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [FiniteDimensional A B] [IsGalois A B] [IsCyclic (B ≃ₐ[A] B)]
    (φ : B →ₐ[K] ℂ)
    (hA : ∀ a : A, φ (algebraMap A B a) ∈ solvableByRad K ℂ) :
    ∀ b : B, φ b ∈ solvableByRad K ℂ := by
  let ψ : A →ₐ[K] ℂ := φ.comp (IsScalarTower.toAlgHom K A B)
  let A₀ : Subfield ℂ := ψ.toRingHom.fieldRange
  let eA : A ≃+* A₀ := RingEquiv.ofBijective ψ.toRingHom.rangeRestrictField
    ⟨fun x y hxy ↦ ψ.injective (congrArg Subtype.val hxy),
     fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let B₀ : IntermediateField A₀ ℂ :=
    { carrier := Set.range φ
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul φ x y⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add φ x y⟩
      inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x⁻¹, map_inv₀ φ x⟩
      algebraMap_mem' := by rintro ⟨_, ⟨a, rfl⟩⟩; exact ⟨algebraMap A B a, rfl⟩ }
  let fB : B →+* B₀ :=
    { toFun := fun b ↦ ⟨φ b, ⟨b, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y) }
  let eB : B ≃+* B₀ := RingEquiv.ofBijective fB
    ⟨fun x y hxy ↦ φ.injective (congrArg Subtype.val hxy),
     by rintro ⟨_, ⟨b, rfl⟩⟩; exact ⟨b, rfl⟩⟩
  have hcomp : (algebraMap A₀ B₀).comp (eA : A →+* A₀) =
      (eB : B →+* B₀).comp (algebraMap A B) := by ext a; rfl
  have hgalB₀ : IsGalois A₀ B₀ := IsGalois.of_equiv_equiv (f := eA) (g := eB) hcomp
  let autEquiv : (B ≃ₐ[A] B) ≃* (B₀ ≃ₐ[A₀] B₀) :=
    { toFun := fun σ ↦
        { toRingEquiv := (eB.symm.trans σ.toRingEquiv).trans eB
          commutes' := fun a₀ ↦ by
            obtain ⟨a, rfl⟩ := eA.surjective a₀
            change eB (σ (eB.symm (algebraMap A₀ B₀ (eA a)))) = algebraMap A₀ B₀ (eA a)
            have h1 : algebraMap A₀ B₀ (eA a) = eB (algebraMap A B a) :=
              congrArg (fun f : A →+* B₀ ↦ f a) hcomp
            rw [h1, eB.symm_apply_apply, σ.commutes] }
      invFun := fun τ ↦
        { toRingEquiv := (eB.trans τ.toRingEquiv).trans eB.symm
          commutes' := fun a ↦ by
            change eB.symm (τ (eB (algebraMap A B a))) = algebraMap A B a
            have h1 : eB (algebraMap A B a) = algebraMap A₀ B₀ (eA a) :=
              (congrArg (fun f : A →+* B₀ ↦ f a) hcomp).symm
            rw [h1, τ.commutes, ← h1, eB.symm_apply_apply] }
      left_inv := fun σ ↦ by ext b; simp
      right_inv := fun τ ↦ by ext b; simp
      map_mul' := fun σ₁ σ₂ ↦ by ext b; simp }
  have hfinAutB₀ : Finite (B₀ ≃ₐ[A₀] B₀) := Finite.of_equiv _ autEquiv.toEquiv
  have hfdB₀ : FiniteDimensional A₀ B₀ := IsGalois.finiteDimensional_of_finite A₀ B₀
  have hcycB₀ : IsCyclic (B₀ ≃ₐ[A₀] B₀) :=
    isCyclic_of_injective autEquiv.symm.toMonoidHom autEquiv.symm.injective
  let n : ℕ := Module.finrank A₀ B₀
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_ne
  let L₀ : IntermediateField A₀ ℂ := A₀⟮ζ⟯
  let E₀ : IntermediateField A₀ ℂ := B₀ ⊔ L₀
  have hA₀_sub : ∀ z : ℂ, z ∈ A₀ → z ∈ solvableByRad K ℂ := by
    rintro z ⟨a, rfl⟩; exact hA a
  have hζ_solv : ζ ∈ solvableByRad K ℂ :=
    solvableByRad.rad_mem hn_ne (by rw [hζ.pow_eq_one]; exact (solvableByRad K ℂ).one_mem)
  have hL₀_sub : ∀ z : ℂ, z ∈ L₀ → z ∈ solvableByRad K ℂ := by
    let S : IntermediateField A₀ ℂ :=
      { carrier := {z : ℂ | z ∈ solvableByRad K ℂ}
        mul_mem' := fun hx hy ↦ (solvableByRad K ℂ).mul_mem hx hy
        add_mem' := fun hx hy ↦ (solvableByRad K ℂ).add_mem hx hy
        inv_mem' := fun _ hx ↦ (solvableByRad K ℂ).inv_mem hx
        algebraMap_mem' := fun a₀ ↦ hA₀_sub a₀ a₀.2 }
    have hle : L₀ ≤ S := IntermediateField.adjoin_simple_le_iff.mpr hζ_solv
    exact fun z hz ↦ hle hz
  let B' : IntermediateField A₀ E₀ := B₀.comap E₀.val
  let L' : IntermediateField A₀ E₀ := L₀.comap E₀.val
  have hsup : B' ⊔ L' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmap : (B' ⊔ L').map E₀.val = B₀ ⊔ L₀ := by
      rw [IntermediateField.map_sup]
      congr 1 <;>
      · ext z
        simp only [IntermediateField.mem_map, IntermediateField.coe_val]
        refine ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz ↦ ⟨⟨z, ?_⟩, hz, rfl⟩⟩
        first | exact le_sup_left (a := B₀) (b := L₀) hz
              | exact le_sup_right (a := B₀) (b := L₀) hz
    have hx : (x : ℂ) ∈ B₀ ⊔ L₀ := x.2
    rw [← hmap] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact (Subtype.ext hyx) ▸ hy
  let eB' : B' ≃ₐ[A₀] B₀ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, le_sup_left (a := B₀) (b := L₀) y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hgalB' : IsGalois A₀ B' := IsGalois.of_algEquiv eB'.symm
  have hnormB' : Normal A₀ B' := hgalB'.to_normal
  have hfdB' : FiniteDimensional A₀ B' := eB'.symm.toLinearEquiv.finiteDimensional
  have hgalE₀ : IsGalois L' E₀ := IsGalois.sup_right B' L' hsup
  have hrestr_inj := IntermediateField.restrictRestrictAlgEquivMapHom_injective B' L' hsup
  let autB'Equiv : (B' ≃ₐ[A₀] B') ≃* (B₀ ≃ₐ[A₀] B₀) :=
    { toFun := fun σ ↦ (eB'.symm.trans σ).trans eB'
      invFun := fun τ ↦ (eB'.trans τ).trans eB'.symm
      left_inv := fun σ ↦ AlgEquiv.ext fun x ↦ by
        change eB'.symm (eB' (σ (eB'.symm (eB' x)))) = σ x
        simp
      right_inv := fun τ ↦ AlgEquiv.ext fun x ↦ by
        change eB' (eB'.symm (τ (eB' (eB'.symm x)))) = τ x
        simp
      map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun x ↦ by
        change eB' ((σ₁ * σ₂) (eB'.symm x)) = eB' (σ₁ (eB'.symm (eB' (σ₂ (eB'.symm x)))))
        simp [AlgEquiv.mul_apply] }
  have hcycB' : IsCyclic (B' ≃ₐ[A₀] B') :=
    isCyclic_of_injective autB'Equiv.toMonoidHom autB'Equiv.injective
  have hfinB' : Finite (B' ≃ₐ[A₀] B') := Finite.of_equiv _ autB'Equiv.symm.toEquiv
  have hfinAutE₀ : Finite (E₀ ≃ₐ[L'] E₀) := Finite.of_injective _ hrestr_inj
  have hfdE₀ : FiniteDimensional L' E₀ := IsGalois.finiteDimensional_of_finite L' E₀
  have hcycE₀ : IsCyclic (E₀ ≃ₐ[L'] E₀) := isCyclic_of_injective _ hrestr_inj
  let d : ℕ := Module.finrank L' E₀
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_dvd : d ∣ n := by
    have hcardE₀ : Nat.card (E₀ ≃ₐ[L'] E₀) = d := IsGalois.card_aut_eq_finrank L' E₀
    have hcardB' : Nat.card (B' ≃ₐ[A₀] B') = n := by
      rw [Nat.card_congr autB'Equiv.toEquiv, IsGalois.card_aut_eq_finrank A₀ B₀]
    rw [← hcardE₀, ← hcardB']
    let ρ := IntermediateField.restrictRestrictAlgEquivMapHom A₀ B' L' E₀
    have heq : Nat.card (E₀ ≃ₐ[L'] E₀) = Nat.card ρ.range :=
      Nat.card_congr (Equiv.ofBijective _ ⟨fun x y h ↦ hrestr_inj (congrArg Subtype.val h),
        by rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨x, rfl⟩⟩)
    rw [heq]
    exact Subgroup.card_subgroup_dvd_card ρ.range
  have hζ_mem_L' : ζ ∈ L₀ := IntermediateField.mem_adjoin_simple_self A₀ ζ
  let ζL' : L' := ⟨⟨ζ, le_sup_right (a := B₀) (b := L₀) hζ_mem_L'⟩, hζ_mem_L'⟩
  have hζL'_prim : IsPrimitiveRoot ζL' n :=
    IsPrimitiveRoot.of_map_of_injective (f := (E₀.val.comp L'.val).toRingHom)
      hζ (fun x y h ↦ Subtype.ext (Subtype.ext h))
  obtain ⟨k, hk⟩ := hd_dvd
  have hprim_d : (primitiveRoots d L').Nonempty :=
    ⟨ζL' ^ k, (mem_primitiveRoots hd_pos).mpr (hζL'_prim.pow hn_pos (mul_comm d k ▸ hk))⟩
  obtain ⟨α, ⟨a, ha⟩, hgen⟩ := exists_root_adjoin_eq_top_of_isCyclic L' E₀ hprim_d
  have hα_solv : (α : ℂ) ∈ solvableByRad K ℂ := by
    apply solvableByRad.rad_mem hd_pos.ne'
    have hpow : (α : ℂ) ^ d = (a.1.1 : ℂ) := by
      simpa using (congrArg (fun x : E₀ ↦ (x : ℂ)) ha).symm
    rw [hpow]
    exact hL₀_sub a.1.1 a.2
  have hE₀_solv : ∀ x : E₀, (x : ℂ) ∈ solvableByRad K ℂ := by
    let S : IntermediateField L' E₀ :=
      { carrier := {x : E₀ | (x : ℂ) ∈ solvableByRad K ℂ}
        mul_mem' := fun hx hy ↦ (solvableByRad K ℂ).mul_mem hx hy
        add_mem' := fun hx hy ↦ (solvableByRad K ℂ).add_mem hx hy
        inv_mem' := fun _ hx ↦ (solvableByRad K ℂ).inv_mem hx
        algebraMap_mem' := fun l ↦ hL₀_sub l.1.1 l.2 }
    have hle : L'⟮α⟯ ≤ S := IntermediateField.adjoin_simple_le_iff.mpr hα_solv
    rw [hgen] at hle
    exact fun x ↦ hle trivial
  intro b
  exact hE₀_solv ⟨φ b, le_sup_left (a := B₀) (b := L₀) ⟨b, rfl⟩⟩

/-! ### Part 3: Galois' Theorem for prime-degree irreducible polynomials -/

private lemma mem_fixingSubgroup_adjoin_of_forall {F E : Type*} [Field F] [Field E] [Algebra F E]
    {S : Set E} {σ : E ≃ₐ[F] E} (hσ : ∀ x ∈ S, σ x = x) :
    σ ∈ (IntermediateField.adjoin F S).fixingSubgroup := by
  let Fix : IntermediateField F E :=
    { carrier := {x : E | σ x = x}
      mul_mem' := fun {a b} ha hb ↦ by
        change σ a = a at ha; change σ b = b at hb; change σ (a * b) = a * b
        rw [map_mul, ha, hb]
      add_mem' := fun {a b} ha hb ↦ by
        change σ a = a at ha; change σ b = b at hb; change σ (a + b) = a + b
        rw [map_add, ha, hb]
      inv_mem' := fun {a} ha ↦ by
        change σ a = a at ha; change σ a⁻¹ = a⁻¹
        rw [map_inv₀, ha]
      algebraMap_mem' := fun c ↦ σ.commutes c }
  have hle : IntermediateField.adjoin F S ≤ Fix := IntermediateField.adjoin_le_iff.mpr hσ
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ hle hx

/-- Helper: `Group.IsSolvable f.Gal` is equivalent to the two-point generation condition in `ℂ`,
and implies `IsPolySolvableByRadicals f`, for irreducible prime-degree `f : K[X]`. -/
private lemma isSolvable_gal_iff_two_roots_generate {K : Subfield ℂ} {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) :
    (Group.IsSolvable f.Gal ↔
      ∀ α β : ℂ, aeval α f = 0 → aeval β f = 0 → α ≠ β →
        IntermediateField.adjoin K (f.rootSet ℂ) =
          IntermediateField.adjoin K ({α, β} : Set ℂ)) ∧
    (Group.IsSolvable f.Gal → IsPolySolvableByRadicals f) := by
  classical
  let E := IntermediateField.adjoin K (f.rootSet ℂ)
  have hspl : f.IsSplittingField K E :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hfd : FiniteDimensional K E := IsSplittingField.finiteDimensional E f
  have hgal : IsGalois K E := IsGalois.of_separable_splitting_field (p := f) hf.separable
  let eSpl : f.SplittingField ≃ₐ[K] E := (Polynomial.IsSplittingField.algEquiv E f).symm
  let eGal : f.Gal ≃* (E ≃ₐ[K] E) :=
    { toFun := fun σ ↦ (eSpl.symm.trans σ).trans eSpl
      invFun := fun τ ↦ (eSpl.trans τ).trans eSpl.symm
      left_inv := fun σ ↦ AlgEquiv.ext fun x ↦ by
        change eSpl.symm (eSpl (σ (eSpl.symm (eSpl x)))) = σ x
        simp
      right_inv := fun τ ↦ AlgEquiv.ext fun x ↦ by
        change eSpl (eSpl.symm (τ (eSpl (eSpl.symm x)))) = τ x
        simp
      map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun x ↦ by
        change eSpl ((σ₁ * σ₂) (eSpl.symm x)) = eSpl (σ₁ (eSpl.symm (eSpl (σ₂ (eSpl.symm x)))))
        simp
        rfl }
  have hcard : Fintype.card (f.rootSet E) = f.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hf.separable hspl.splits
  let eRoot : f.rootSet E ≃ Fin f.natDegree := Fintype.equivFinOfCardEq hcard
  let actRoot : (E ≃ₐ[K] E) →* Equiv.Perm (f.rootSet E) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨σ x, mem_rootSet.mpr ⟨hf.ne_zero, by
            rw [Polynomial.aeval_algHom_apply, (mem_rootSet.mp x.2).2, map_zero]⟩⟩
          invFun := fun x ↦ ⟨σ.symm x, mem_rootSet.mpr ⟨hf.ne_zero, by
            rw [Polynomial.aeval_algHom_apply, (mem_rootSet.mp x.2).2, map_zero]⟩⟩
          left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x)
          right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x) }
      map_one' := by ext x; rfl
      map_mul' := fun σ₁ σ₂ ↦ by ext x; rfl }
  let permCongrMul : Equiv.Perm (f.rootSet E) ≃* Equiv.Perm (Fin f.natDegree) :=
    { toFun := eRoot.permCongr
      invFun := eRoot.symm.permCongr
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun τ ↦ by ext i; simp
      map_mul' := fun σ₁ σ₂ ↦ by ext i; simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply] }
  let ρ : (E ≃ₐ[K] E) →* Equiv.Perm (Fin f.natDegree) :=
    permCongrMul.toMonoidHom.comp actRoot
  have hρ_apply : ∀ (σ : E ≃ₐ[K] E) (x : f.rootSet E), ρ σ (eRoot x) = eRoot (actRoot σ x) := by
    intro σ x
    change eRoot (actRoot σ (eRoot.symm (eRoot x))) = eRoot (actRoot σ x)
    rw [eRoot.symm_apply_apply]
  have hρ_inj : Function.Injective ρ := by
    intro σ₁ σ₂ h12
    have hact : actRoot σ₁ = actRoot σ₂ := permCongrMul.injective h12
    have hfix : σ₁⁻¹ * σ₂ ∈ (IntermediateField.adjoin K (f.rootSet E)).fixingSubgroup := by
      apply mem_fixingSubgroup_adjoin_of_forall
      intro r hr
      have hxr := congrArg (fun π : Equiv.Perm (f.rootSet E) ↦ (π ⟨r, hr⟩ : E)) hact
      change σ₁ r = σ₂ r at hxr
      change σ₁.symm (σ₂ r) = r
      rw [← hxr, σ₁.symm_apply_apply]
    have htop : IntermediateField.adjoin K (f.rootSet E) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y ∈ Algebra.adjoin K (f.rootSet E) := hspl.adjoin_rootSet ▸ Algebra.mem_top
      exact (Algebra.adjoin_le_iff.mpr (IntermediateField.subset_adjoin K (f.rootSet E))) hy
    rw [htop, IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hfix
    exact eq_of_inv_mul_eq_one hfix
  let G : Subgroup (Equiv.Perm (Fin f.natDegree)) := ρ.range
  let eAutG : (E ≃ₐ[K] E) ≃* G := MulEquiv.ofBijective ρ.rangeRestrict
    ⟨fun a b h ↦ hρ_inj (congrArg Subtype.val h), by rintro ⟨_, ⟨σ, rfl⟩⟩; exact ⟨σ, rfl⟩⟩
  have htrans_E : MulAction.IsPretransitive (E ≃ₐ[K] E) (f.rootSet E) :=
    TauCeti.isPretransitive_rootSet_of_irreducible hf
  have hG_trans : MulAction.IsPretransitive G (Fin f.natDegree) := by
    constructor
    intro i j
    obtain ⟨σ, hσ⟩ := htrans_E.exists_smul_eq (eRoot.symm i) (eRoot.symm j)
    refine ⟨eAutG σ, ?_⟩
    change eRoot (actRoot σ (eRoot.symm i)) = j
    have : actRoot σ (eRoot.symm i) = eRoot.symm j := Subtype.ext (congrArg Subtype.val hσ)
    rw [this, eRoot.apply_symm_apply]
  have hsolv_iff_G : Group.IsSolvable f.Gal ↔ Group.IsSolvable G := by
    let e := eGal.trans eAutG
    exact ⟨fun _ ↦ Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective,
      fun _ ↦ Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective⟩
  have haeval_E : ∀ x : E, aeval x f = 0 ↔ aeval (x : ℂ) f = 0 := fun x ↦ by
    have h := Polynomial.aeval_algHom_apply E.val x f
    change aeval (x : ℂ) f = E.val (aeval x f) at h
    rw [h]
    exact ⟨fun hx ↦ by rw [hx, map_zero], fun hx ↦ E.val.injective (hx.trans (map_zero E.val).symm)⟩
  have htwo_iff :
      (∀ i j : Fin f.natDegree, i ≠ j → ∀ g ∈ G, g i = i → g j = j → g = 1) ↔
        ∀ α β : ℂ, aeval α f = 0 → aeval β f = 0 → α ≠ β →
          E = IntermediateField.adjoin K ({α, β} : Set ℂ) := by
    constructor
    · intro h2 α β hα hβ hαβ
      let aE : E := ⟨α, IntermediateField.subset_adjoin K (f.rootSet ℂ)
        (mem_rootSet.mpr ⟨hf.ne_zero, hα⟩)⟩
      let bE : E := ⟨β, IntermediateField.subset_adjoin K (f.rootSet ℂ)
        (mem_rootSet.mpr ⟨hf.ne_zero, hβ⟩)⟩
      have haE_root : aE ∈ f.rootSet E := mem_rootSet.mpr ⟨hf.ne_zero, (haeval_E aE).mpr hα⟩
      have hbE_root : bE ∈ f.rootSet E := mem_rootSet.mpr ⟨hf.ne_zero, (haeval_E bE).mpr hβ⟩
      let L : IntermediateField K E := IntermediateField.adjoin K ({aE, bE} : Set E)
      have hL_fix : L.fixingSubgroup = ⊥ := by
        rw [eq_bot_iff]
        intro σ hσ
        rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
        have hσa : σ aE = aE := hσ aE (IntermediateField.subset_adjoin K _ (by simp))
        have hσb : σ bE = bE := hσ bE (IntermediateField.subset_adjoin K _ (by simp))
        have hij : eRoot ⟨aE, haE_root⟩ ≠ eRoot ⟨bE, hbE_root⟩ := fun h ↦
          hαβ (congrArg (fun x : f.rootSet E ↦ (x.1 : ℂ)) (eRoot.injective h))
        have hρ1 : ρ σ = 1 :=
          h2 (eRoot ⟨aE, haE_root⟩) (eRoot ⟨bE, hbE_root⟩) hij (ρ σ) ⟨σ, rfl⟩
            (by rw [hρ_apply]; exact congrArg eRoot (Subtype.ext hσa))
            (by rw [hρ_apply]; exact congrArg eRoot (Subtype.ext hσb))
        exact hρ_inj (hρ1.trans (map_one ρ).symm)
      have hL_top : L = ⊤ := by
        rw [← IsGalois.fixedField_fixingSubgroup L, hL_fix, IntermediateField.fixedField_bot]
      have hmap : L.map E.val = IntermediateField.adjoin K ({α, β} : Set ℂ) := by
        rw [IntermediateField.adjoin_map]
        simp [aE, bE]
      rw [← hmap, hL_top]
      ext z
      simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and,
        IntermediateField.coe_val]
      exact ⟨fun hz ↦ ⟨⟨z, hz⟩, rfl⟩, fun ⟨w, hw⟩ ↦ hw ▸ w.2⟩
    · intro hgen i j hij g hg hgi hgj
      obtain ⟨σ, rfl⟩ := hg
      let aR : f.rootSet E := eRoot.symm i
      let bR : f.rootSet E := eRoot.symm j
      have hab : (aR.1 : ℂ) ≠ (bR.1 : ℂ) := fun h ↦
        hij (by simpa [aR, bR] using congrArg eRoot (Subtype.ext (Subtype.ext h) : aR = bR))
      have haC : aeval (aR.1 : ℂ) f = 0 := (haeval_E aR.1).mp (mem_rootSet.mp aR.2).2
      have hbC : aeval (bR.1 : ℂ) f = 0 := (haeval_E bR.1).mp (mem_rootSet.mp bR.2).2
      have hE_eq := hgen (aR.1 : ℂ) (bR.1 : ℂ) haC hbC hab
      let L : IntermediateField K E := IntermediateField.adjoin K ({aR.1, bR.1} : Set E)
      have hL_top : L = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hmap : L.map E.val =
            IntermediateField.adjoin K ({(aR.1 : ℂ), (bR.1 : ℂ)} : Set ℂ) := by
          rw [IntermediateField.adjoin_map]; simp
        have hx : (x : ℂ) ∈ IntermediateField.adjoin K ({(aR.1 : ℂ), (bR.1 : ℂ)} : Set ℂ) :=
          hE_eq ▸ x.2
        rw [← hmap] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        exact (Subtype.ext hyx) ▸ hy
      have hσa : σ aR.1 = aR.1 := by
        have h1 : eRoot (actRoot σ aR) = eRoot aR := by
          rw [← hρ_apply, show eRoot aR = i from eRoot.apply_symm_apply i, hgi]
        exact congrArg Subtype.val (eRoot.injective h1)
      have hσb : σ bR.1 = bR.1 := by
        have h1 : eRoot (actRoot σ bR) = eRoot bR := by
          rw [← hρ_apply, show eRoot bR = j from eRoot.apply_symm_apply j, hgj]
        exact congrArg Subtype.val (eRoot.injective h1)
      have hσ_mem : σ ∈ L.fixingSubgroup :=
        mem_fixingSubgroup_adjoin_of_forall (by rintro x (rfl | rfl); exacts [hσa, hσb])
      rw [hL_top, IntermediateField.fixingSubgroup_top, Subgroup.mem_bot] at hσ_mem
      rw [hσ_mem, map_one]
  constructor
  · exact hsolv_iff_G.trans
      ((isSolvable_transitive_perm_prime_iff_two_point_stabilizer_eq_bot hp G).trans htwo_iff)
  · intro hsolv
    have hG_solv : Group.IsSolvable G := hsolv_iff_G.mp hsolv
    obtain ⟨N', hN'_norm, -, hN'_cyc, hQ'_cyc, -⟩ :=
      exists_normal_prime_order_cyclic_quotient_of_transitive_perm_prime hp G
    let N : Subgroup (E ≃ₐ[K] E) := N'.comap eAutG.toMonoidHom
    have hN_norm : N.Normal := Subgroup.Normal.comap hN'_norm eAutG.toMonoidHom
    let eN : N ≃* N' :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨eAutG σ, hσ⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨eAutG.symm g, by simpa [N] using hg⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (eAutG.symm_apply_apply σ)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (eAutG.apply_symm_apply g)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul eAutG _ _) }
    have hN_cyc : IsCyclic N := isCyclic_of_injective eN.toMonoidHom eN.injective
    let eQ : ((E ≃ₐ[K] E) ⧸ N) ≃* (G ⧸ N') :=
      QuotientGroup.congr N N' eAutG (by
        ext g
        simp only [N, Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
        exact ⟨by rintro ⟨x, h1, rfl⟩; exact h1,
          fun hg ↦ ⟨eAutG.symm g, by simpa using hg, eAutG.apply_symm_apply g⟩⟩)
    have hQ_cyc : IsCyclic ((E ≃ₐ[K] E) ⧸ N) :=
      isCyclic_of_injective eQ.toMonoidHom eQ.injective
    let M : IntermediateField K E := IntermediateField.fixedField N
    have hgalM : IsGalois K M := IsGalois.of_fixedField_normal_subgroup N
    have hfdM : FiniteDimensional K M := Module.Finite.left K M E
    have hcycM : IsCyclic (M ≃ₐ[K] M) :=
      isCyclic_of_injective (IsGalois.normalAutEquivQuotient N).symm.toMonoidHom
        (IsGalois.normalAutEquivQuotient N).symm.injective
    have hM_solv : ∀ m : M, (E.val.comp M.val) m ∈ solvableByRad K ℂ :=
      map_le_solvableByRad_of_isGalois_isCyclic (K := K) (A := K) (B := M)
        (E.val.comp M.val) fun c ↦ (solvableByRad K ℂ).algebraMap_mem c
    have hgalEM : IsGalois M E := IsGalois.tower_top_intermediateField M
    have hfdEM : FiniteDimensional M E := Module.Finite.right K M E
    have hcycEM : IsCyclic (E ≃ₐ[M] E) :=
      isCyclic_of_injective (IntermediateField.subgroupEquivAlgEquiv N).symm.toMonoidHom
        (IntermediateField.subgroupEquivAlgEquiv N).symm.injective
    have hE_solv : ∀ e : E, E.val e ∈ solvableByRad K ℂ :=
      map_le_solvableByRad_of_isGalois_isCyclic (K := K) (A := M) (B := E) E.val hM_solv
    rw [isPolySolvableByRadicals_iff_forall_root_mem_solvableByRad hf.ne_zero]
    intro z hz
    exact hE_solv ⟨z, IntermediateField.subset_adjoin K (f.rootSet ℂ)
      (mem_rootSet.mpr ⟨hf.ne_zero, hz⟩)⟩

/-- For an irreducible polynomial `f : K[X]` of prime degree over `K : Subfield ℂ`, solvability by
radicals is equivalent to solvability of its Galois group `f.Gal`. -/
theorem isPolySolvableByRadicals_iff_isSolvable_gal_prime_degree {K : Subfield ℂ} {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) :
    IsPolySolvableByRadicals f ↔ Group.IsSolvable f.Gal := by
  constructor
  · intro hsolv
    have hdeg_pos : 0 < (f.map (algebraMap K ℂ)).degree := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap K ℂ).injective,
        Polynomial.degree_eq_natDegree hf.ne_zero]
      exact WithBot.coe_lt_coe.mpr hp.pos
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map (algebraMap K ℂ)) hdeg_pos.ne'
    have hα_aeval : aeval α f = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
    have hα_solv : α ∈ solvableByRad K ℂ :=
      (isPolySolvableByRadicals_iff_forall_root_mem_solvableByRad hf.ne_zero).mp hsolv α hα_aeval
    exact isSolvable_gal_of_irreducible hα_solv hf hα_aeval
  · exact (isSolvable_gal_iff_two_roots_generate hf hp).2

/-- **Galois' Theorem for prime-degree irreducible equations over subfields of `ℂ`**:
an irreducible polynomial `f : K[X]` of prime degree over `K : Subfield ℂ` is solvable by radicals
if and only if its splitting field in `ℂ` is generated over `K` by any two distinct roots of `f`.
-/
theorem galois_theorem_prime_degree {K : Subfield ℂ} {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) :
    IsPolySolvableByRadicals f ↔
      ∀ α β : ℂ, aeval α f = 0 → aeval β f = 0 → α ≠ β →
        IntermediateField.adjoin K (f.rootSet ℂ) =
          IntermediateField.adjoin K ({α, β} : Set ℂ) :=
  (isPolySolvableByRadicals_iff_isSolvable_gal_prime_degree hf hp).trans
    (isSolvable_gal_iff_two_roots_generate hf hp).1

/-- **Galois' Theorem in `f.SplittingField`**: an irreducible polynomial `f : K[X]` of prime degree
over `K : Subfield ℂ` is solvable by radicals if and only if any two distinct roots of `f` in
`f.SplittingField` generate `f.SplittingField` over `K`. -/
theorem galois_theorem_prime_degree_splittingField {K : Subfield ℂ} {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) :
    IsPolySolvableByRadicals f ↔
      ∀ α β : f.SplittingField, aeval α f = 0 → aeval β f = 0 → α ≠ β →
        IntermediateField.adjoin K ({α, β} : Set f.SplittingField) = ⊤ := by
  rw [galois_theorem_prime_degree hf hp]
  let E := IntermediateField.adjoin K (f.rootSet ℂ)
  have hspl : f.IsSplittingField K E :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let eSpl : f.SplittingField ≃ₐ[K] E := (Polynomial.IsSplittingField.algEquiv E f).symm
  let ι : f.SplittingField →ₐ[K] ℂ := E.val.comp eSpl.toAlgHom
  have hι_inj : Function.Injective ι := E.val.injective.comp eSpl.injective
  have hι_range : ι.fieldRange = E := by
    ext z
    simp only [AlgHom.mem_fieldRange, ι, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
      Function.comp_apply, IntermediateField.coe_val]
    exact ⟨fun ⟨_, hw⟩ ↦ hw ▸ (eSpl _).2, fun hz ↦ ⟨eSpl.symm ⟨z, hz⟩, by simp⟩⟩
  constructor
  · intro h α β hα hβ hαβ
    have hαC : aeval (ι α) f = 0 := by rw [Polynomial.aeval_algHom_apply, hα, map_zero]
    have hβC : aeval (ι β) f = 0 := by rw [Polynomial.aeval_algHom_apply, hβ, map_zero]
    have hE_eq := h (ι α) (ι β) hαC hβC (fun heq ↦ hαβ (hι_inj heq))
    rw [eq_top_iff]
    intro x _
    have hx : ι x ∈ IntermediateField.adjoin K ({ι α, ι β} : Set ℂ) := by
      rw [← hE_eq]
      change ι x ∈ E
      rw [← hι_range]
      exact ⟨x, rfl⟩
    have hmap : (IntermediateField.adjoin K ({α, β} : Set f.SplittingField)).map ι =
        IntermediateField.adjoin K ({ι α, ι β} : Set ℂ) := by
      rw [IntermediateField.adjoin_map]; simp
    obtain ⟨y, hy, hyx⟩ := hmap.symm ▸ hx
    exact (hι_inj hyx) ▸ hy
  · intro h α β hα hβ hαβ
    have hαE : α ∈ E :=
      IntermediateField.subset_adjoin K (f.rootSet ℂ) (mem_rootSet.mpr ⟨hf.ne_zero, hα⟩)
    have hβE : β ∈ E :=
      IntermediateField.subset_adjoin K (f.rootSet ℂ) (mem_rootSet.mpr ⟨hf.ne_zero, hβ⟩)
    let a := eSpl.symm ⟨α, hαE⟩
    let b := eSpl.symm ⟨β, hβE⟩
    have haι : ι a = α := by simp [ι, a]
    have hbι : ι b = β := by simp [ι, b]
    have ha0 : aeval a f = 0 :=
      hι_inj (by rw [← Polynomial.aeval_algHom_apply, haι, hα, map_zero])
    have hb0 : aeval b f = 0 :=
      hι_inj (by rw [← Polynomial.aeval_algHom_apply, hbι, hβ, map_zero])
    have hab : a ≠ b := fun heq ↦ hαβ (by rw [← haι, ← hbι, heq])
    have htop := h a b ha0 hb0 hab
    have hmap : (IntermediateField.adjoin K ({a, b} : Set f.SplittingField)).map ι =
        IntermediateField.adjoin K ({α, β} : Set ℂ) := by
      rw [IntermediateField.adjoin_map]; simp [haι, hbι]
    rw [← hmap, htop]
    change E = (⊤ : IntermediateField K f.SplittingField).map ι
    rw [← hι_range]
    ext z
    simp [IntermediateField.mem_map, AlgHom.mem_fieldRange]

/-! ### Part 4: Kronecker's Theorem via Galois' Theorem -/

/-- **Kronecker's Theorem deduced from Galois' Theorem**: let `K : Subfield ℂ` be contained in `ℝ`
(`∀ z ∈ K, z.im = 0`), and let `f : K[X]` be an irreducible polynomial of odd prime degree that is
solvable by radicals. Then either exactly one root of `f` is real, or all complex roots of `f` are
real. -/
theorem kronecker_of_galois {K : Subfield ℂ} (hK : ∀ z ∈ K, z.im = 0)
    {f : K[X]} (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hsolv : IsPolySolvableByRadicals f) :
    (realRoots f).card = 1 ∨ (realRoots f).card = (complexRoots f).card := by
  have hreal : HasRealCoeffs f := hasRealCoeffs_of_forall_im_eq_zero hK f
  obtain ⟨g, hg_deg, hg_map⟩ := (hasRealCoeffs_iff_exists_real_poly f).mp hreal
  have hg_odd : Odd g.natDegree := hg_deg.symm ▸ hodd
  obtain ⟨r, hr⟩ :=
    Polynomial.exists_isRoot_of_odd_natDegree_of_finrank_eq_two_pow (K := ℂ) g hg_odd (k := 1)
      (by simp [Complex.finrank_real_complex])
  have hr_root : aeval (r : ℂ) f = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    change eval (r : ℂ) (f.map (Subfield.subtype K)) = 0
    rw [hg_map, Polynomial.eval_map]
    change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ r) g = 0
    rw [Polynomial.eval₂_at_apply, hr.eq_zero, map_zero]
  have hr_mem : (r : ℂ) ∈ realRoots f :=
    (mem_realRoots_iff hf.ne_zero).mpr ⟨hr_root, Complex.ofReal_im r⟩
  have hpos : 1 ≤ (realRoots f).card := Finset.card_pos.mpr ⟨(r : ℂ), hr_mem⟩
  by_cases h1 : (realRoots f).card = 1
  · exact Or.inl h1
  · right
    have hgt1 : 1 < (realRoots f).card := lt_of_le_of_ne hpos (Ne.symm h1)
    obtain ⟨α, hα, β, hβ, hαβ⟩ := Finset.one_lt_card.mp hgt1
    obtain ⟨hα_root, hα_im⟩ := (mem_realRoots_iff hf.ne_zero).mp hα
    obtain ⟨hβ_root, hβ_im⟩ := (mem_realRoots_iff hf.ne_zero).mp hβ
    have hgen : IntermediateField.adjoin K (f.rootSet ℂ) =
        IntermediateField.adjoin K ({α, β} : Set ℂ) :=
      (galois_theorem_prime_degree hf hp).mp hsolv α β hα_root hβ_root hαβ
    let Rfield : IntermediateField K ℂ :=
      { carrier := {z : ℂ | z.im = 0}
        mul_mem' := fun {a b} ha hb ↦ by
          change a.im = 0 at ha; change b.im = 0 at hb; change (a * b).im = 0
          simp [Complex.mul_im, ha, hb]
        add_mem' := fun {a b} ha hb ↦ by
          change a.im = 0 at ha; change b.im = 0 at hb; change (a + b).im = 0
          simp [Complex.add_im, ha, hb]
        inv_mem' := fun {a} ha ↦ by
          change a.im = 0 at ha; change a⁻¹.im = 0
          simp [Complex.inv_im, ha]
        algebraMap_mem' := fun c ↦ hK c c.2 }
    have hle : IntermediateField.adjoin K ({α, β} : Set ℂ) ≤ Rfield := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact hα_im
      · exact hβ_im
    rw [← hgen] at hle
    rw [realRoots_card_eq_iff_forall_im_eq_zero hf.ne_zero]
    intro z hz
    exact hle (IntermediateField.subset_adjoin K (f.rootSet ℂ) (mem_rootSet.mpr ⟨hf.ne_zero, hz⟩))

end Papers.arxiv_2406_14221
