module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ashish Gupta and Sugata Mandal, "Linear Algebra and Galois Theory", arXiv:2405.18121,
   https://arxiv.org/abs/2405.18121. Original paper copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.FieldTheory.Galois.MooreMatrix
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Galois Determinants and Sylow 2-Subgroup Parity

This module formalizes Proposition 1.1 and the repaired form of Theorem 1.1
(Gow–Quinlan Theorem 5) from Subsection 1.3 of *Linear Algebra and Galois Theory* by Ashish Gupta
and Sugata Mandal (`arXiv:2405.18121`), together with the underlying finite-group parity and
unique index-$2$ subgroup theory for cyclic Sylow $2$-subgroups, an even-degree cyclic-Sylow-$2$
example on $\mathbb{Q}(\zeta_5)/\mathbb{Q}$, and the odd-degree counterexample on
$\mathbb{F}_{27}/\mathbb{F}_3$ documenting the missing parity hypothesis in the source statement.

## Main declarations

* `Group.leftMulSign`, `Group.leftMulSign_apply_eq`, `Group.leftMulSign_eq_one_of_odd`,
  `Group.leftMulSign_eq_one_of_not_isCyclic_sylow`,
  `Group.exists_leftMulSign_eq_neg_one_of_even_of_isCyclic_sylow`,
  `Group.index_ker_leftMulSign_eq_two`, `Group.eq_ker_leftMulSign_of_index_eq_two`:
  the left-regular sign character on a finite group $G$, exact cycle-sign evaluation, triviality
  when $|G|$ is odd or Sylow $2$-subgroups are non-cyclic, and uniqueness of the index-$2$
  subgroup when $|G|$ is even and Sylow $2$-subgroups are cyclic.
* `Matrix.galoisMatrix`, `Matrix.galoisMatrix_eq_mooreMatrix_transpose`:
  the $n \times n$ Galois matrix $B = (\sigma_j(x_i))$ and its transpose relation to
  `Matrix.mooreMatrix`.
* `Algebra.linearIndependent_iff_isUnit_galoisMatrix`,
  `Algebra.linearIndependent_iff_det_galoisMatrix_ne_zero`:
  Proposition 1.1 characterizing $K$-bases via invertibility of $(\sigma_j(x_i))$.
* `Algebra.algEquiv_det_galoisMatrix`,
  `Algebra.det_galoisMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic`,
  `Algebra.exists_unique_quadraticField_and_det_galoisMatrix_eq_mul`,
  `Algebra.det_galoisMatrix_eq_mul_of_eq_unique_quadraticField`:
  repaired Theorem 1.1 (with the odd-degree case handled explicitly in part (i) and $2 \mid n$
  assumed in part (ii)).
* `Algebra.galoisMatrix_even_cyclic_sylow_witness`: concrete example on
  $\mathbb{Q}(\zeta_5)/\mathbb{Q}$.
* `Algebra.galoisMatrix_odd_degree_erratum_counterexample`: counterexample on
  $\mathbb{F}_{27}/\mathbb{F}_3$ showing that Theorem 1.1(ii) fails without the $2 \mid n$
  (nontrivial Sylow $2$-subgroup) hypothesis.

## Source correspondence

* Subsection 1.3 (all declarations scoped under `namespace Papers.arxiv_2405_18121`):
  * Proposition 1.1:
    `Algebra.linearIndependent_iff_isUnit_galoisMatrix`,
    `Algebra.linearIndependent_iff_det_galoisMatrix_ne_zero`.
  * Theorem 1.1 (see `README.md` for formalization notes on the degree-parity hypothesis):
    `Algebra.det_galoisMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic`,
    `Algebra.exists_unique_quadraticField_and_det_galoisMatrix_eq_mul`,
    `Algebra.det_galoisMatrix_eq_mul_of_eq_unique_quadraticField`.
-/

@[expose] public section

open scoped IntermediateField Matrix

namespace Papers.arxiv_2405_18121

section FiniteGroupLeftMulSign

namespace Group

open Equiv.Perm

/-- The sign homomorphism $g \mapsto \mathrm{sgn}(\ell_g)$ of the left-regular permutation action of
a finite group $G$ on itself. -/
noncomputable def leftMulSign (G : Type*) [Group G] [Fintype G] : G →* ℤˣ :=
  let _ : DecidableEq G := Classical.decEq G
  Equiv.Perm.sign.comp (MulAction.toPermHom G G)

/-- Definitional unfolding of `Group.leftMulSign`. -/
theorem leftMulSign_def (G : Type*) [Group G] [Fintype G] :
    leftMulSign G =
      (let _ : DecidableEq G := Classical.decEq G
       Equiv.Perm.sign.comp (MulAction.toPermHom G G)) :=
  rfl

/-- Evaluating `Group.leftMulSign G g` gives the permutation sign of `x ↦ g * x`. -/
@[simp, grind =]
theorem leftMulSign_apply {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    leftMulSign G g = Equiv.Perm.sign (Equiv.mulLeft g) := by
  rw [leftMulSign_def, MonoidHom.comp_apply]
  have heq : MulAction.toPermHom G G g = Equiv.mulLeft g := Equiv.ext fun _ ↦ rfl
  rw [heq]
  convert Equiv.Perm.sign_eq_sign_of_equiv (Equiv.mulLeft g) (Equiv.mulLeft g)
    (Equiv.refl G) fun _ ↦ rfl

private lemma zpow_mod_orderOf_toNat {G : Type*} [Group G] [Finite G] (g : G) (m : ℤ) :
    g ^ m = g ^ (m % (orderOf g : ℤ)).toNat := by
  have hpos : 0 < orderOf g := orderOf_pos g
  have hnn : 0 ≤ m % (orderOf g : ℤ) :=
    Int.emod_nonneg m (Nat.cast_ne_zero.mpr hpos.ne')
  conv_lhs => rw [← Int.emod_add_mul_ediv m (orderOf g : ℤ)]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one,
    ← zpow_natCast, Int.toNat_of_nonneg hnn]

/-- Exact formula for the left-multiplication sign:
$\mathrm{sgn}(\ell_g) = (-1)^{(\mathrm{ord}(g) - 1) \cdot (|G| / \mathrm{ord}(g))}$. -/
theorem leftMulSign_apply_eq {G : Type*} [Group G] [Fintype G] (g : G) :
    leftMulSign G g = (-1 : ℤˣ) ^ ((orderOf g - 1) * (Fintype.card G / orderOf g)) := by
  classical
  let H := Subgroup.zpowers g
  let Q := Quotient (MulAction.orbitRel H G)
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  let d := d' + 1
  have hd_eq : orderOf g = d := hd'
  have hd_pos : 0 < d := Nat.succ_pos d'
  let toG : Q × Fin d → G := fun p ↦ g ^ (p.2 : ℕ) * Quotient.out p.1
  have hbij : Function.Bijective toG := by
    constructor
    · rintro ⟨q₁, i₁⟩ ⟨q₂, i₂⟩ heq
      have horb : (MulAction.orbitRel H G).r (Quotient.out q₁) (Quotient.out q₂) := by
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        refine ⟨⟨(g ^ (i₁ : ℕ))⁻¹ * g ^ (i₂ : ℕ), ?_⟩, ?_⟩
        · exact Subgroup.mul_mem _
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _))
            (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _)
        · change ((g ^ (i₁ : ℕ))⁻¹ * g ^ (i₂ : ℕ)) * Quotient.out q₂ = Quotient.out q₁
          have heq' : g ^ (i₁ : ℕ) * Quotient.out q₁ = g ^ (i₂ : ℕ) * Quotient.out q₂ := heq
          rw [mul_assoc, ← heq', inv_mul_cancel_left]
      have hq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound horb
      subst hq
      have hpow : g ^ (i₁ : ℕ) = g ^ (i₂ : ℕ) := mul_right_cancel heq
      have hi₁ : (i₁ : ℕ) ∈ Set.Iio (orderOf g) := by
        rw [Set.mem_Iio, hd_eq]
        exact i₁.isLt
      have hi₂ : (i₂ : ℕ) ∈ Set.Iio (orderOf g) := by
        rw [Set.mem_Iio, hd_eq]
        exact i₂.isLt
      have hi : i₁ = i₂ := Fin.ext (pow_injOn_Iio_orderOf hi₁ hi₂ hpow)
      exact Prod.ext rfl hi
    · intro x
      let q : Q := ⟦x⟧
      have horb : (MulAction.orbitRel H G).r x (Quotient.out q) := by
        rw [← Quotient.eq'']
        exact (Quotient.out_eq q).symm
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at horb
      obtain ⟨h, hh⟩ := horb
      have hx : x = (h : G) * Quotient.out q := hh.symm
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h.2
      let r := (m % (orderOf g : ℤ)).toNat
      have hr_lt : r < d := by
        rw [← hd_eq]
        exact (Int.toNat_lt (Int.emod_nonneg m (Nat.cast_ne_zero.mpr (orderOf_pos g).ne'))).mpr
          (Int.emod_lt_of_pos m (Nat.cast_pos.mpr (orderOf_pos g)))
      refine ⟨(q, ⟨r, hr_lt⟩), ?_⟩
      dsimp [toG]
      rw [← zpow_mod_orderOf_toNat g m, hm]
      exact hx.symm
  let e : Q × Fin d ≃ G := Equiv.ofBijective toG hbij
  have hconj_eq : ∀ p : Q × Fin d,
      e (Equiv.prodCongrRight (fun _ : Q ↦ finRotate d) p) = Equiv.mulLeft g (e p) := by
    rintro ⟨q, i⟩
    change g ^ ((finRotate (d' + 1) i : ℕ)) * Quotient.out q =
      g * (g ^ (i : ℕ) * Quotient.out q)
    rw [← mul_assoc, ← pow_succ']
    rcases Nat.lt_or_ge ((i : ℕ) + 1) d with hlt | hge
    · have hrot : (finRotate (d' + 1) i : ℕ) = (i : ℕ) + 1 := by
        rw [_root_.coe_finRotate]
        have hne : i ≠ Fin.last d' := by
          intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_last] at hv
          dsimp [d] at hlt
          omega
        simp [hne]
      rw [hrot]
    · have hi_last : (i : ℕ) = d' := by dsimp [d] at hge; omega
      have hrot : (finRotate (d' + 1) i : ℕ) = 0 := by
        rw [_root_.coe_finRotate]
        have heq : i = Fin.last d' := Fin.ext hi_last
        simp [heq]
      rw [hrot, pow_zero, hi_last, ← show orderOf g = d' + 1 from hd_eq, pow_orderOf_eq_one]
  have hsign_eq : Equiv.Perm.sign (Equiv.mulLeft g) =
      (Equiv.Perm.sign (finRotate d)) ^ Fintype.card Q := by
    have hs := (Equiv.Perm.sign_eq_sign_of_equiv _ _ e hconj_eq).symm
    rw [Equiv.Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ] at hs
    exact hs
  have hcard_prod : Fintype.card Q * d = Fintype.card G := by
    have hc := Fintype.card_congr e
    simpa [Fintype.card_prod, Fintype.card_fin] using hc
  have hcardQ : Fintype.card Q = Fintype.card G / d := by
    rw [← hcard_prod, Nat.mul_div_cancel _ hd_pos]
  rw [leftMulSign_apply, hsign_eq, _root_.sign_finRotate, hcardQ, hd_eq, pow_mul]

/-- If $|G|$ is odd, then left multiplication by every $g \in G$ is an even permutation. -/
theorem leftMulSign_eq_one_of_odd {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (g : G) : leftMulSign G g = 1 := by
  have hd_odd : Odd (orderOf g) := hodd.of_dvd_nat orderOf_dvd_card
  have hpow : leftMulSign G g ^ orderOf g = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (leftMulSign G g) with h | h
  · exact h
  · exfalso
    rw [h, Odd.neg_one_pow hd_odd] at hpow
    exact absurd hpow (by decide)

/-- If a Sylow $2$-subgroup of $G$ is not cyclic, then left multiplication by every $g \in G$ is
an even permutation. -/
theorem leftMulSign_eq_one_of_not_isCyclic_sylow {G : Type*} [Group G] [Fintype G]
    (P : Sylow 2 G) (hnc : ¬ IsCyclic P) (g : G) : leftMulSign G g = 1 := by
  by_contra hne
  have hneg : leftMulSign G g = -1 :=
    (Int.units_eq_one_or (leftMulSign G g)).resolve_left hne
  rw [leftMulSign_apply_eq] at hneg
  have hexp_odd : Odd ((orderOf g - 1) * (Fintype.card G / orderOf g)) := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    rw [Even.neg_one_pow heven] at hneg
    exact absurd hneg (by decide)
  have h1 : Odd (orderOf g - 1) := (Nat.odd_mul.mp hexp_odd).1
  have h2 : Odd (Fintype.card G / orderOf g) := (Nat.odd_mul.mp hexp_odd).2
  have hd_pos : 0 < orderOf g := orderOf_pos g
  have hd_even : Even (orderOf g) := by
    obtain ⟨m, hm⟩ := h1
    exact ⟨m + 1, by omega⟩
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  let k := (Fintype.card G).factorization 2
  let d := orderOf g
  have hquot_ndvd : ¬ 2 ∣ (Fintype.card G / d) := h2.not_two_dvd_nat
  have hfac_eq : d.factorization 2 = k := by
    have hmul : d * (Fintype.card G / d) = Fintype.card G :=
      Nat.mul_div_cancel' orderOf_dvd_card
    have hq_pos : 0 < Fintype.card G / d :=
      Nat.div_pos (Nat.le_of_dvd hcard_pos orderOf_dvd_card) hd_pos
    have hq_fac : (Fintype.card G / d).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hquot_ndvd
    dsimp only [k]
    rw [← hmul, Nat.factorization_mul hd_pos.ne' hq_pos.ne', Finsupp.add_apply, hq_fac, add_zero]
  let m := d / 2 ^ k
  have h2k_dvd_d : 2 ^ k ∣ d := by
    rw [← hfac_eq]
    exact Nat.ordProj_dvd d 2
  let y : G := g ^ m
  have hy_ord : orderOf y = 2 ^ k := by
    rw [orderOf_pow' g (Nat.div_pos (Nat.le_of_dvd hd_pos h2k_dvd_d) (pow_pos two_pos k)).ne']
    have hgcd : Nat.gcd d (d / 2 ^ k) = d / 2 ^ k := Nat.gcd_eq_right (Nat.div_dvd_of_dvd h2k_dvd_d)
    rw [hgcd, Nat.div_div_self h2k_dvd_d hd_pos.ne']
  have hyp : IsPGroup 2 (Subgroup.zpowers y) :=
    IsPGroup.of_card_dvd_pow (dvd_of_eq (by rw [Nat.card_zpowers, hy_ord]))
  obtain ⟨Q, hQ⟩ := hyp.exists_le_sylow
  have hQ_card : Nat.card Q = 2 ^ k := by
    rw [Q.card_eq_multiplicity, Nat.card_eq_fintype_card]
  have hsub_card : Nat.card (Subgroup.zpowers y) = Nat.card Q := by
    rw [Nat.card_zpowers, hy_ord, hQ_card]
  have hQ_eq : (Q : Subgroup G) = Subgroup.zpowers y := by
    have hidx : Q.index = (Subgroup.zpowers y).index := by
      have hm₁ := (Q : Subgroup G).index_mul_card
      have hm₂ := (Subgroup.zpowers y).index_mul_card
      have hpos : 0 < Nat.card Q := Nat.card_pos
      nlinarith
    exact (Subgroup.eq_of_index_dvd_index hQ (dvd_of_eq hidx.symm)).symm
  have hQ_cyc : IsCyclic Q := by
    have : IsCyclic (Subgroup.zpowers y) := inferInstance
    rw [← hQ_eq] at this
    exact this
  obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq G Q P
  let cQ : Sylow 2 G := c • Q
  have hP_cyc : IsCyclic cQ := by
    let e : Q ≃* cQ :=
      { toFun := fun x ↦ ⟨c * (x : G) * c⁻¹, by
          rw [show (cQ : Subgroup G) = (c • Q : Sylow 2 G) from rfl, Sylow.coe_subgroup_smul]
          exact ⟨(x : G), x.2, by simp [MulAut.smul_def]⟩⟩
        invFun := fun x ↦ ⟨c⁻¹ * (x : G) * c, by
          let xg : G := (x : G)
          have hx : xg ∈ ((c • Q : Sylow 2 G) : Subgroup G) := x.2
          rw [Sylow.coe_subgroup_smul] at hx
          obtain ⟨q, hq, hqeq⟩ := hx
          have hq' : c⁻¹ * xg * c = q := by
            rw [← hqeq]
            simp [MulAut.smul_def, mul_assoc]
          exact hq' ▸ hq⟩
        left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
        right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    exact isCyclic_of_surjective e e.surjective
  exact hnc hP_cyc

/-- If $|G|$ is even and a Sylow $2$-subgroup $P$ of $G$ is cyclic, then some element of $G$
has left-multiplication sign $-1$. -/
theorem exists_leftMulSign_eq_neg_one_of_even_of_isCyclic_sylow {G : Type*} [Group G] [Fintype G]
    (heven : Even (Fintype.card G)) (P : Sylow 2 G) (hcyc : IsCyclic P) :
    ∃ g : G, leftMulSign G g = -1 := by
  obtain ⟨s, hs⟩ := hcyc.exists_generator
  have hP_ord : orderOf s = Nat.card P := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hs]
  have hP_card : Nat.card P = 2 ^ (Fintype.card G).factorization 2 := by
    rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card]
  have hk_pos : 1 ≤ (Fintype.card G).factorization 2 :=
    Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two Fintype.card_ne_zero |>.mp
      (even_iff_two_dvd.mp heven)
  have hs_ord : orderOf (s : G) = 2 ^ (Fintype.card G).factorization 2 := by
    rw [Subgroup.orderOf_coe s, hP_ord, hP_card]
  have hs_even : Even (orderOf (s : G)) := by
    rw [hs_ord]
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hs_pos : 0 < orderOf (s : G) := orderOf_pos (s : G)
  have h1 : Odd (orderOf (s : G) - 1) :=
    Nat.Even.sub_odd (Nat.succ_le_of_lt hs_pos) hs_even odd_one
  have hquot_odd : Odd (Fintype.card G / orderOf (s : G)) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hdvd
    have hmul : orderOf (s : G) * (Fintype.card G / orderOf (s : G)) = Fintype.card G :=
      Nat.mul_div_cancel' orderOf_dvd_card
    have h2k_dvd : 2 ^ ((Fintype.card G).factorization 2 + 1) ∣ Fintype.card G := by
      conv_rhs => rw [← hmul, hs_ord]
      rw [pow_succ]
      rw [hs_ord] at hdvd
      exact mul_dvd_mul_left _ hdvd
    have hle :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Fintype.card_ne_zero).mp h2k_dvd
    omega
  refine ⟨(s : G), ?_⟩
  rw [leftMulSign_apply_eq, Odd.neg_one_pow (h1.mul hquot_odd)]

/-- When $|G|$ is even and a Sylow $2$-subgroup of $G$ is cyclic, the kernel of
`Group.leftMulSign G` has index $2$ in $G$. -/
theorem index_ker_leftMulSign_eq_two {G : Type*} [Group G] [Fintype G]
    (heven : Even (Fintype.card G)) (P : Sylow 2 G) (hcyc : IsCyclic P) :
    (leftMulSign G).ker.index = 2 := by
  classical
  obtain ⟨g, hg⟩ := exists_leftMulSign_eq_neg_one_of_even_of_isCyclic_sylow heven P hcyc
  have hsurj : Function.Surjective (leftMulSign G) := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨g, hg⟩
  have heq := (QuotientGroup.quotientKerEquivOfSurjective (leftMulSign G) hsurj).toEquiv
  rw [Subgroup.index_eq_card, Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

/-- When $|G|$ is even and a Sylow $2$-subgroup $P$ of $G$ is cyclic, `(leftMulSign G).ker` is
the unique subgroup of $G$ of index $2$. -/
theorem eq_ker_leftMulSign_of_index_eq_two {G : Type*} [Group G] [Fintype G]
    (heven : Even (Fintype.card G)) (P : Sylow 2 G) (hcyc : IsCyclic P)
    {H : Subgroup G} (hH : H.index = 2) :
    H = (leftMulSign G).ker := by
  classical
  let K₀ := (leftMulSign G).ker
  have hK₀ : K₀.index = 2 := index_ker_leftMulSign_eq_two heven P hcyc
  have hH_norm : H.Normal := Subgroup.normal_of_index_eq_two hH
  have hK₀_norm : K₀.Normal := Subgroup.normal_of_index_eq_two hK₀
  have hmem_pow_odd : ∀ {N : Subgroup G} [N.Normal], N.index = 2 →
      ∀ (x : G) {u : ℕ}, Odd u → (x ∈ N ↔ x ^ u ∈ N) := by
    intro N _ hN x u hu
    have hcard : Fintype.card (G ⧸ N) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hN]
    have h2 : (QuotientGroup.mk x : G ⧸ N) ^ 2 = 1 := by
      have hc := pow_card_eq_one (x := (QuotientGroup.mk x : G ⧸ N))
      rwa [hcard] at hc
    obtain ⟨m, rfl⟩ := hu
    have hq : (QuotientGroup.mk (x ^ (2 * m + 1)) : G ⧸ N) = QuotientGroup.mk x := by
      rw [QuotientGroup.mk_pow, pow_add, pow_mul, h2, one_pow, one_mul, pow_one]
    rw [← QuotientGroup.eq_one_iff (N := N) x,
      ← QuotientGroup.eq_one_iff (N := N) (x ^ (2 * m + 1)), hq]
  ext x
  let d := orderOf x
  have hd_pos : 0 < d := orderOf_pos x
  let k := d.factorization 2
  let u := d / 2 ^ k
  have h2k_dvd : 2 ^ k ∣ d := Nat.ordProj_dvd d 2
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hd_pos h2k_dvd) (pow_pos two_pos k)
  have hu_odd : Odd u := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hdvd
    have h2k1 : 2 ^ (k + 1) ∣ d := by
      rw [pow_succ, ← Nat.mul_div_cancel' h2k_dvd]
      exact mul_dvd_mul_left _ hdvd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd_pos.ne').mp h2k1
    omega
  rw [hmem_pow_odd hH x hu_odd, hmem_pow_odd hK₀ x hu_odd]
  let y : G := x ^ u
  have hy_ord : orderOf y = 2 ^ k := by
    rw [orderOf_pow' x hu_pos.ne', Nat.gcd_eq_right (Nat.div_dvd_of_dvd h2k_dvd),
      Nat.div_div_self h2k_dvd hd_pos.ne']
  have hyp : IsPGroup 2 (Subgroup.zpowers y) :=
    IsPGroup.of_card_dvd_pow (dvd_of_eq (by rw [Nat.card_zpowers, hy_ord]))
  obtain ⟨Q, hQy⟩ := hyp.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G P Q
  have hQ_cyc : IsCyclic Q := by
    subst hc
    let cP : Sylow 2 G := c • P
    let e : P ≃* cP :=
      { toFun := fun a ↦ ⟨c * (a : G) * c⁻¹, by
          rw [show (cP : Subgroup G) = (c • P : Sylow 2 G) from rfl, Sylow.coe_subgroup_smul]
          exact ⟨(a : G), a.2, by simp [MulAut.smul_def]⟩⟩
        invFun := fun a ↦ ⟨c⁻¹ * (a : G) * c, by
          let ag : G := (a : G)
          have ha : ag ∈ ((c • P : Sylow 2 G) : Subgroup G) := a.2
          rw [Sylow.coe_subgroup_smul] at ha
          obtain ⟨p, hp, hpeq⟩ := ha
          have hp' : c⁻¹ * ag * c = p := by
            rw [← hpeq]
            simp [MulAut.smul_def, mul_assoc]
          exact hp' ▸ hp⟩
        left_inv := fun a ↦ Subtype.ext (by simp [mul_assoc])
        right_inv := fun a ↦ Subtype.ext (by simp [mul_assoc])
        map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
    exact isCyclic_of_surjective e e.surjective
  obtain ⟨q, hq⟩ := hQ_cyc.exists_generator
  have hnot_sub : ∀ {N : Subgroup G}, N.index = 2 → ¬ (Q : Subgroup G) ≤ N := by
    intro N hN hle
    have hdvd_idx : N.index ∣ (Q : Subgroup G).index := Subgroup.index_dvd_of_le hle
    have hQ_mul : (Q : Subgroup G).index * Nat.card Q = Nat.card G :=
      (Q : Subgroup G).index_mul_card
    have hQ_card : Nat.card Q = 2 ^ (Fintype.card G).factorization 2 := by
      rw [Q.card_eq_multiplicity, Nat.card_eq_fintype_card]
    have hQ_idx_odd : ¬ 2 ∣ (Q : Subgroup G).index := by
      intro hdvd2
      have h2k1 : 2 ^ ((Fintype.card G).factorization 2 + 1) ∣ Fintype.card G := by
        conv_rhs => rw [← Nat.card_eq_fintype_card, ← hQ_mul, hQ_card]
        rw [pow_succ']
        exact mul_dvd_mul hdvd2 (dvd_refl _)
      have hle' :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Fintype.card_ne_zero).mp h2k1
      omega
    rw [hN] at hdvd_idx
    exact hQ_idx_odd hdvd_idx
  have hq_not_H : (q : G) ∉ H := fun hmem ↦ hnot_sub hH fun z hz ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq ⟨z, hz⟩)
    have hmz : (q : G) ^ m = z := congrArg Subtype.val hm
    rw [← hmz]
    exact Subgroup.zpow_mem H hmem m
  have hq_not_K₀ : (q : G) ∉ K₀ := fun hmem ↦ hnot_sub hK₀ fun z hz ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq ⟨z, hz⟩)
    have hmz : (q : G) ^ m = z := congrArg Subtype.val hm
    rw [← hmz]
    exact Subgroup.zpow_mem K₀ hmem m
  have hpow_mem : ∀ {N : Subgroup G} [N.Normal], N.index = 2 →
      (q : G) ∉ N → ∀ m : ℤ, (q : G) ^ m ∈ N ↔ Even m := by
    intro N _ hN hqN m
    have hcard : Fintype.card (G ⧸ N) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hN]
    have h2 : (QuotientGroup.mk (q : G) : G ⧸ N) ^ 2 = 1 := by
      have hc := pow_card_eq_one (x := (QuotientGroup.mk (q : G) : G ⧸ N))
      rwa [hcard] at hc
    have hord2 : orderOf (QuotientGroup.mk (q : G) : G ⧸ N) = 2 := by
      refine orderOf_eq_prime h2 ?_
      rwa [ne_eq, QuotientGroup.eq_one_iff]
    rw [← QuotientGroup.eq_one_iff (N := N), QuotientGroup.mk_zpow,
      ← orderOf_dvd_iff_zpow_eq_one, hord2]
    exact even_iff_two_dvd.symm
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq ⟨y, hQy (Subgroup.mem_zpowers y)⟩)
  have hym : x ^ u = (q : G) ^ m := by
    have := congrArg Subtype.val hm
    simpa [y] using this.symm
  rw [hym, hpow_mem hH hq_not_H m, hpow_mem hK₀ hq_not_K₀ m]

end Group

end FiniteGroupLeftMulSign

section GaloisMatrixAndDeterminant

namespace Matrix

/-- The $n \times n$ Galois matrix $B = (\sigma_j(x_i))_{i, j}$ associated to an enumeration
$\sigma : \mathrm{Fin}\,n \simeq \mathrm{Gal}(L/K)$ and a tuple $x : \mathrm{Fin}\,n \to L$. -/
def galoisMatrix {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] {n : ℕ}
    (σ : Fin n ≃ Gal(L/K)) (x : Fin n → L) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i j ↦ σ j (x i)

/-- Entrywise evaluation of `Matrix.galoisMatrix`. -/
@[simp, grind =]
theorem galoisMatrix_apply {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] {n : ℕ}
    (σ : Fin n ≃ Gal(L/K)) (x : Fin n → L) (i j : Fin n) :
    galoisMatrix σ x i j = σ j (x i) :=
  rfl

/-- Bridge to `PaperLib.FieldTheory.Galois.MooreMatrix`: `galoisMatrix σ x` is the transpose
of the column-reindexed Galois Moore matrix `mooreMatrix (AlgEquiv.galRingEndHom K L) x`. -/
theorem galoisMatrix_eq_mooreMatrix_transpose {K L : Type*} [CommSemiring K] [CommRing L]
    [Algebra K L] {n : ℕ} (σ : Fin n ≃ Gal(L/K)) (x : Fin n → L) :
    galoisMatrix σ x =
      ((Matrix.mooreMatrix (AlgEquiv.galRingEndHom K L) x).submatrix σ id).transpose := by
  ext i j
  simp

end Matrix

namespace Algebra

section GaloisDeterminant

/-- Galois equivariance of the basis determinant: for any $\tau \in \mathrm{Gal}(L/K)$,
$\tau(\det(\sigma_j(x_i))) = \mathrm{sgn}(\ell_\tau) \cdot \det(\sigma_j(x_i))$. -/
theorem algEquiv_det_galoisMatrix {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype Gal(L/K)] {n : ℕ} (σ : Fin n ≃ Gal(L/K)) (x : Fin n → L) (τ : Gal(L/K)) :
    τ (Matrix.galoisMatrix σ x).det =
      (Group.leftMulSign Gal(L/K) τ : ℤ) • (Matrix.galoisMatrix σ x).det := by
  classical
  let π : Equiv.Perm (Fin n) := σ.trans ((Equiv.mulLeft τ).trans σ.symm)
  have hmap : (Matrix.galoisMatrix σ x).map τ.toRingHom =
      (Matrix.galoisMatrix σ x).submatrix _root_.id π := by
    ext i j
    simp [Matrix.galoisMatrix_apply, π]
  have hdet_map : τ (Matrix.galoisMatrix σ x).det =
      ((Matrix.galoisMatrix σ x).map τ.toRingHom).det :=
    RingHom.map_det τ.toRingHom (Matrix.galoisMatrix σ x)
  rw [hdet_map, hmap, ← Matrix.det_transpose, Matrix.transpose_submatrix,
    Matrix.det_permute π (Matrix.galoisMatrix σ x)ᵀ, Matrix.det_transpose]
  have hsign : Equiv.Perm.sign π = Group.leftMulSign Gal(L/K) τ := by
    rw [Group.leftMulSign_apply]
    change Equiv.Perm.sign (Equiv.permCongr σ.symm (Equiv.mulLeft τ)) =
      Equiv.Perm.sign (Equiv.mulLeft τ)
    exact Equiv.Perm.sign_permCongr σ.symm (Equiv.mulLeft τ)
  rw [hsign, zsmul_eq_mul]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **Proposition 1.1**: for a finite Galois extension
$L/K$ of degree $n$ with Galois group enumerated by $\sigma : \mathrm{Fin}\,n \simeq
\mathrm{Gal}(L/K)$, a family $x : \mathrm{Fin}\,n \to L$ is $K$-linearly independent (hence a
$K$-basis of $L$) if and only if the matrix $(\sigma_j(x_i))$ is invertible. -/
theorem linearIndependent_iff_isUnit_galoisMatrix {n : ℕ}
    (σ : Fin n ≃ Gal(L/K)) (x : Fin n → L) :
    LinearIndependent K x ↔ IsUnit (Matrix.galoisMatrix σ x) := by
  have hn : Module.finrank K L = n := by
    rw [← IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card, Fintype.card_congr σ.symm,
      Fintype.card_fin]
  have : Nonempty (Fin n) := ⟨⟨0, hn ▸ Module.finrank_pos⟩⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · intro hx hdet
    let hbasis : Module.Basis (Fin n) K L :=
      basisOfLinearIndependentOfCardEqFinrank hx (by simp [hn])
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdep : ∑ j : Fin n, v j • ((σ j).toLinearMap) = 0 := by
      apply hbasis.ext
      intro i
      have hi := congrFun hv_mul i
      simpa [hbasis, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.mulVec, dotProduct,
        LinearMap.sum_apply, smul_eq_mul, mul_comm (v _)] using hi
    have hli_aut : LinearIndependent L (fun j : Fin n ↦ ((σ j).toLinearMap : L →ₗ[K] L)) := by
      have h0 := linearIndependent_algHom_toLinearMap K L L
      have hinj : Function.Injective (fun j : Fin n ↦ (σ j).toAlgHom) :=
        fun j₁ j₂ h ↦ σ.injective (AlgEquiv.coe_toAlgHom_injective h)
      exact h0.comp (fun j : Fin n ↦ (σ j).toAlgHom) hinj
    have hv0 := Fintype.linearIndependent_iff.mp hli_aut v hdep
    exact hv_ne (funext hv0)
  · intro hdet
    by_contra hx_dep
    apply hdet
    rw [Fintype.linearIndependent_iff] at hx_dep
    push Not at hx_dep
    obtain ⟨c, hc_sum, i₀, hi₀⟩ := hx_dep
    let u : Fin n → L := fun i ↦ algebraMap K L (c i)
    have hu_ne : u ≠ 0 := fun hu0 ↦ hi₀ ((algebraMap K L).injective (by
      simpa [u] using congrFun hu0 i₀))
    have hu_vec : Matrix.vecMul u (Matrix.galoisMatrix σ x) = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.galoisMatrix_apply, Pi.zero_apply, u]
      have hcomm : ∑ i : Fin n, algebraMap K L (c i) * σ j (x i) =
          σ j (∑ i : Fin n, c i • x i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, Algebra.smul_def]
      rw [hcomm, hc_sum, map_zero]
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨u, hu_ne, by simpa only [Matrix.mulVec_transpose] using hu_vec⟩

/-- Equivalent determinant non-vanishing form of Proposition 1.1: $x : \mathrm{Fin}\,n \to L$ is
$K$-linearly independent (hence a $K$-basis of $L$) iff $\det(\sigma_j(x_i)) \ne 0$. -/
theorem linearIndependent_iff_det_galoisMatrix_ne_zero {n : ℕ}
    (σ : Fin n ≃ Gal(L/K)) (x : Fin n → L) :
    LinearIndependent K x ↔ (Matrix.galoisMatrix σ x).det ≠ 0 := by
  rw [linearIndependent_iff_isUnit_galoisMatrix σ x, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- **Repaired Theorem 1.1(i)** (Gow–Quinlan Theorem 5(i)): if $\mathrm{char}(K) = 2$, or
$[L : K]$ is odd, or a Sylow $2$-subgroup of $\mathrm{Gal}(L/K)$ is not cyclic, then
$\det B \in K$ for any $K$-basis $x$ of $L$. -/
theorem det_galoisMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic {n : ℕ}
    (σ : Fin n ≃ Gal(L/K)) (x : Fin n → L)
    (h : ringChar K = 2 ∨ Odd (Module.finrank K L) ∨
      ∃ P : Sylow 2 Gal(L/K), ¬ IsCyclic P) :
    (Matrix.galoisMatrix σ x).det ∈ Set.range (algebraMap K L) := by
  refine (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ ?_
  rw [algEquiv_det_galoisMatrix]
  rcases h with hchar | hodd | ⟨P, hnc⟩
  · have h2K : (2 : K) = 0 := by rw [← Nat.cast_two, ← hchar, ringChar.Nat.cast_ringChar]
    have h2L : (2 : L) = 0 := by rw [← map_ofNat (algebraMap K L) 2, h2K, map_zero]
    rcases Int.units_eq_one_or (Group.leftMulSign Gal(L/K) τ) with hs | hs
    · simp [hs]
    · simp only [hs, Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact (eq_neg_of_add_eq_zero_left
        (by rw [← two_mul (Matrix.galoisMatrix σ x).det, h2L, zero_mul])).symm
  · have hcard_odd : Odd (Fintype.card Gal(L/K)) := by
      rwa [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L]
    rw [Group.leftMulSign_eq_one_of_odd hcard_odd τ, Units.val_one, one_smul]
  · rw [Group.leftMulSign_eq_one_of_not_isCyclic_sylow P hnc τ, Units.val_one, one_smul]

/-- **Repaired Theorem 1.1(ii)** (Gow–Quinlan Theorem 5(ii), universal generator form): if
$\mathrm{char}(K) \ne 2$, $[L : K]$ is even, and $\mathrm{Gal}(L/K)$ has a cyclic Sylow
$2$-subgroup, then $L$ contains a unique quadratic extension $F$ of $K$, and for any basis $x$
of $L$ and any generator $\alpha \in L$ of $F$ with $\alpha^2 \in K$, $\det B = \mu \alpha$ for
some $\mu \in K$. -/
theorem det_galoisMatrix_eq_mul_of_eq_unique_quadraticField {n : ℕ}
    (σ : Fin n ≃ Gal(L/K)) (x : Fin n → L)
    (hchar : ringChar K ≠ 2) (heven : Even (Module.finrank K L))
    (P : Sylow 2 Gal(L/K)) (hcyc : IsCyclic P)
    {α : L} (hα_sq : α ^ 2 ∈ Set.range (algebraMap K L))
    (hα_quad : Module.finrank K K⟮α⟯ = 2) :
    ∃ μ : K, (Matrix.galoisMatrix σ x).det = algebraMap K L μ * α := by
  have hcard_even : Even (Fintype.card Gal(L/K)) := by
    rwa [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L]
  let K₀ := (Group.leftMulSign Gal(L/K)).ker
  have hK₀ : K₀.index = 2 := Group.index_ker_leftMulSign_eq_two hcard_even P hcyc
  have hquad_fix : K⟮α⟯.fixingSubgroup = K₀ := by
    refine Group.eq_ker_leftMulSign_of_index_eq_two hcard_even P hcyc ?_
    rw [IntermediateField.finrank_eq_fixingSubgroup_index] at hα_quad
    exact hα_quad
  have hα_ne : α ≠ 0 := by
    rintro rfl
    have hbot : K⟮(0 : L)⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.mpr (zero_mem _)
    rw [hbot, IntermediateField.finrank_bot] at hα_quad
    omega
  have hτα : ∀ τ : Gal(L/K), τ α = (Group.leftMulSign Gal(L/K) τ : ℤ) • α := by
    intro τ
    obtain ⟨c, hc⟩ := hα_sq
    have hsq : (τ α) ^ 2 = α ^ 2 := by rw [← map_pow, ← hc, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · by_cases hτ : τ ∈ K₀
      · have hs : Group.leftMulSign Gal(L/K) τ = 1 := hτ
        rw [hs, Units.val_one, one_smul, hpos]
      · exfalso
        have hfix : τ ∈ K⟮α⟯.fixingSubgroup :=
          (IntermediateField.mem_fixingSubgroup_iff K⟮α⟯ τ).mpr fun z hz ↦ by
            rw [IntermediateField.mem_adjoin_simple_iff] at hz
            obtain ⟨r, s, rfl⟩ := hz
            rw [map_div₀]
            change τ.toAlgHom (Polynomial.aeval α r) / τ.toAlgHom (Polynomial.aeval α s) =
              Polynomial.aeval α r / Polynomial.aeval α s
            rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
              AlgEquiv.coe_toAlgHom, hpos]
        rw [hquad_fix] at hfix
        exact hτ hfix
    · by_cases hτ : τ ∈ K₀
      · exfalso
        have hfix : τ α = α := by
          rw [← hquad_fix] at hτ
          exact (IntermediateField.mem_fixingSubgroup_iff K⟮α⟯ τ).mp hτ α
            (IntermediateField.mem_adjoin_simple_self K α)
        have h2α : (2 : L) * α = 0 := by
          calc (2 : L) * α = α - -α := by ring
            _ = α - τ α := by rw [← hneg]
            _ = 0 := by rw [hfix, sub_self]
        have h2L : (2 : L) = 0 := (mul_eq_zero.mp h2α).resolve_right hα_ne
        have h2K : (2 : K) = 0 := (algebraMap K L).injective (by rw [map_ofNat, map_zero, h2L])
        exact Ring.two_ne_zero hchar h2K
      · have hs : Group.leftMulSign Gal(L/K) τ = -1 :=
          (Int.units_eq_one_or _).resolve_left hτ
        simp [hs, hneg]
  have hfix_ratio : (Matrix.galoisMatrix σ x).det / α ∈ Set.range (algebraMap K L) := by
    refine (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ ?_
    rw [map_div₀, algEquiv_det_galoisMatrix, hτα τ]
    rcases Int.units_eq_one_or (Group.leftMulSign Gal(L/K) τ) with hs | hs <;> simp [hs]
  obtain ⟨μ, hμ⟩ := hfix_ratio
  refine ⟨μ, ?_⟩
  rw [hμ, div_mul_cancel₀ _ hα_ne]

/-- **Repaired Theorem 1.1(ii)** (Gow–Quinlan Theorem 5(ii)): if $\mathrm{char}(K) \ne 2$,
$[L : K]$ is even, and $\mathrm{Gal}(L/K)$ has a cyclic Sylow $2$-subgroup, then for any
$K$-basis $x$ of $L$, $\det B = \mu \alpha$ where $\mu \in K$, $\alpha^2 \in K$, and
$K(\alpha)$ is the unique quadratic extension of $K$ contained in $L$. -/
theorem exists_unique_quadraticField_and_det_galoisMatrix_eq_mul {n : ℕ}
    (σ : Fin n ≃ Gal(L/K)) {x : Fin n → L} (hx : LinearIndependent K x)
    (hchar : ringChar K ≠ 2) (heven : Even (Module.finrank K L))
    (P : Sylow 2 Gal(L/K)) (hcyc : IsCyclic P) :
    ∃ (μ : K) (α : L), (Matrix.galoisMatrix σ x).det = algebraMap K L μ * α ∧
      α ^ 2 ∈ Set.range (algebraMap K L) ∧
      Module.finrank K K⟮α⟯ = 2 ∧
      ∀ E : IntermediateField K L, Module.finrank K E = 2 → E = K⟮α⟯ := by
  have hcard_even : Even (Fintype.card Gal(L/K)) := by
    rwa [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L]
  let K₀ := (Group.leftMulSign Gal(L/K)).ker
  have hK₀ : K₀.index = 2 := Group.index_ker_leftMulSign_eq_two hcard_even P hcyc
  let d := (Matrix.galoisMatrix σ x).det
  have hd_ne : d ≠ 0 := (linearIndependent_iff_det_galoisMatrix_ne_zero σ x).mp hx
  have hd_sq : d ^ 2 ∈ Set.range (algebraMap K L) := by
    refine (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ ?_
    dsimp only [d]
    rw [map_pow, algEquiv_det_galoisMatrix]
    rcases Int.units_eq_one_or (Group.leftMulSign Gal(L/K) τ) with hs | hs <;> simp [hs]
  have hd_notK : d ∉ Set.range (algebraMap K L) := by
    intro hmem
    obtain ⟨τ, hτ⟩ := Group.exists_leftMulSign_eq_neg_one_of_even_of_isCyclic_sylow
      hcard_even P hcyc
    have hfix : τ d = d :=
      (IsGalois.mem_range_algebraMap_iff_fixed d).mp hmem τ
    have hneg : τ d = -d := by
      dsimp only [d]
      rw [algEquiv_det_galoisMatrix, hτ]
      simp
    have h2d : (2 : L) * d = 0 := by
      calc (2 : L) * d = d - -d := by ring
        _ = d - τ d := by rw [← hneg]
        _ = 0 := by rw [hfix, sub_self]
    have h2L : (2 : L) = 0 := (mul_eq_zero.mp h2d).resolve_right hd_ne
    have h2K : (2 : K) = 0 := (algebraMap K L).injective (by rw [map_ofNat, map_zero, h2L])
    exact Ring.two_ne_zero hchar h2K
  have hd_fix : K₀ ≤ K⟮d⟯.fixingSubgroup := by
    intro τ hτ
    refine (IntermediateField.mem_fixingSubgroup_iff K⟮d⟯ τ).mpr fun z hz ↦ ?_
    rw [IntermediateField.mem_adjoin_simple_iff] at hz
    obtain ⟨r, s, rfl⟩ := hz
    have hτd : τ d = d := by
      have hs : Group.leftMulSign Gal(L/K) τ = 1 := hτ
      dsimp only [d]
      rw [algEquiv_det_galoisMatrix, hs, Units.val_one, one_smul]
    rw [map_div₀]
    change τ.toAlgHom (Polynomial.aeval d r) / τ.toAlgHom (Polynomial.aeval d s) =
      Polynomial.aeval d r / Polynomial.aeval d s
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      AlgEquiv.coe_toAlgHom, hτd]
  have hK₀_eq : K⟮d⟯.fixingSubgroup = K₀ := by
    have hdiv := Subgroup.index_dvd_of_le hd_fix
    rw [hK₀] at hdiv
    rcases Nat.dvd_prime Nat.prime_two |>.mp hdiv with h1 | h2
    · exfalso
      have htop : K⟮d⟯.fixingSubgroup = ⊤ := Subgroup.index_eq_one.mp h1
      have hbot : K⟮d⟯ = ⊥ := by
        rw [← IsGalois.fixedField_fixingSubgroup K⟮d⟯, htop, IsGalois.fixedField_top]
      have hd_bot : d ∈ (⊥ : IntermediateField K L) := by
        rw [← hbot]
        exact IntermediateField.mem_adjoin_simple_self K d
      exact hd_notK (IntermediateField.mem_bot.mp hd_bot)
    · exact (Subgroup.eq_of_index_dvd_index hd_fix (by rw [hK₀, h2])).symm
  have hfin2 : Module.finrank K K⟮d⟯ = 2 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hK₀_eq, hK₀]
  refine ⟨1, d, by simp [d], hd_sq, hfin2, fun E hE ↦ ?_⟩
  have hE_fix : E.fixingSubgroup = K₀ := by
    refine Group.eq_ker_leftMulSign_of_index_eq_two hcard_even P hcyc ?_
    rwa [← IntermediateField.finrank_eq_fixingSubgroup_index]
  rw [← IsGalois.fixedField_fixingSubgroup E, ← IsGalois.fixedField_fixingSubgroup K⟮d⟯,
    hE_fix, hK₀_eq]

end GaloisDeterminant

section WitnessesAndErratum

/-- Concrete example for repaired Theorem 1.1(ii): $\mathbb{Q}(\zeta_5)/\mathbb{Q}$ has
characteristic $0 \ne 2$, even degree $4$, and cyclic Galois group
$(\mathbb{Z}/5\mathbb{Z})^\times$, so all hypotheses of Theorem 1.1(ii) hold simultaneously on a
concrete non-quadratic Galois extension and the determinant of any Galois basis matrix factors as
$\mu \alpha$ generating the unique quadratic subfield $\mathbb{Q}(\sqrt{5})$. -/
theorem galoisMatrix_even_cyclic_sylow_witness :
    ∃ (n : ℕ) (σ : Fin n ≃ Gal(CyclotomicField 5 ℚ / ℚ))
      (x : Fin n → CyclotomicField 5 ℚ) (μ : ℚ) (α : CyclotomicField 5 ℚ),
      n = 4 ∧ ringChar ℚ ≠ 2 ∧ Even (Module.finrank ℚ (CyclotomicField 5 ℚ)) ∧
      (∃ P : Sylow 2 Gal(CyclotomicField 5 ℚ / ℚ), IsCyclic P) ∧
      LinearIndependent ℚ x ∧
      (Matrix.galoisMatrix σ x).det = algebraMap ℚ (CyclotomicField 5 ℚ) μ * α ∧
      α ^ 2 ∈ Set.range (algebraMap ℚ (CyclotomicField 5 ℚ)) ∧
      Module.finrank ℚ ℚ⟮α⟯ = 2 := by
  have halg : (inferInstance : Algebra ℚ (CyclotomicField 5 ℚ)) = CyclotomicField.algebra 5 ℚ :=
    Subsingleton.elim _ _
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) := by
    have h0 := CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 5 ℚ
    convert h0
  have : IsGalois ℚ (CyclotomicField 5 ℚ) :=
    IsCyclotomicExtension.isGalois {5} ℚ (CyclotomicField 5 ℚ)
  have : FiniteDimensional ℚ (CyclotomicField 5 ℚ) :=
    IsCyclotomicExtension.finiteDimensional {5} ℚ (CyclotomicField 5 ℚ)
  have hirr : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have hfin : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField 5 ℚ) hirr]
    decide
  have hcard : Fintype.card Gal(CyclotomicField 5 ℚ / ℚ) = 4 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ (CyclotomicField 5 ℚ), hfin]
  let σ : Fin 4 ≃ Gal(CyclotomicField 5 ℚ / ℚ) := (Fintype.equivFinOfCardEq hcard).symm
  let x : Fin 4 → CyclotomicField 5 ℚ :=
    (Module.finBasis ℚ (CyclotomicField 5 ℚ)).reindex (finCongr hfin)
  have hx : LinearIndependent ℚ x := by
    simpa [x] using
      ((Module.finBasis ℚ (CyclotomicField 5 ℚ)).reindex (finCongr hfin)).linearIndependent
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcyc_gal : IsCyclic Gal(CyclotomicField 5 ℚ / ℚ) := by
    have e := IsCyclotomicExtension.autEquivPow (CyclotomicField 5 ℚ) hirr
    exact isCyclic_of_surjective e.symm e.symm.surjective
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 Gal(CyclotomicField 5 ℚ / ℚ)))
  have hP_cyc : IsCyclic P := inferInstance
  obtain ⟨μ, α, hdet, hsq, hquad, _⟩ :=
    exists_unique_quadraticField_and_det_galoisMatrix_eq_mul σ hx
      (by simp) (hfin ▸ ⟨2, rfl⟩) P hP_cyc
  exact ⟨4, σ, x, μ, α, rfl, by simp, hfin ▸ ⟨2, rfl⟩, ⟨P, hP_cyc⟩, hx, hdet, hsq, hquad⟩

/-- Odd-degree counterexample for `arXiv:2405.18121` Theorem 1.1: for $K = \mathbb{F}_3$ and
$L = \mathbb{F}_{27}$, $L/K$ is a finite
Galois extension of degree $3$ with $\mathrm{char}(K) = 3 \ne 2$, and the Sylow $2$-subgroup of
$\mathrm{Gal}(L/K)$ is trivial (hence cyclic). Thus all hypotheses of Theorem 1.1(ii) as stated in
the paper hold, yet $\det B \in K$ and $L$ contains no quadratic extension of $K$. -/
theorem galoisMatrix_odd_degree_erratum_counterexample :
    ∃ (σ : Fin 3 ≃ Gal(GaloisField 3 3 / ZMod 3))
      (x : Fin 3 → GaloisField 3 3),
      ringChar (ZMod 3) ≠ 2 ∧
      (∀ P : Sylow 2 Gal(GaloisField 3 3 / ZMod 3), IsCyclic P) ∧
      LinearIndependent (ZMod 3) x ∧
      (Matrix.galoisMatrix σ x).det ∈ Set.range (algebraMap (ZMod 3) (GaloisField 3 3)) ∧
      ¬ ∃ (μ : ZMod 3) (α : GaloisField 3 3),
          (Matrix.galoisMatrix σ x).det = algebraMap (ZMod 3) (GaloisField 3 3) μ * α ∧
          Module.finrank (ZMod 3) (ZMod 3)⟮α⟯ = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 :=
    GaloisField.finrank 3 (by decide)
  have hcard : Fintype.card Gal(GaloisField 3 3 / ZMod 3) = 3 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (ZMod 3) (GaloisField 3 3), hfin]
  let σ : Fin 3 ≃ Gal(GaloisField 3 3 / ZMod 3) := (Fintype.equivFinOfCardEq hcard).symm
  let x : Fin 3 → GaloisField 3 3 :=
    (Module.finBasis (ZMod 3) (GaloisField 3 3)).reindex (finCongr hfin)
  have hx : LinearIndependent (ZMod 3) x := by
    simpa [x] using
      ((Module.finBasis (ZMod 3) (GaloisField 3 3)).reindex (finCongr hfin)).linearIndependent
  have hP_cyc : ∀ P : Sylow 2 Gal(GaloisField 3 3 / ZMod 3), IsCyclic P := fun P ↦ by
    have hfac : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hP1 : Nat.card P = 1 := by
      rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card, hcard, hfac, pow_zero]
    have hsub : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hP1).1
    exact ⟨1, fun g ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hdet_in : (Matrix.galoisMatrix σ x).det ∈
      Set.range (algebraMap (ZMod 3) (GaloisField 3 3)) :=
    det_galoisMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic σ x
      (Or.inr (Or.inl (by rw [hfin]; exact ⟨1, rfl⟩)))
  have hno_quad : ¬ ∃ (μ : ZMod 3) (α : GaloisField 3 3),
      (Matrix.galoisMatrix σ x).det = algebraMap (ZMod 3) (GaloisField 3 3) μ * α ∧
      Module.finrank (ZMod 3) (ZMod 3)⟮α⟯ = 2 := by
    rintro ⟨_, α, _, hα2⟩
    have hdvd : Module.finrank (ZMod 3) (ZMod 3)⟮α⟯ ∣
        Module.finrank (ZMod 3) (GaloisField 3 3) :=
      ⟨Module.finrank (ZMod 3)⟮α⟯ (GaloisField 3 3),
        (Module.finrank_mul_finrank (ZMod 3) (ZMod 3)⟮α⟯ (GaloisField 3 3)).symm⟩
    rw [hα2, hfin] at hdvd
    omega
  exact ⟨σ, x, by simp [ZMod.ringChar_zmod_n], hP_cyc, hx, hdet_in, hno_quad⟩

end WitnessesAndErratum

end Algebra

end GaloisMatrixAndDeterminant

end Papers.arxiv_2405_18121
