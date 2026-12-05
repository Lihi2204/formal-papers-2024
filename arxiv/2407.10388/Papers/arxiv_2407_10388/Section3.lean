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

public import PaperLib.GroupTheory.PGroup.Frattini
public import PaperLib.GroupTheory.Coxeter.StringCGroup.RankThree
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow

import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Papers.arxiv_2407_10388.GroupPrelims

/-!
# Structural Theorem for Rank-Three String C-Groups of Order $4p^m$

Formalization of Theorem 1 and Section 3 of Hou, Feng, Leemans, and Qu, *String C-groups of
order $4p^m$*, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For a non-degenerate rank-$3$ string C-group $(G, \{\rho_0, \rho_1, \rho_2\})$ of order
$4p^m$ ($p$ an odd prime, $m \ge 2$) and a Sylow $p$-subgroup $P \in \mathrm{Syl}_p(G)$, we
establish:

1. Normality of $P$ in $G$ (`sylow_normal_of_natCard_eq_four_mul_prime_pow`), complementary
   factorization against $\langle \rho_0, \rho_2 \rangle \cong C_2 \times C_2$
   (`sylow_isComplement'_closure_zero_two`), and semidirect product decomposition
   $P \rtimes \langle \rho_0, \rho_2 \rangle \simeq^* G$ (`sylow_semidirect_closure_zero_two`).
2. Schläfli-type divisibility: up to duality, $p \mid k_1$ and $2p \mid k_2$
   (`schlafliType_dvd_dualTuple_of_natCard_eq_four_mul_prime_pow` and
   `schlafliType_dvd_of_natCard_eq_four_mul_prime_pow`).
3. Generator rank $d(P) = 2$ (`sylow_rank_eq_two_of_natCard_eq_four_mul_prime_pow`).
4. The bundled main theorem `maintheorem`.

## Main declarations

* `finite_of_natCard_eq_four_mul_prime_pow`, `sylow_fg_of_natCard_eq_four_mul_prime_pow`
* `sylow_normal_of_natCard_eq_four_mul_prime_pow`, `sylow_isComplement'_closure_zero_two`,
  `sylowSemidirectClosureZeroTwoEquiv`, `sylowSemidirectClosureZeroTwoEquiv_def`,
  `sylowSemidirectClosureZeroTwoEquiv_apply`, `sylow_semidirect_closure_zero_two`
* `schlafliType_dvd_of_natCard_eq_four_mul_prime_pow`,
  `schlafliType_dvd_dualTuple_of_natCard_eq_four_mul_prime_pow`
* `sylow_rank_eq_two_of_fg_of_natCard_eq_four_mul_prime_pow`,
  `sylow_rank_eq_two_of_natCard_eq_four_mul_prime_pow`
* `maintheorem`

## Source correspondence

* `main.tex` (`arXiv:2407.10388`):
  * `\label{maintheorem}` (lines 196–203): `maintheorem`.
  * `\label{sec3}` (lines 320–381): `sylow_normal_of_natCard_eq_four_mul_prime_pow`,
    `sylow_isComplement'_closure_zero_two`, `sylow_semidirect_closure_zero_two`,
    `schlafliType_dvd_dualTuple_of_natCard_eq_four_mul_prime_pow`,
    `sylow_rank_eq_two_of_natCard_eq_four_mul_prime_pow`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2407_10388

open PaperLib

/-! ### 1. Finiteness and coprimality helpers -/

/-- Any type of cardinality $4 p^m$ ($p$ prime) is finite. -/
theorem finite_of_natCard_eq_four_mul_prime_pow {G : Type*} {p m : ℕ} [Fact p.Prime]
    (hcard : Nat.card G = 4 * p ^ m) : Finite G :=
  Nat.finite_of_card_ne_zero
    (hcard ▸ mul_ne_zero (by decide) (pow_ne_zero m (Fact.out : p.Prime).ne_zero))

/-- Every Sylow $p$-subgroup of a group of order $4 p^m$ ($p$ prime) is finitely generated. -/
theorem sylow_fg_of_natCard_eq_four_mul_prime_pow {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) : Group.FG ↥(P : Subgroup G) :=
  let _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  inferInstance

private lemma coprime_two_of_odd {p : ℕ} [Fact p.Prime] (hp : Odd p) : p.Coprime 2 :=
  (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd ↦
    (Nat.prime_two.eq_one_or_self_of_dvd p hd).elim
      (fun h1 ↦ absurd h1 (Fact.out : p.Prime).ne_one)
      (fun h2 ↦ absurd (h2 ▸ hp) (by decide))

private lemma coprime_four_of_odd {p : ℕ} [Fact p.Prime] (hp : Odd p) : p.Coprime 4 := by
  simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using (coprime_two_of_odd hp).pow_right 2

/-! ### 2. Normality of the Sylow $p$-subgroup and semidirect product decomposition -/

/-- For any rank-$3$ string C-group $(G, \{\rho_0, \rho_1, \rho_2\})$ of order $4p^m$ ($p$ an odd
prime), every Sylow $p$-subgroup $P \in \mathrm{Syl}_p(G)$ is normal in $G$. -/
theorem sylow_normal_of_natCard_eq_four_mul_prime_pow {G : Type*} [Group G] {p m : ℕ}
    [Fact p.Prime] (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hcop : p.Coprime 4 := coprime_four_of_odd hp
  have hcard' : Nat.card G = p ^ m * 4 := hcard.trans (mul_comm 4 (p ^ m))
  obtain ⟨hdvd4, hmod1, hidx_eq⟩ := sylow_third_theorem hcard' hcop
  have hP_card : Nat.card ↥(P : Subgroup G) = p ^ m := sylow_natCard_eq hcard' hcop P
  have hpos_syl : 0 < Nat.card (Sylow p G) := Finite.card_pos
  have hle4_syl : Nat.card (Sylow p G) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hne3 : Nat.card (Sylow p G) ≠ 3 := fun h3 ↦ by
    rw [h3] at hdvd4; exact absurd hdvd4 (by decide)
  have hdiv4 : Nat.card (Sylow p G) = 1 ∨ Nat.card (Sylow p G) = 2 ∨
      Nat.card (Sylow p G) = 4 := by omega
  rcases hdiv4 with h1 | h2 | h4
  · have hidx1 : (Subgroup.normalizer (P : Set G)).index = 1 := (hidx_eq P).symm.trans h1
    exact Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hidx1)
  · rw [h2] at hmod1
    have hdvd1 : p ∣ 1 := by
      simpa using (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hmod1.symm
    exact absurd (Nat.dvd_one.mp hdvd1) (Fact.out : p.Prime).ne_one
  · have hp3 : p = 3 := by
      rw [h4] at hmod1
      have hdvd3 : p ∣ 3 := by
        simpa using (Nat.modEq_iff_dvd' (by decide : 1 ≤ 4)).mp hmod1.symm
      exact (Nat.prime_three.eq_one_or_self_of_dvd p hdvd3).resolve_left
        (Fact.out : p.Prime).ne_one
    subst hp3
    classical
    have _ : Finite (Sylow 3 G) := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype (Sylow 3 G) := Fintype.ofFinite (Sylow 3 G)
    let φ : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
    let K : Subgroup G := φ.ker
    have hN_card : Nat.card ↥(Subgroup.normalizer ((P : Subgroup G) : Set G)) = 3 ^ m := by
      have hmul := (Subgroup.normalizer ((P : Subgroup G) : Set G)).card_mul_index
      have hidx4 : (Subgroup.normalizer ((P : Subgroup G) : Set G)).index = 4 := by
        simpa only [P.coe_coe] using (hidx_eq P).symm.trans h4
      rw [hidx4, hcard] at hmul
      omega
    have hNP : Subgroup.normalizer ((P : Subgroup G) : Set G) = (P : Subgroup G) :=
      (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [hP_card, hN_card])).symm
    have hKP : K ≤ (P : Subgroup G) := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      have hfix : g • P = P := by change φ g P = P; rw [hg]; rfl
      rw [← hNP]
      simpa only [P.coe_coe] using Sylow.smul_eq_iff_mem_normalizer.mp hfix
    have hK_dvd : Nat.card ↥K ∣ 3 ^ m := hP_card ▸ Subgroup.card_dvd_of_le hKP
    obtain ⟨a, ham, hKa⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hK_dvd
    by_cases ha_eq : a = m
    · have hK_eq_P : K = (P : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge hKP (by rw [hP_card, hKa, ha_eq])
      rw [← hK_eq_P]
      exact φ.normal_ker
    · have ham_lt : a < m := lt_of_le_of_ne ham ha_eq
      have hK_index : K.index = Nat.card ↥φ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      have hG_mul : Nat.card ↥K * Nat.card ↥φ.range = 4 * 3 ^ m := by
        rw [← hK_index, K.card_mul_index, hcard]
      have hrange_card : Nat.card ↥φ.range = 4 * 3 ^ (m - a) := by
        have hm_split : 3 ^ m = 3 ^ a * 3 ^ (m - a) := by
          rw [← pow_add, Nat.add_sub_of_le ham]
        rw [hKa, hm_split, show 4 * (3 ^ a * 3 ^ (m - a)) = 3 ^ a * (4 * 3 ^ (m - a)) by ring]
          at hG_mul
        exact Nat.mul_left_cancel (pow_pos (by decide) a) hG_mul
      have hperm_card : Nat.card (Equiv.Perm (Sylow 3 G)) = 24 := by
        rw [Nat.card_perm, h4]; decide
      have hdvd24 : 4 * 3 ^ (m - a) ∣ 24 := by
        rw [← hrange_card, ← hperm_card]
        exact Subgroup.card_subgroup_dvd_card φ.range
      have hma_eq : m - a = 1 := by
        have hle24 : 4 * 3 ^ (m - a) ≤ 24 := Nat.le_of_dvd (by decide) hdvd24
        have hlt2 : m - a < 2 := by
          by_contra hge2
          have h9 : 3 ^ 2 ≤ 3 ^ (m - a) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      have hrange_12 : Nat.card ↥φ.range = 12 := by rw [hrange_card, hma_eq]; decide
      have hrange_idx : φ.range.index = 2 := by
        have hmul := φ.range.card_mul_index
        rw [hrange_12, hperm_card] at hmul
        omega
      have hrange_alt : φ.range = alternatingGroup (Sylow 3 G) :=
        Equiv.Perm.eq_alternatingGroup_of_index_eq_two hrange_idx
      let kleinInPerm : Subgroup (Equiv.Perm (Sylow 3 G)) :=
        (alternatingGroup.kleinFour (Sylow 3 G)).map (alternatingGroup (Sylow 3 G)).subtype
      have hρ_mem_klein : ∀ i : Fin 3, φ (ρ i) ∈ kleinInPerm := by
        intro i
        have hmem_alt : φ (ρ i) ∈ alternatingGroup (Sylow 3 G) := hrange_alt ▸ ⟨ρ i, rfl⟩
        have hord_dvd : orderOf (φ (ρ i)) ∣ 2 ^ 1 := by
          rw [pow_one, orderOf_dvd_iff_pow_eq_one, ← map_pow, hρ.isInvolutionTuple.sq_eq_one i,
            map_one]
        have hcyc := alternatingGroup.mem_kleinFour_of_order_two_pow h4 hmem_alt hord_dvd
        refine Subgroup.mem_map.mpr ⟨⟨φ (ρ i), hmem_alt⟩, ?_, rfl⟩
        rw [← SetLike.mem_coe, alternatingGroup.coe_kleinFour_of_card_eq_four h4]
        rcases hcyc with h0 | h22
        · exact Or.inl (Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h0))
        · exact Or.inr h22
      have hrange_le_klein : φ.range ≤ kleinInPerm := by
        rw [← Subgroup.map_top, ← hρ.closure_range_eq_top, MonoidHom.map_closure,
          Subgroup.closure_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact hρ_mem_klein i
      have hklein_card : Nat.card ↥kleinInPerm = 4 := by
        rw [Subgroup.card_map_of_injective (alternatingGroup (Sylow 3 G)).subtype_injective,
          alternatingGroup.kleinFour_card_of_card_eq_four h4]
      have hle_card : Nat.card ↥φ.range ≤ Nat.card ↥kleinInPerm :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hrange_le_klein)
          (Subgroup.inclusion_injective hrange_le_klein)
      omega

/-- In a rank-$3$ string C-group $(G, \{\rho_0, \rho_1, \rho_2\})$ of order $4p^m$ ($p$ an odd
prime), every Sylow $p$-subgroup $P$ and the Klein four parabolic subgroup
$\langle \rho_0, \rho_2 \rangle$ are complementary in $G$. -/
theorem sylow_isComplement'_closure_zero_two {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) :
    (P : Subgroup G).IsComplement' (Subgroup.closure ({ρ 0, ρ 2} : Set G)) := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hP_card : Nat.card ↥(P : Subgroup G) = p ^ m :=
    sylow_natCard_eq (hcard.trans (mul_comm 4 (p ^ m))) (coprime_four_of_odd hp) P
  have hK_card : Nat.card ↥(Subgroup.closure ({ρ 0, ρ 2} : Set G)) = 4 :=
    hρ.natCard_closure_zero_two
  have hmul : Nat.card ↥(P : Subgroup G) * Nat.card ↥(Subgroup.closure ({ρ 0, ρ 2} : Set G)) =
      Nat.card G := by
    rw [hP_card, hK_card, hcard, mul_comm]
  have hcop : Nat.Coprime (Nat.card ↥(P : Subgroup G))
      (Nat.card ↥(Subgroup.closure ({ρ 0, ρ 2} : Set G))) := by
    rw [hP_card, hK_card]
    exact (coprime_four_of_odd hp).pow_left m
  exact Subgroup.isComplement'_of_coprime hmul hcop

/-- Canonical semidirect product isomorphism
$P \rtimes \langle \rho_0, \rho_2 \rangle \simeq^* G$ for a rank-$3$ string C-group of order
$4p^m$ ($p$ an odd prime). -/
noncomputable def sylowSemidirectClosureZeroTwoEquiv {G : Type*} [Group G] {p m : ℕ}
    [Fact p.Prime] (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) :
    (↥(P : Subgroup G) ⋊[(@MulAut.conjNormal G _ (P : Subgroup G)
      (sylow_normal_of_natCard_eq_four_mul_prime_pow hp hρ hcard P)).comp
      (Subgroup.closure ({ρ 0, ρ 2} : Set G)).subtype]
      ↥(Subgroup.closure ({ρ 0, ρ 2} : Set G))) ≃* G :=
  let _ : (P : Subgroup G).Normal := sylow_normal_of_natCard_eq_four_mul_prime_pow hp hρ hcard P
  let K : Subgroup G := Subgroup.closure ({ρ 0, ρ 2} : Set G)
  let φ : ↥K →* MulAut ↥(P : Subgroup G) := MulAut.conjNormal.comp K.subtype
  have hbij : Function.Bijective
      (SemidirectProduct.lift (φ := φ) (P : Subgroup G).subtype K.subtype fun k ↦ by
        ext u
        rfl) :=
    (SemidirectProduct.equivProd.bijective_comp _).mpr
      (sylow_isComplement'_closure_zero_two hp hρ hcard P)
  MulEquiv.ofBijective
    (SemidirectProduct.lift (φ := φ) (P : Subgroup G).subtype K.subtype fun k ↦ by
      ext u
      rfl)
    hbij

/-- Explicit coercion formula for `sylowSemidirectClosureZeroTwoEquiv`. -/
theorem sylowSemidirectClosureZeroTwoEquiv_def {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) :
    ⇑(sylowSemidirectClosureZeroTwoEquiv hp hρ hcard P) = fun x ↦ x.1.1 * x.2.1 := by rfl

/-- Evaluation of `sylowSemidirectClosureZeroTwoEquiv` multiplies the two subgroup components in
$G$. -/
@[simp, grind =] theorem sylowSemidirectClosureZeroTwoEquiv_apply {G : Type*} [Group G]
    {p m : ℕ} [Fact p.Prime] (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G)
    (x : ↥(P : Subgroup G) ⋊[(@MulAut.conjNormal G _ (P : Subgroup G)
      (sylow_normal_of_natCard_eq_four_mul_prime_pow hp hρ hcard P)).comp
      (Subgroup.closure ({ρ 0, ρ 2} : Set G)).subtype]
      ↥(Subgroup.closure ({ρ 0, ρ 2} : Set G))) :
    sylowSemidirectClosureZeroTwoEquiv hp hρ hcard P x = x.1.1 * x.2.1 := by rfl

/-- Existence of the semidirect product isomorphism
$P \rtimes \langle \rho_0, \rho_2 \rangle \simeq^* G$ for a rank-$3$ string C-group of order
$4p^m$ ($p$ an odd prime). -/
theorem sylow_semidirect_closure_zero_two {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) :
    Nonempty
      ((↥(P : Subgroup G) ⋊[(@MulAut.conjNormal G _ (P : Subgroup G)
        (sylow_normal_of_natCard_eq_four_mul_prime_pow hp hρ hcard P)).comp
        (Subgroup.closure ({ρ 0, ρ 2} : Set G)).subtype]
        ↥(Subgroup.closure ({ρ 0, ρ 2} : Set G))) ≃* G) :=
  ⟨sylowSemidirectClosureZeroTwoEquiv hp hρ hcard P⟩

/-! ### 3. Schläfli-type divisibility -/

private lemma schlafliType_dvd_two_mul_prime_pow {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (i : Fin 2) : Group.schlafliType ρ i ∣ 2 * p ^ m := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hC : Group.IsStringCGroup ρ := hρ.isStringCGroup
  have h3 : 3 ≤ Group.schlafliType ρ i :=
    (Group.isNondegenerateStringCGroup_iff_three_le.mp hρ).2 i
  have hpos : 0 < Group.schlafliType ρ i := by omega
  have hnat : Nat.card ↥(Subgroup.closure
      ({ρ ⟨i.1, by omega⟩, ρ ⟨i.1 + 1, by omega⟩} : Set G)) = 2 * Group.schlafliType ρ i := by
    rw [Group.schlafliType_def]
    exact Group.natCard_closure_pair_involutions (hC.orderOf_eq_two _) (hC.orderOf_eq_two _)
      (by rwa [← Group.schlafliType_def])
  have hdvd : 2 * Group.schlafliType ρ i ∣ 2 * (2 * p ^ m) := by
    calc 2 * Group.schlafliType ρ i
      _ = Nat.card ↥(Subgroup.closure
          ({ρ ⟨i.1, by omega⟩, ρ ⟨i.1 + 1, by omega⟩} : Set G)) := hnat.symm
      _ ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
      _ = 2 * (2 * p ^ m) := by rw [hcard]; ring
  exact Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd

private lemma prime_dvd_schlafliType {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (i : Fin 2) : p ∣ Group.schlafliType ρ i := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hdvd := schlafliType_dvd_two_mul_prime_pow hρ hcard i
  have h3 : 3 ≤ Group.schlafliType ρ i :=
    (Group.isNondegenerateStringCGroup_iff_three_le.mp hρ).2 i
  by_contra hndvd
  have hcop : (p ^ m).Coprime (Group.schlafliType ρ i) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).pow_left m
  have hdvd2 : Group.schlafliType ρ i ∣ 2 :=
    hcop.symm.dvd_of_dvd_mul_right (by simpa only [mul_comm] using hdvd)
  have hle2 : Group.schlafliType ρ i ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  omega

private lemma mem_sylow_of_pow_prime_pow_eq_one {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) [(P : Subgroup G).Normal]
    {g : G} (hg : g ^ p ^ m = 1) : g ∈ (P : Subgroup G) := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hcop : p.Coprime 4 := coprime_four_of_odd hp
  have hq_card : Nat.card (G ⧸ (P : Subgroup G)) = 4 := by
    rw [← Subgroup.index_eq_card]
    exact sylow_index_eq (hcard.trans (mul_comm 4 (p ^ m))) hcop P
  let π := QuotientGroup.mk' (P : Subgroup G)
  have hord1 : orderOf (π g) ∣ p ^ m :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, hg, map_one])
  have hord2 : orderOf (π g) ∣ 4 := hq_card ▸ orderOf_dvd_natCard (π g)
  have hord : orderOf (π g) = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_left m) hord1 hord2
  exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp hord)

/-- For a non-degenerate rank-$3$ string C-group of order $4p^m$ ($p$ an odd prime), either
$(p \mid k_1 \text{ and } 2p \mid k_2)$ or $(p \mid k_2 \text{ and } 2p \mid k_1)$. -/
theorem schlafliType_dvd_of_natCard_eq_four_mul_prime_pow {G : Type*} [Group G] {p m : ℕ}
    [Fact p.Prime] (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) :
    (p ∣ Group.schlafliType ρ 0 ∧ 2 * p ∣ Group.schlafliType ρ 1) ∨
      (p ∣ Group.schlafliType ρ 1 ∧ 2 * p ∣ Group.schlafliType ρ 0) := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hC : Group.IsStringCGroup ρ := hρ.isStringCGroup
  have hp0 : p ∣ Group.schlafliType ρ 0 := prime_dvd_schlafliType hρ hcard 0
  have hp1 : p ∣ Group.schlafliType ρ 1 := prime_dvd_schlafliType hρ hcard 1
  have h2_or : 2 ∣ Group.schlafliType ρ 0 ∨ 2 ∣ Group.schlafliType ρ 1 := by
    by_contra hneither
    rw [not_or] at hneither
    rcases hneither with ⟨hn0, hn1⟩
    have hd0 : Group.schlafliType ρ 0 ∣ p ^ m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hn0).symm.dvd_of_dvd_mul_left
        (schlafliType_dvd_two_mul_prime_pow hρ hcard 0)
    have hd1 : Group.schlafliType ρ 1 ∣ p ^ m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hn1).symm.dvd_of_dvd_mul_left
        (schlafliType_dvd_two_mul_prime_pow hρ hcard 1)
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have _ : (P : Subgroup G).Normal :=
      sylow_normal_of_natCard_eq_four_mul_prime_pow hp hC hcard P
    have h01_mem : ρ 0 * ρ 1 ∈ (P : Subgroup G) :=
      mem_sylow_of_pow_prime_pow_eq_one hp hcard P
        (orderOf_dvd_iff_pow_eq_one.mp (by rwa [← Group.schlafliType_three_zero]))
    have h12_mem : ρ 1 * ρ 2 ∈ (P : Subgroup G) :=
      mem_sylow_of_pow_prime_pow_eq_one hp hcard P
        (orderOf_dvd_iff_pow_eq_one.mp (by rwa [← Group.schlafliType_three_one]))
    let π := QuotientGroup.mk' (P : Subgroup G)
    have hπ0 : π (ρ 0) ^ 2 = 1 := by
      rw [← map_pow, hC.isInvolutionTuple.sq_eq_one 0, map_one]
    have hπ01 : π (ρ 0) = π (ρ 1) := by
      have hmul : π (ρ 0) * π (ρ 1) = 1 := by
        rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr h01_mem
      exact mul_left_cancel ((sq (π (ρ 0)) ▸ hπ0).trans hmul.symm)
    have hπ12 : π (ρ 1) = π (ρ 2) := by
      have hmul : π (ρ 1) * π (ρ 2) = 1 := by
        rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr h12_mem
      have hsq : π (ρ 1) * π (ρ 1) = 1 := by
        rw [← sq, ← map_pow, hC.isInvolutionTuple.sq_eq_one 1, map_one]
      exact mul_left_cancel (hsq.trans hmul.symm)
    have hq_top : Subgroup.zpowers (π (ρ 0)) = ⊤ := by
      rw [Subgroup.zpowers_eq_closure, ← Subgroup.map_top_of_surjective π
          (QuotientGroup.mk'_surjective _), ← hC.closure_range_eq_top, MonoidHom.map_closure]
      refine congrArg Subgroup.closure ?_
      ext q
      simp only [Set.mem_singleton_iff, Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine ⟨fun h ↦ ⟨0, h.symm⟩, ?_⟩
      rintro ⟨i, hi⟩
      fin_cases i
      · exact hi.symm
      · exact (hi ▸ hπ01).symm
      · exact (hi ▸ hπ01.trans hπ12).symm
    have hq_card_le2 : Nat.card (G ⧸ (P : Subgroup G)) ≤ 2 := by
      rw [← Subgroup.card_top (G := G ⧸ (P : Subgroup G)), ← hq_top, Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one (by decide) hπ0
    have hq_card_eq4 : Nat.card (G ⧸ (P : Subgroup G)) = 4 := by
      rw [← Subgroup.index_eq_card]
      exact sylow_index_eq (hcard.trans (mul_comm 4 (p ^ m))) (coprime_four_of_odd hp) P
    omega
  have hcop2p : Nat.Coprime 2 p := (coprime_two_of_odd hp).symm
  rcases h2_or with h20 | h21
  · exact Or.inr ⟨hp1, hcop2p.mul_dvd_of_dvd_of_dvd h20 hp0⟩
  · exact Or.inl ⟨hp0, hcop2p.mul_dvd_of_dvd_of_dvd h21 hp1⟩

/-- For a non-degenerate rank-$3$ string C-group $(G, \{\rho_0, \rho_1, \rho_2\})$ of order
$4p^m$ ($p$ an odd prime), up to duality $p \mid k_1$ and $2p \mid k_2$. -/
theorem schlafliType_dvd_dualTuple_of_natCard_eq_four_mul_prime_pow {G : Type*} [Group G]
    {p m : ℕ} [Fact p.Prime] (hp : Odd p) {ρ : Fin 3 → G}
    (hρ : Group.IsNondegenerateStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m) :
    (p ∣ Group.schlafliType ρ 0 ∧ 2 * p ∣ Group.schlafliType ρ 1) ∨
      (p ∣ Group.schlafliType (Group.dualTuple ρ) 0 ∧
        2 * p ∣ Group.schlafliType (Group.dualTuple ρ) 1) := by
  have hsq := hρ.isStringCGroup.isInvolutionTuple.sq_eq_one
  rw [Group.schlafliType_dualTuple_three_zero hsq, Group.schlafliType_dualTuple_three_one hsq]
  exact schlafliType_dvd_of_natCard_eq_four_mul_prime_pow hp hρ hcard

/-! ### 4. Generator rank of the Sylow $p$-subgroup -/

private lemma closure_pair_of_ne_one_kleinFour {G : Type*} [Group G] {ρ : Fin 3 → G}
    (hC : Group.IsStringCGroup ρ) {k : G}
    (hk : k ∈ Subgroup.closure ({ρ 0, ρ 2} : Set G)) (hk1 : k ≠ 1) :
    ∃ k' ∈ Subgroup.closure ({ρ 0, ρ 2} : Set G),
      Subgroup.closure ({k, k'} : Set G) = Subgroup.closure ({ρ 0, ρ 2} : Set G) := by
  have hk_mem : k ∈ ({1, ρ 0, ρ 2, ρ 0 * ρ 2} : Set G) := by
    rw [← hC.coe_closure_zero_two]; exact hk
  rcases hk_mem with rfl | rfl | rfl | hmul
  · exact absurd rfl hk1
  · refine ⟨ρ 2, Subgroup.subset_closure (by simp), rfl⟩
  · refine ⟨ρ 0, Subgroup.subset_closure (by simp), ?_⟩
    rw [Set.pair_comm]
  · rw [Set.mem_singleton_iff] at hmul
    subst hmul
    refine ⟨ρ 0, Subgroup.subset_closure (by simp), le_antisymm ?_ ?_⟩
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
      · exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · have h0 : ρ 0 ∈ Subgroup.closure ({ρ 0 * ρ 2, ρ 0} : Set G) :=
          Subgroup.subset_closure (by simp)
        have h02 : ρ 0 * ρ 2 ∈ Subgroup.closure ({ρ 0 * ρ 2, ρ 0} : Set G) :=
          Subgroup.subset_closure (by simp)
        have hm := Subgroup.mul_mem _ (Subgroup.inv_mem _ h0) h02
        rwa [← mul_assoc, hC.isInvolutionTuple.inv_eq_self 0,
          hC.isInvolutionTuple.mul_self_eq_one 0, one_mul] at hm

private lemma mem_normalizer_of_sq_eq_one_of_closure_pair {G : Type*} [Group G] {a b y : G}
    (hy : y ^ 2 = 1) (ha : rightConj a y ∈ Subgroup.closure ({a, b} : Set G))
    (hb : rightConj b y ∈ Subgroup.closure ({a, b} : Set G)) :
    y ∈ Subgroup.normalizer (Subgroup.closure ({a, b} : Set G) : Set G) := by
  have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by simpa only [sq] using hy)
  have hconj_eq : ∀ h : G, y * h * y⁻¹ = rightConj h y := fun h ↦ by rw [rightConj_def, hy_inv]
  have hconj : ∀ h ∈ Subgroup.closure ({a, b} : Set G),
      rightConj h y ∈ Subgroup.closure ({a, b} : Set G) := by
    let S : Subgroup G := (Subgroup.closure ({a, b} : Set G)).comap (MulAut.conj y).toMonoidHom
    have hle : Subgroup.closure ({a, b} : Set G) ≤ S := by
      rw [Subgroup.closure_le]
      rintro x (hx | hx)
      · rw [hx]; change y * a * y⁻¹ ∈ Subgroup.closure ({a, b} : Set G); rwa [hconj_eq]
      · rw [Set.mem_singleton_iff.mp hx]
        change y * b * y⁻¹ ∈ Subgroup.closure ({a, b} : Set G); rwa [hconj_eq]
    intro h hh
    have hm : y * h * y⁻¹ ∈ Subgroup.closure ({a, b} : Set G) := hle hh
    rwa [hconj_eq] at hm
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ by rw [hconj_eq]; exact hconj h hh, fun hh ↦ ?_⟩
  have hstep := hconj (y * h * y⁻¹) hh
  rwa [rightConj_def, show y⁻¹ * (y * h * y⁻¹) * y = h by group] at hstep

private lemma exists_nontrivial_inter_of_isCyclic_isPGroup {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hcyc : IsCyclic P) (hP : IsPGroup p P) {x y : P}
    (hx : x ≠ 1) (hy : y ≠ 1) : ∃ z : P, z ≠ 1 ∧ z ∈ Subgroup.zpowers x ∧
      z ∈ Subgroup.zpowers y := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨a, ha⟩ := hP.exists_orderOf_eq_pow x
  obtain ⟨b, hb⟩ := hP.exists_orderOf_eq_pow y
  have ha0 : a ≠ 0 := fun h0 ↦ hx (orderOf_eq_one_iff.mp (by rw [ha, h0, pow_zero]))
  have hb0 : b ≠ 0 := fun h0 ↦ hy (orderOf_eq_one_iff.mp (by rw [hb, h0, pow_zero]))
  let x₀ : P := x ^ p ^ (a - 1)
  let y₀ : P := y ^ p ^ (b - 1)
  have hx₀_ord : orderOf x₀ = p := by
    dsimp [x₀]
    rw [orderOf_pow, ha, Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le a 1))]
    calc p ^ a / p ^ (a - 1) = (p * p ^ (a - 1)) / p ^ (a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ = p := Nat.mul_div_left p (pow_pos (Fact.out : p.Prime).pos _)
  have hy₀_ord : orderOf y₀ = p := by
    dsimp [y₀]
    rw [orderOf_pow, hb, Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le b 1))]
    calc p ^ b / p ^ (b - 1) = (p * p ^ (b - 1)) / p ^ (b - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ = p := Nat.mul_div_left p (pow_pos (Fact.out : p.Prime).pos _)
  have hx₀_pow : x₀ ^ p = 1 := by rw [← hx₀_ord, pow_orderOf_eq_one]
  have hy₀_pow : y₀ ^ p = 1 := by rw [← hy₀_ord, pow_orderOf_eq_one]
  let S : Finset P := {z : P | z ^ p = 1}
  let Z : Finset P := (Subgroup.zpowers y₀ : Set P).toFinset
  have hZ_sub_S : Z ⊆ S := by
    intro z hz
    dsimp [Z] at hz
    rw [Set.mem_toFinset, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hz
    obtain ⟨k, rfl⟩ := hz
    dsimp [S]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hy₀_pow, one_zpow]⟩
  have hS_le_p : S.card ≤ p := IsCyclic.card_pow_eq_one_le (α := P) (Fact.out : p.Prime).pos
  have hZ_eq_p : Z.card = p := by
    dsimp [Z]
    rw [← Nat.card_eq_card_toFinset]
    change Nat.card ↥(Subgroup.zpowers y₀) = p
    rw [Nat.card_zpowers, hy₀_ord]
  have hZS : Z = S := Finset.eq_of_subset_of_card_le hZ_sub_S (hZ_eq_p ▸ hS_le_p)
  have hx₀_mem_y₀ : x₀ ∈ Subgroup.zpowers y₀ := by
    have hx₀_S : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_pow⟩
    rw [← hZS] at hx₀_S
    dsimp [Z] at hx₀_S
    rwa [Set.mem_toFinset] at hx₀_S
  have hx₀_ne : x₀ ≠ 1 := fun h1 ↦
    (Fact.out : p.Prime).ne_one (by rw [← hx₀_ord, h1, orderOf_one])
  refine ⟨x₀, hx₀_ne, Subgroup.npow_mem_zpowers x (p ^ (a - 1)), ?_⟩
  exact (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers y (p ^ (b - 1)))) hx₀_mem_y₀

private lemma mem_closure_singleton_involution_iff {G : Type*} [Group G] {a x : G}
    (ha : a ^ 2 = 1) : x ∈ Subgroup.closure ({a} : Set G) ↔ x = 1 ∨ x = a := by
  have ha' : a * a = 1 := by simpa only [sq] using ha
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha'
  let K : Subgroup G :=
    { carrier := {1, a}
      one_mem' := by simp
      mul_mem' := by rintro u v (rfl | rfl) (rfl | rfl) <;> simp [ha']
      inv_mem' := by rintro u (rfl | rfl) <;> simp [hai] }
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hle : Subgroup.closure ({a} : Set G) ≤ K := by rw [Subgroup.closure_le]; simp [K]
    simpa [K] using hle hx
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)

/-- For a non-degenerate rank-$3$ string C-group $(G, \{\rho_0, \rho_1, \rho_2\})$ of order
$4p^m$ ($p$ an odd prime) and a Sylow $p$-subgroup $P \in \mathrm{Syl}_p(G)$, the generator rank
of $P$ equals $2$ (with `[Group.FG ↥(P : Subgroup G)]` in scope). -/
theorem sylow_rank_eq_two_of_fg_of_natCard_eq_four_mul_prime_pow {G : Type*} [Group G]
    {p m : ℕ} [Fact p.Prime] (hp : Odd p) {ρ : Fin 3 → G}
    (hρ : Group.IsNondegenerateStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) [Group.FG ↥(P : Subgroup G)] : Group.rank ↥(P : Subgroup G) = 2 := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hC : Group.IsStringCGroup ρ := hρ.isStringCGroup
  have hnorm : (P : Subgroup G).Normal :=
    sylow_normal_of_natCard_eq_four_mul_prime_pow hp hC hcard P
  let K : Subgroup G := Subgroup.closure ({ρ 0, ρ 2} : Set G)
  have hcompl : (P : Subgroup G).IsComplement' K :=
    sylow_isComplement'_closure_zero_two hp hC hcard P
  have hrank_le2 : Group.rank ↥(P : Subgroup G) ≤ 2 := by
    obtain ⟨⟨⟨u, hu⟩, ⟨k, hk⟩⟩, huk, -⟩ := hcompl.existsUnique (ρ 1)
    dsimp at huk
    have hk_sq : k ^ 2 = 1 := by
      have _ := hC.isKleinFour_closure_zero_two
      have hsq : (⟨k, hk⟩ : ↥K) ^ 2 = 1 := by
        rw [sq]
        exact IsKleinFour.mul_self (⟨k, hk⟩ : ↥K)
      exact Subtype.ext_iff.mp hsq
    have hk_inv : k⁻¹ = k := inv_eq_of_mul_eq_one_right (by simpa only [sq] using hk_sq)
    have hu_conj_k : rightConj u k = u⁻¹ := by
      have hsq1 : (u * k) * (u * k) = 1 := by
        rw [huk, ← sq]
        exact hC.isInvolutionTuple.sq_eq_one 1
      have hmul : u * rightConj u k = 1 := by
        calc u * rightConj u k = u * (k⁻¹ * u * k) := by rw [rightConj_def]
          _ = u * (k * u * k) := by rw [hk_inv]
          _ = (u * k) * (u * k) := by group
          _ = 1 := hsq1
      exact eq_inv_of_mul_eq_one_right hmul
    have hk_ne1 : k ≠ 1 := by
      rintro rfl
      rw [mul_one] at huk
      have hcop : (orderOf (⟨ρ 1, huk ▸ hu⟩ : ↥(P : Subgroup G))).Coprime 2 :=
        P.isPGroup.orderOf_coprime (coprime_two_of_odd hp) ⟨ρ 1, huk ▸ hu⟩
      rw [Subgroup.orderOf_mk, hC.orderOf_eq_two 1] at hcop
      exact absurd hcop (by decide)
    obtain ⟨k', hk', hk_gen⟩ := closure_pair_of_ne_one_kleinFour hC hk hk_ne1
    have hk'_sq : k' ^ 2 = 1 := by
      have _ := hC.isKleinFour_closure_zero_two
      have hsq : (⟨k', hk'⟩ : ↥K) ^ 2 = 1 := by
        rw [sq]
        exact IsKleinFour.mul_self (⟨k', hk'⟩ : ↥K)
      exact Subtype.ext_iff.mp hsq
    have hcomm_kk' : k' * k = k * k' := by
      have _ := hC.isKleinFour_closure_zero_two
      have _ := IsKleinFour.isMulCommutative (G := ↥K)
      exact Subtype.ext_iff.mp (mul_comm' (⟨k', hk'⟩ : ↥K) ⟨k, hk⟩)
    let H : Subgroup G := Subgroup.closure ({u, rightConj u k'} : Set G)
    have hH_le_P : H ≤ (P : Subgroup G) := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact hu
      · rw [rightConj_def]
        exact hnorm.conj_mem' u hu k'
    have hk'_norm : k' ∈ Subgroup.normalizer (H : Set G) := by
      refine mem_normalizer_of_sq_eq_one_of_closure_pair hk'_sq ?_ ?_
      · exact Subgroup.subset_closure (by simp)
      · rw [rightConj_rightConj, show k' * k' = 1 by simpa only [sq] using hk'_sq,
          rightConj_one]
        exact Subgroup.subset_closure (by simp)
    have hk_norm : k ∈ Subgroup.normalizer (H : Set G) := by
      refine mem_normalizer_of_sq_eq_one_of_closure_pair hk_sq ?_ ?_
      · rw [hu_conj_k]
        exact H.inv_mem (Subgroup.subset_closure (by simp))
      · rw [rightConj_rightConj, hcomm_kk', ← rightConj_rightConj, hu_conj_k, inv_rightConj]
        exact H.inv_mem (Subgroup.subset_closure (by simp))
    have hK_le_norm : K ≤ Subgroup.normalizer (H : Set G) := by
      dsimp [K]
      rw [← hk_gen, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact hk_norm
      · exact hk'_norm
    have hHK_top : H ⊔ K = ⊤ := by
      rw [eq_top_iff, ← hC.closure_range_eq_top, Subgroup.closure_le]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
      · dsimp; rw [← huk]
        exact Subgroup.mul_mem_sup (Subgroup.subset_closure (by simp)) hk
      · exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
    have hH_norm : H.Normal := by
      rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hHK_top]
      exact sup_le Subgroup.le_normalizer hK_le_norm
    have hHK_inf : H ⊓ K = ⊥ :=
      le_bot_iff.mp (hcompl.disjoint.eq_bot ▸ inf_le_inf_right K hH_le_P)
    have hH_idx : H.index = 4 := by
      calc H.index = H.relIndex ⊤ := (Subgroup.relIndex_top_right H).symm
        _ = H.relIndex (K ⊔ H) := by rw [sup_comm, hHK_top]
        _ = H.relIndex K := Subgroup.relIndex_sup_right K H
        _ = (H ⊓ K).relIndex K := (Subgroup.inf_relIndex_right H K).symm
        _ = (⊥ : Subgroup G).relIndex K := by rw [hHK_inf]
        _ = Nat.card ↥K := by simp [Subgroup.relIndex]
        _ = 4 := hC.natCard_closure_zero_two
    have hH_card : Nat.card ↥H = Nat.card ↥(P : Subgroup G) := by
      have h1 : Nat.card ↥H * 4 = 4 * p ^ m := hcard ▸ (hH_idx ▸ H.card_mul_index)
      have h2 : Nat.card ↥(P : Subgroup G) = p ^ m :=
        sylow_natCard_eq (hcard.trans (mul_comm 4 (p ^ m))) (coprime_four_of_odd hp) P
      rw [h2]
      omega
    have hH_eq_P : H = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hH_le_P hH_card.ge
    classical
    have hconj_mem : rightConj u k' ∈ (P : Subgroup G) :=
      hH_le_P (Subgroup.subset_closure (by simp))
    let S : Finset ↥(P : Subgroup G) := {⟨u, hu⟩, ⟨rightConj u k', hconj_mem⟩}
    have himg : (P : Subgroup G).subtype '' (S : Set ↥(P : Subgroup G)) =
        {u, rightConj u k'} := by
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, Subgroup.coe_subtype]
    have hS_closure : Subgroup.closure (S : Set ↥(P : Subgroup G)) = ⊤ := by
      apply Subgroup.map_injective (P : Subgroup G).subtype_injective
      rw [MonoidHom.map_closure, himg, Subgroup.map_top, Subgroup.range_subtype, ← hH_eq_P]
    exact (Group.rank_le hS_closure).trans Finset.card_le_two
  have hnot_le1 : ¬ Group.rank ↥(P : Subgroup G) ≤ 1 := by
    intro hle1
    have hcyc : IsCyclic ↥(P : Subgroup G) := Group.isCyclic_iff_rank_le_one.mpr hle1
    let x : G := (ρ 0 * ρ 1) ^ 2
    let y : G := (ρ 1 * ρ 2) ^ 2
    have hxP : x ∈ (P : Subgroup G) := by
      refine mem_sylow_of_pow_prime_pow_eq_one hp hcard P ?_
      rw [← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp (by
        simpa only [Group.schlafliType_three_zero] using
          schlafliType_dvd_two_mul_prime_pow hρ hcard 0)
    have hyP : y ∈ (P : Subgroup G) := by
      refine mem_sylow_of_pow_prime_pow_eq_one hp hcard P ?_
      rw [← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp (by
        simpa only [Group.schlafliType_three_one] using
          schlafliType_dvd_two_mul_prime_pow hρ hcard 1)
    have h3 := (Group.isNondegenerateStringCGroup_iff_three_le.mp hρ).2
    have hx_ne : (⟨x, hxP⟩ : ↥(P : Subgroup G)) ≠ 1 := by
      intro h1
      have hx1 : (ρ 0 * ρ 1) ^ 2 = 1 := Subtype.ext_iff.mp h1
      have hle2 : Group.schlafliType ρ 0 ≤ 2 := by
        rw [Group.schlafliType_three_zero]
        exact orderOf_le_of_pow_eq_one (by decide) hx1
      have := h3 0
      omega
    have hy_ne : (⟨y, hyP⟩ : ↥(P : Subgroup G)) ≠ 1 := by
      intro h1
      have hy1 : (ρ 1 * ρ 2) ^ 2 = 1 := Subtype.ext_iff.mp h1
      have hle2 : Group.schlafliType ρ 1 ≤ 2 := by
        rw [Group.schlafliType_three_one]
        exact orderOf_le_of_pow_eq_one (by decide) hy1
      have := h3 1
      omega
    obtain ⟨z, hz_ne, hz_x, hz_y⟩ :=
      exists_nontrivial_inter_of_isCyclic_isPGroup hcyc P.isPGroup hx_ne hy_ne
    have hz_val_ne : z.1 ≠ 1 := fun h1 ↦ hz_ne (Subtype.ext h1)
    have hz_01 : z.1 ∈ Subgroup.closure ({ρ 0, ρ 1} : Set G) := by
      have hz_gx : z.1 ∈ Subgroup.zpowers x := by
        obtain ⟨k, hk⟩ := hz_x
        exact ⟨k, by rw [← hk]; rfl⟩
      have hx_01 : x ∈ Subgroup.closure ({ρ 0, ρ 1} : Set G) :=
        Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) 2
      exact (Subgroup.zpowers_le.mpr hx_01) hz_gx
    have hz_12 : z.1 ∈ Subgroup.closure ({ρ 1, ρ 2} : Set G) := by
      have hz_gy : z.1 ∈ Subgroup.zpowers y := by
        obtain ⟨k, hk⟩ := hz_y
        exact ⟨k, by rw [← hk]; rfl⟩
      have hy_12 : y ∈ Subgroup.closure ({ρ 1, ρ 2} : Set G) :=
        Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) 2
      exact (Subgroup.zpowers_le.mpr hy_12) hz_gy
    have hinf_1 := ((Group.isStringCGroup_fin_three_iff hC.isInvolutionTuple).mp hC).2.2
    have hz_1 : z.1 ∈ Subgroup.closure ({ρ 1} : Set G) := by
      rw [← hinf_1]
      exact ⟨hz_01, hz_12⟩
    rw [mem_closure_singleton_involution_iff (hC.isInvolutionTuple.sq_eq_one 1)] at hz_1
    have hz_eq_r1 : z.1 = ρ 1 := hz_1.resolve_left hz_val_ne
    have hr1_P : ρ 1 ∈ (P : Subgroup G) := hz_eq_r1 ▸ z.2
    have hcop : (orderOf (⟨ρ 1, hr1_P⟩ : ↥(P : Subgroup G))).Coprime 2 :=
      P.isPGroup.orderOf_coprime (coprime_two_of_odd hp) ⟨ρ 1, hr1_P⟩
    rw [Subgroup.orderOf_mk, hC.orderOf_eq_two 1] at hcop
    exact absurd hcop (by decide)
  omega

/-- `Group.FG`-free form of `sylow_rank_eq_two_of_fg_of_natCard_eq_four_mul_prime_pow`. -/
theorem sylow_rank_eq_two_of_natCard_eq_four_mul_prime_pow {G : Type*} [Group G] {p m : ℕ}
    [Fact p.Prime] (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) :
    @Group.rank ↥(P : Subgroup G) _ (sylow_fg_of_natCard_eq_four_mul_prime_pow hcard P) = 2 :=
  @sylow_rank_eq_two_of_fg_of_natCard_eq_four_mul_prime_pow G _ p m _ hp ρ hρ hcard P
    (sylow_fg_of_natCard_eq_four_mul_prime_pow hcard P)

/-- The condition $2 \le m$ follows automatically from the remaining hypotheses of Theorem 1
(since $d(P) = 2$ forces $p^2 = |P / \Phi(P)| \mid |P| = p^m$). -/
theorem two_le_of_natCard_eq_four_mul_prime_pow {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime]
    (hp : Odd p) {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ)
    (hcard : Nat.card G = 4 * p ^ m) (P : Sylow p G) : 2 ≤ m := by
  have _ : Finite G := finite_of_natCard_eq_four_mul_prime_pow hcard
  have hP_card : Nat.card ↥(P : Subgroup G) = p ^ m :=
    sylow_natCard_eq (hcard.trans (mul_comm 4 (p ^ m))) (coprime_four_of_odd hp) P
  have hrank := sylow_rank_eq_two_of_fg_of_natCard_eq_four_mul_prime_pow hp hρ hcard P
  have hfrat := P.isPGroup.index_frattini_eq_pow_rank
  rw [hrank] at hfrat
  have hdvd : p ^ 2 ∣ p ^ m := by
    rw [← hfrat, ← hP_card]
    exact ⟨Nat.card ↥(frattini ↥(P : Subgroup G)),
      (frattini ↥(P : Subgroup G)).card_mul_index.symm.trans (mul_comm _ _)⟩
  exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdvd

/-! ### 5. Theorem 1 (`maintheorem`) -/

/-- **Main Structural Theorem** (Theorem 1 of Hou–Feng–Leemans–Qu): Let $m \ge 2$, $p$ an odd
prime, $(G, \{\rho_0, \rho_1, \rho_2\})$ a non-degenerate rank-$3$ string C-group of order $4p^m$
with Schläfli type $\{k_1, k_2\}$, and $P \in \mathrm{Syl}_p(G)$. Then:

1. $P \trianglelefteq G$ and $G \cong P \rtimes \langle \rho_0, \rho_2 \rangle$;
2. up to duality, $p \mid k_1$ and $2p \mid k_2$;
3. $d(P) = 2$.

Note: $2 \le m$ is in fact forced by the remaining hypotheses
(`two_le_of_natCard_eq_four_mul_prime_pow`), so `maintheorem` holds without a separate `2 ≤ m`
assumption. -/
theorem maintheorem {G : Type*} [Group G] {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    {ρ : Fin 3 → G} (hρ : Group.IsNondegenerateStringCGroup ρ) (hcard : Nat.card G = 4 * p ^ m)
    (P : Sylow p G) :
    (P : Subgroup G).Normal ∧
    Nonempty
      ((↥(P : Subgroup G) ⋊[(@MulAut.conjNormal G _ (P : Subgroup G)
        (sylow_normal_of_natCard_eq_four_mul_prime_pow hp hρ.isStringCGroup hcard P)).comp
        (Subgroup.closure ({ρ 0, ρ 2} : Set G)).subtype]
        ↥(Subgroup.closure ({ρ 0, ρ 2} : Set G))) ≃* G) ∧
    ((p ∣ Group.schlafliType ρ 0 ∧ 2 * p ∣ Group.schlafliType ρ 1) ∨
      (p ∣ Group.schlafliType (Group.dualTuple ρ) 0 ∧
        2 * p ∣ Group.schlafliType (Group.dualTuple ρ) 1)) ∧
    (@Group.rank ↥(P : Subgroup G) _ (sylow_fg_of_natCard_eq_four_mul_prime_pow hcard P) = 2) :=
  ⟨sylow_normal_of_natCard_eq_four_mul_prime_pow hp hρ.isStringCGroup hcard P,
    sylow_semidirect_closure_zero_two hp hρ.isStringCGroup hcard P,
    schlafliType_dvd_dualTuple_of_natCard_eq_four_mul_prime_pow hp hρ hcard,
    sylow_rank_eq_two_of_natCard_eq_four_mul_prime_pow hp hρ hcard P⟩

end Papers.arxiv_2407_10388
