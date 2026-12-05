module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, William Cocke, Andrew
   Misseldine, Geetha Venkataraman, "Exponent-Critical Groups", arXiv:2401.07834,
   https://arxiv.org/abs/2401.07834, DOI: https://doi.org/10.1515/jgth-2024-0177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.MinimalNonAbelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2401_07834.Defs

import PaperLib.GroupTheory.Finite.Hall.Solvable

/-!
# Exponent-Critical Groups of Order Divisible by Three Primes

This module formalizes Section 2 of Simon R. Blackburn, William Cocke, Andrew Misseldine, and
Geetha Venkataraman, *Exponent-Critical Groups* (`arXiv:2401.07834`), under standard Lean axioms:

* Theorem A (`card_primeFactors_le_three_of_isExponentCritical`): the order of a non-abelian
  exponent-critical finite group is divisible by at most three distinct primes.
* Theorem 2.1 (`exists_central_cyclic_sylow_and_all_sylow_abelian_of_three_primes`): if a
  non-abelian exponent-critical finite group has order divisible by exactly three distinct primes,
  then it possesses a nontrivial central cyclic Sylow subgroup and all of its Sylow subgroups are
  abelian.
* Theorem B (`isExponentCritical_iff_directProduct_of_three_primes`): a non-abelian finite group
  whose order is divisible by exactly three distinct primes is exponent-critical if and only if it
  is the internal direct product of a cyclic Sylow subgroup and a minimal non-abelian complement
  (together with the explicit direct-product isomorphism corollary
  `exists_mulEquiv_prod_cyclic_sylow_minimalNonAbelian_of_three_primes`).
* Concrete witness (`isExponentCritical_multiplicative_zmod_five_prod_perm_fin_three`): the group
  $C_5 \times S_3$ of order $30 = 2 \cdot 3 \cdot 5$ is non-abelian, has three distinct prime
  divisors, and is exponent-critical.

## Main declarations

* `Papers.arxiv_2401_07834.card_primeFactors_le_three_of_isExponentCritical`
* `Papers.arxiv_2401_07834.exists_central_cyclic_sylow_and_all_sylow_abelian_of_three_primes`
* `Papers.arxiv_2401_07834.isExponentCritical_iff_directProduct_of_three_primes`
* `Papers.arxiv_2401_07834.exists_mulEquiv_prod_cyclic_sylow_minimalNonAbelian_of_three_primes`
* `Papers.arxiv_2401_07834.isExponentCritical_multiplicative_zmod_five_prod_perm_fin_three`

## Source correspondence

* `main.tex` (`arXiv:2401.07834`):
  * Theorem A (`\label{prevthm:4primes}`, lines 60–62; proof lines 141–144):
    `card_primeFactors_le_three_of_isExponentCritical`.
  * Theorem 2.1 (`\label{thm:3primes}`, lines 147–152):
    `exists_central_cyclic_sylow_and_all_sylow_abelian_of_three_primes`.
  * Theorem B (`\label{prevthm:3primes}`, lines 66–68; proof lines 156–160):
    `isExponentCritical_iff_directProduct_of_three_primes`,
    `exists_mulEquiv_prod_cyclic_sylow_minimalNonAbelian_of_three_primes`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2401_07834

open scoped IsMulCommutative Pointwise

/-! ### 1. Private Sylow, Hall, and Direct-Product Helpers -/

section HelpersBasic

variable {G : Type*} [Group G]

/-- Conjugation action on `Sylow p G` matches `MulAut.conj` pointwise action on subgroups. -/
private lemma sylow_smul_coe_eq_conj_smul {p : ℕ} (g : G) (P : Sylow p G) :
    ((g • P : Sylow p G) : Subgroup G) = MulAut.conj g • (P : Subgroup G) := by
  ext x
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h⟩⟩

/-- `MulAut.conj g • H` is isomorphic to `H`. -/
private noncomputable def conjSmulMulEquiv (g : G) (H : Subgroup G) :
    H ≃* ↥(MulAut.conj g • H) :=
  (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).trans
    (MulEquiv.subgroupCongr rfl)

/-- Commutativity of a subgroup is preserved under conjugation. -/
private lemma isMulCommutative_conj_smul_iff (g : G) (H : Subgroup G) :
    IsMulCommutative ↥(MulAut.conj g • H) ↔ IsMulCommutative H := by
  let e := conjSmulMulEquiv g H
  exact ⟨fun _ ↦ ⟨⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩,
    fun _ ↦ ⟨⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, mul_comm']⟩⟩⟩

/-- Every subgroup of an abelian subgroup is abelian. -/
private lemma isMulCommutative_of_le {H K : Subgroup G} (hHK : H ≤ K) [IsMulCommutative K] :
    IsMulCommutative H :=
  ⟨⟨fun x y ↦ Subtype.ext (by
    have h := congrArg (Subtype.val : K → G)
      (mul_comm' (⟨(x : G), hHK x.2⟩ : K) (⟨(y : G), hHK y.2⟩ : K))
    simpa only [Subgroup.coe_mul] using h)⟩⟩

/-- Every Sylow $p$-subgroup is a $\pi$-group whenever $p \in \pi$. -/
private lemma isPiGroup_sylow {π : Set ℕ} {p : ℕ} [Fact p.Prime] (hpπ : p ∈ π) (P : Sylow p G) :
    IsPiGroup π (P : Subgroup G) :=
  ((isPiGroup_singleton_iff_isPGroup (p := p)).mpr P.isPGroup).mono
    (Set.singleton_subset_iff.mpr hpπ)

/-- A subgroup contained in `Subgroup.center G` is normal. -/
private lemma normal_of_le_center {N : Subgroup G} (hN : N ≤ Subgroup.center G) : N.Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_center_iff.mp (hN hn) g, mul_inv_cancel_right]
    exact hn

/-- Multiplication `(a, b) ↦ a * b` on disjoint subgroups `A × B → G` is injective. -/
private lemma mul_injective_of_disjoint {A B : Subgroup G} (hdisj : Disjoint A B) :
    Function.Injective (fun p : A × B ↦ (p.1 : G) * (p.2 : G)) := by
  rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
  dsimp only at heq
  have hmul : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, heq, inv_mul_cancel_left]
  have hmem : a₂⁻¹ * a₁ ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem ha₂) ha₁, hmul ▸ B.mul_mem hb₂ (B.inv_mem hb₁)⟩
  rw [disjoint_iff.mp hdisj, Subgroup.mem_bot] at hmem
  have ha : a₁ = a₂ := (inv_mul_eq_one.mp hmem).symm
  have hb : b₁ = b₂ := (mul_inv_eq_one.mp (hmul.symm.trans hmem)).symm
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

/-- A normal subgroup `N` and subgroup `K` with `Disjoint N K` and `N ⊔ K = ⊤` are complements. -/
private lemma isComplement'_of_normal_disjoint_sup_eq_top {N K : Subgroup G} [N.Normal]
    (hdisj : Disjoint N K) (hsup : N ⊔ K = ⊤) : N.IsComplement' K := by
  rw [Subgroup.IsComplement', Subgroup.isComplement_iff_existsUnique]
  intro g
  have hmul : g ∈ (N : Set G) * (K : Set G) := by
    rw [← Subgroup.normal_mul N K, hsup]
    exact Subgroup.mem_top g
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hmul
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, fun p hp ↦
    mul_injective_of_disjoint hdisj (hp.trans hab.symm)⟩

/-- Internal direct-product isomorphism `A × B ≃* G` for normal complementary subgroups. -/
private noncomputable def mulEquivProdOfNormalIsComplement {A B : Subgroup G} [hA : A.Normal]
    [hB : B.Normal] (hcompl : A.IsComplement' B) : A × B ≃* G := by
  have hdisj : A ⊓ B = ⊥ := disjoint_iff.mp hcompl.disjoint
  have hcomm : ∀ (a : A) (b : B), (a : G) * (b : G) = (b : G) * (a : G) := by
    intro a b
    have hmemA : (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ A := by
      have h1 : (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ A := hA.conj_mem _ (A.inv_mem a.2) (b : G)
      simpa only [mul_assoc] using A.mul_mem a.2 h1
    have hmemB : (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ B :=
      B.mul_mem (hB.conj_mem _ b.2 (a : G)) (B.inv_mem b.2)
    have h1 : (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hdisj ▸ ⟨hmemA, hmemB⟩)
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
  let f : A × B →* G :=
    { toFun := fun x ↦ (x.1 : G) * (x.2 : G)
      map_one' := mul_one 1
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        change (a₁ : G) * (a₂ : G) * ((b₁ : G) * (b₂ : G)) =
          (a₁ : G) * (b₁ : G) * ((a₂ : G) * (b₂ : G))
        rw [mul_assoc (a₁ : G), ← mul_assoc (a₂ : G), hcomm a₂ b₁, mul_assoc, mul_assoc] }
  exact MulEquiv.ofBijective f hcompl

private lemma mulEquivProdOfNormalIsComplement_apply {A B : Subgroup G} [A.Normal] [B.Normal]
    (hcompl : A.IsComplement' B) (x : A × B) :
    mulEquivProdOfNormalIsComplement hcompl x = (x.1 : G) * (x.2 : G) := rfl

end HelpersBasic

section HelpersFinite

variable {G : Type*} [Group G] [Finite G]

/-- A subgroup containing a Sylow $p$-subgroup for every prime $p \mid |G|$ equals $\top$. -/
private lemma eq_top_of_forall_prime_exists_sylow_le {K : Subgroup G}
    (hK : ∀ (p : ℕ), p.Prime → p ∣ Nat.card G →
      ∃ (_ : Fact p.Prime) (P : Sylow p G), (P : Subgroup G) ≤ K) :
    K = ⊤ := by
  have hcard_dvd : Nat.card G ∣ Nat.card K := by
    rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
    intro p
    by_cases hp : p.Prime
    · by_cases hpdvd : p ∣ Nat.card G
      · obtain ⟨_, P, hPK⟩ := hK p hp hpdvd
        have hP_dvd : Nat.card P ∣ Nat.card K := Subgroup.card_dvd_of_le hPK
        rw [P.card_eq_multiplicity] at hP_dvd
        exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hP_dvd
      · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  exact Subgroup.eq_top_of_card_eq K
    (Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card K) hcard_dvd)

/-- In a solvable finite group, a Hall $\pi$-subgroup contains a Sylow $p$-subgroup for every
prime $p \in \pi$. -/
private lemma exists_sylow_le_of_isHallPiSubgroup [Group.IsSolvable G] {π : Set ℕ}
    {H : Subgroup G} (hH : H.IsHallPiSubgroup π) {p : ℕ} [Fact p.Prime] (hpπ : p ∈ π) :
    ∃ P : Sylow p G, (P : Subgroup G) ≤ H := by
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨g, hg⟩ := hH.exists_conj_le_of_isPiGroup (isPiGroup_sylow hpπ P₀)
  exact ⟨g • P₀, by rwa [sylow_smul_coe_eq_conj_smul]⟩

/-- A Hall $\pi$-subgroup is proper whenever some prime dividing $|G|$ does not lie in $\pi$. -/
private lemma lt_top_of_isHallPiSubgroup_of_exists_prime_not_mem {π : Set ℕ} {H : Subgroup G}
    (hH : H.IsHallPiSubgroup π) {t : ℕ} (ht : t.Prime) (htdvd : t ∣ Nat.card G) (htπ : t ∉ π) :
    H < ⊤ := by
  refine lt_of_le_of_ne le_top fun htop ↦ htπ ?_
  have htdvdH : t ∣ Nat.card H := by rwa [htop, Subgroup.card_top]
  exact isPiGroup_iff_prime_dvd_card.mp hH.isPiGroup t ht htdvdH

/-- In a solvable finite group, if every Hall `{s, r}`-subgroup is abelian, then any Sylow
`r`-subgroup centralizes some Sylow `s`-subgroup. -/
private lemma exists_sylow_le_centralizer_of_hall_comm [Group.IsSolvable G] {s r : ℕ}
    [Fact s.Prime] [Fact r.Prime] (R : Sylow r G)
    (hHall : ∀ H : Subgroup G, H.IsHallPiSubgroup ({s, r} : Set ℕ) → IsMulCommutative H) :
    ∃ S : Sylow s G, (S : Subgroup G) ≤ Subgroup.centralizer (R : Set G) := by
  obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) ({s, r} : Set ℕ)
  obtain ⟨g, hg⟩ := hH.exists_conj_le_of_isPiGroup
    (isPiGroup_sylow (π := ({s, r} : Set ℕ)) (Or.inr rfl) R)
  let H' : Subgroup G := MulAut.conj g⁻¹ • H
  have hH' : H'.IsHallPiSubgroup ({s, r} : Set ℕ) := hH.conj_smul g⁻¹
  have := hHall H' hH'
  have hRH' : (R : Subgroup G) ≤ H' := fun x hxR ↦
    ⟨MulAut.conj g x, hg ⟨x, hxR, rfl⟩, by
      change g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x
      group⟩
  obtain ⟨S, hSH'⟩ := exists_sylow_le_of_isHallPiSubgroup hH' (p := s) (Or.inl rfl)
  refine ⟨S, fun y hyS ↦ Subgroup.mem_centralizer_iff.mpr fun x hxR ↦ ?_⟩
  have hcomm := congrArg (Subtype.val : H' → G)
    (mul_comm' (⟨x, hRH' hxR⟩ : H') (⟨y, hSH' hyS⟩ : H'))
  simpa only [Subgroup.coe_mul] using hcomm

/-- In a non-abelian finite solvable group, there exist primes $p, q \mid |G|$ and a non-abelian
Hall $\{p, q\}$-subgroup (where $q$ may equal $p$). -/
private lemma exists_nonabelian_hall_pair [Group.IsSolvable G] (hnc : ¬ IsMulCommutative G) :
    ∃ (p q : ℕ), p.Prime ∧ q.Prime ∧ p ∣ Nat.card G ∧ q ∣ Nat.card G ∧
      ∃ H : Subgroup G, H.IsHallPiSubgroup ({p, q} : Set ℕ) ∧ ¬ IsMulCommutative H := by
  have hexP : ∃ (p : ℕ), p.Prime ∧ p ∣ Nat.card G ∧
      ∃ (_ : Fact p.Prime) (P : Sylow p G), ¬ ((P : Subgroup G) ≤ Subgroup.center G) := by
    by_contra hall
    push Not at hall
    have hcenter : Subgroup.center G = ⊤ := by
      refine eq_top_of_forall_prime_exists_sylow_le fun p hp hpdvd ↦ ?_
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
      exact ⟨inferInstance, P, hall p hp hpdvd inferInstance P⟩
    exact hnc ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (hcenter ▸ Subgroup.mem_top y) x⟩⟩
  obtain ⟨p, hp, hpdvd, _, P, hPnotZ⟩ := hexP
  have hC_ne : Subgroup.centralizer (P : Set G) ≠ ⊤ := by
    intro htop
    refine hPnotZ fun x hxP ↦ Subgroup.mem_center_iff.mpr fun g ↦ ?_
    have hg : g ∈ Subgroup.centralizer (P : Set G) := htop ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_iff.mp hg x hxP).symm
  have hexq : ∃ (q : ℕ), q.Prime ∧ q ∣ Nat.card G ∧
      ∀ (_ : Fact q.Prime) (Q : Sylow q G),
        ¬ ((Q : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) := by
    by_contra hall
    push Not at hall
    refine hC_ne (eq_top_of_forall_prime_exists_sylow_le fun q hq hqdvd ↦ ?_)
    obtain ⟨hq_fact, Q, hQ⟩ := hall q hq hqdvd
    exact ⟨hq_fact, Q, hQ⟩
  obtain ⟨q, hq, hqdvd, hnoQ⟩ := hexq
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) ({p, q} : Set ℕ)
  refine ⟨p, q, hp, hq, hpdvd, hqdvd, H, hH, fun hHcomm ↦ ?_⟩
  have hHall_comm : ∀ K : Subgroup G, K.IsHallPiSubgroup ({q, p} : Set ℕ) → IsMulCommutative K := by
    intro K hK
    have hK' : K.IsHallPiSubgroup ({p, q} : Set ℕ) := by
      simpa only [Set.pair_comm] using hK
    obtain ⟨g, rfl⟩ := hH.exists_conj_eq hK'
    exact (isMulCommutative_conj_smul_iff g H).mpr hHcomm
  obtain ⟨Q, hQ⟩ := exists_sylow_le_centralizer_of_hall_comm (s := q) P hHall_comm
  exact hnoQ inferInstance Q hQ

/-- If `A` and `B` are disjoint subgroups of a finite group, `Nat.card A * Nat.card B ≤ Nat.card G`.
-/
private lemma card_mul_le_card_of_disjoint {A B : Subgroup G} (hdisj : Disjoint A B) :
    Nat.card A * Nat.card B ≤ Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (mul_injective_of_disjoint hdisj)

/-- If `N` is normal in a finite group, `Nat.card (N ⊔ K) ≤ Nat.card N * Nat.card K`. -/
private lemma card_sup_le_card_mul_of_normal {N K : Subgroup G} [N.Normal] :
    Nat.card (N ⊔ K : Subgroup G) ≤ Nat.card N * Nat.card K := by
  let f : N × K → ↥(N ⊔ K : Subgroup G) :=
    fun p ↦ ⟨(p.1 : G) * (p.2 : G),
      (N ⊔ K).mul_mem (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    have hmul : g ∈ (N : Set G) * (K : Set G) := by
      rw [← Subgroup.normal_mul N K]
      exact hg
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hmul
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_surjective f hsurj

/-- Strictly smaller subgroups of a finite group have strictly smaller cardinality. -/
private lemma card_lt_card_of_lt {A B : Subgroup G} (hAB : A < B) :
    Nat.card A < Nat.card B := by
  have hle : Nat.card A ≤ Nat.card B := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hAB.le)
  refine lt_of_le_of_ne hle fun heq ↦ hAB.ne ?_
  have htop : A.subgroupOf B = ⊤ := Subgroup.eq_top_of_card_eq (A.subgroupOf B) (by
    have e : A.subgroupOf B ≃* A :=
      (Subgroup.equivMapOfInjective (A.subgroupOf B) B.subtype B.subtype_injective).trans
        (MulEquiv.subgroupCongr (by rw [Subgroup.map_subgroupOf_eq_of_le hAB.le]))
    rw [Nat.card_congr e.toEquiv, heq])
  exact le_antisymm hAB.le fun x hxB ↦ by
    have : (⟨x, hxB⟩ : B) ∈ A.subgroupOf B := htop ▸ Subgroup.mem_top _
    exact this

/-- If `G` is solvable and `H₀` is a non-abelian `π₀`-subgroup, then for any prime `r` such that
some prime `t ∣ |G|` lies outside `insert r π₀`, a Hall `insert r π₀`-subgroup is an `r`-witness
for `G`. -/
private lemma exists_pWitness_of_nonabelian_isPiGroup [Group.IsSolvable G] {π₀ : Set ℕ}
    {H₀ : Subgroup G} (hH₀_pi : IsPiGroup π₀ H₀) (hH₀_nc : ¬ IsMulCommutative H₀)
    {r t : ℕ} [Fact r.Prime] (ht : t.Prime) (htdvd : t ∣ Nat.card G)
    (ht_not : t ∉ insert r π₀) :
    ∃ H : Subgroup G, IsPWitness G r H := by
  obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) (insert r π₀)
  have hH_lt : H < ⊤ := lt_top_of_isHallPiSubgroup_of_exists_prime_not_mem hH ht htdvd ht_not
  obtain ⟨g, hg⟩ := hH.exists_conj_le_of_isPiGroup (hH₀_pi.mono (Set.subset_insert r π₀))
  have hH_nc : ¬ IsMulCommutative H := fun _ ↦
    hH₀_nc ((isMulCommutative_conj_smul_iff g H₀).mp (isMulCommutative_of_le hg))
  obtain ⟨R, hRH⟩ := exists_sylow_le_of_isHallPiSubgroup hH (Set.mem_insert r π₀)
  exact ⟨H, isPWitness_of_sylow_le R hH_nc hH_lt hRH⟩

/-- In a solvable group, if `s ∈ π` and some Hall `π`-subgroup is abelian, then every Sylow
`s`-subgroup is abelian. -/
private lemma isMulCommutative_sylow_of_hall [Group.IsSolvable G] {π : Set ℕ} {s : ℕ}
    [Fact s.Prime] (hsπ : s ∈ π) (S : Sylow s G)
    (hHall : ∀ H : Subgroup G, H.IsHallPiSubgroup π → IsMulCommutative H) :
    IsMulCommutative S := by
  obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) π
  have := hHall H hH
  obtain ⟨g, hg⟩ := hH.exists_conj_le_of_isPiGroup (isPiGroup_sylow hsπ S)
  exact (isMulCommutative_conj_smul_iff g (S : Subgroup G)).mp (isMulCommutative_of_le hg)

end HelpersFinite

/-! ### 2. Theorem A: At Most Three Distinct Prime Divisors -/

/-- **Theorem A**: The order of a non-abelian finite exponent-critical
group is divisible by at most three distinct primes. -/
theorem card_primeFactors_le_three_of_isExponentCritical {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (hG : IsExponentCritical G) :
    (Nat.card G).primeFactors.card ≤ 3 := by
  have : Group.IsSolvable G := isSolvable_of_isExponentCritical hG
  by_contra hgt
  obtain ⟨p, q, _, _, _, _, Hpq, hHpq, hHpq_nc⟩ := exists_nonabelian_hall_pair hnc
  obtain ⟨r, hr, _, hno_r⟩ := isExponentCritical_iff_exists_prime_no_pWitness.mp hG
  have : Fact r.Prime := ⟨hr⟩
  have hcard_lt : ({r, p, q} : Finset ℕ).card < (Nat.card G).primeFactors.card := by
    have hle3 : ({r, p, q} : Finset ℕ).card ≤ 3 :=
      (Finset.card_insert_le r {p, q}).trans (by
        have := (Finset.card_insert_le p {q}).trans (by simp : ({q} : Finset ℕ).card + 1 ≤ 2)
        omega)
    omega
  obtain ⟨t, ht_pf, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have ht_not_set : t ∉ insert r ({p, q} : Set ℕ) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using ht_not
  exact hno_r (exists_pWitness_of_nonabelian_isPiGroup hHpq.isPiGroup hHpq_nc
    (Nat.prime_of_mem_primeFactors ht_pf) (Nat.dvd_of_mem_primeFactors ht_pf) ht_not_set)

/-! ### 3. Theorem 2.1: Central Cyclic Sylow Subgroup and Abelian Sylow Subgroups -/

/-- **Theorem 2.1**: If `G` is a non-abelian finite exponent-critical group
whose order is divisible by exactly three distinct primes, then `G` has a nontrivial central cyclic
Sylow subgroup and every Sylow subgroup of `G` is abelian. -/
theorem exists_central_cyclic_sylow_and_all_sylow_abelian_of_three_primes {G : Type*} [Group G]
    [Finite G] (hnc : ¬ IsMulCommutative G) (hG : IsExponentCritical G)
    (h3 : (Nat.card G).primeFactors.card = 3) :
    (∃ (r : ℕ) (_ : Fact r.Prime) (R : Sylow r G),
        Nontrivial R ∧ (R : Subgroup G) ≤ Subgroup.center G ∧ IsCyclic R) ∧
      ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q G), IsMulCommutative Q := by
  have : Group.IsSolvable G := isSolvable_of_isExponentCritical hG
  obtain ⟨p, q, hp, hq, hpdvd, hqdvd, Hpq, hHpq, hHpq_nc⟩ := exists_nonabelian_hall_pair hnc
  obtain ⟨r_no, hr_no, hr_no_dvd, hno_witness⟩ :=
    isExponentCritical_iff_exists_prime_no_pWitness.mp hG
  -- First rule out `p = q`: otherwise a Hall `{r_no, p}`-subgroup is an `r_no`-witness.
  have hpq_ne : p ≠ q := by
    rintro rfl
    have : Fact r_no.Prime := ⟨hr_no⟩
    have hcard_lt : ({r_no, p} : Finset ℕ).card < (Nat.card G).primeFactors.card := by
      have hle2 : ({r_no, p} : Finset ℕ).card ≤ 2 :=
        (Finset.card_insert_le r_no {p}).trans (by simp)
      omega
    obtain ⟨t, ht_pf, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have ht_not_set : t ∉ insert r_no ({p, p} : Set ℕ) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, or_self] using ht_not
    exact hno_witness (exists_pWitness_of_nonabelian_isPiGroup hHpq.isPiGroup hHpq_nc
      (Nat.prime_of_mem_primeFactors ht_pf) (Nat.dvd_of_mem_primeFactors ht_pf) ht_not_set)
  -- Identify the third prime `r` with `(Nat.card G).primeFactors = {p, q, r}`.
  have hp_pf : p ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdvd, Nat.card_pos.ne'⟩
  have hq_pf : q ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqdvd, Nat.card_pos.ne'⟩
  have hpair_card : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair hpq_ne
  obtain ⟨r, hr_pf, hr_not_pq⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (by omega : ({p, q} : Finset ℕ).card <
      (Nat.card G).primeFactors.card)
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
  have hrdvd : r ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hr_pf
  have hrp : r ≠ p := fun h ↦ hr_not_pq (by simp [h])
  have hrq : r ≠ q := fun h ↦ hr_not_pq (by simp [h])
  have hpf_eq : (Nat.card G).primeFactors = {p, q, r} := by
    have hsub : ({p, q, r} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hp_pf
      · exact hq_pf
      · exact hr_pf
    have hcard3 : ({p, q, r} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpq_ne, hrp.symm]),
        Finset.card_insert_of_notMem (by simp [hrq.symm]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Since `Hpq` is both a `p`- and a `q`-witness, `G` has no `r`-witness (`r_no = r`).
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hHpq_lt : Hpq < ⊤ :=
    lt_top_of_isHallPiSubgroup_of_exists_prime_not_mem hHpq hr hrdvd (by simp [hrp, hrq])
  obtain ⟨P₀, hP₀_le⟩ := exists_sylow_le_of_isHallPiSubgroup hHpq (p := p) (Or.inl rfl)
  obtain ⟨Q₀, hQ₀_le⟩ := exists_sylow_le_of_isHallPiSubgroup hHpq (p := q) (Or.inr rfl)
  have hno_r : ¬ ∃ H : Subgroup G, IsPWitness G r H := by
    have hr_eq : r_no = r := by
      have hmem : r_no ∈ ({p, q, r} : Finset ℕ) :=
        hpf_eq ▸ Nat.mem_primeFactors.mpr ⟨hr_no, hr_no_dvd, Nat.card_pos.ne'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact False.elim (hno_witness ⟨Hpq, isPWitness_of_sylow_le P₀ hHpq_nc hHpq_lt hP₀_le⟩)
      · exact False.elim (hno_witness ⟨Hpq, isPWitness_of_sylow_le Q₀ hHpq_nc hHpq_lt hQ₀_le⟩)
      · rfl
    exact hr_eq ▸ hno_witness
  -- Every Hall `{p, r}`- and `{q, r}`-subgroup is proper and contains a Sylow `r`, hence abelian.
  have hHall_pr_comm : ∀ Hpr : Subgroup G, Hpr.IsHallPiSubgroup ({p, r} : Set ℕ) →
      IsMulCommutative Hpr := by
    intro Hpr hHpr
    have hlt : Hpr < ⊤ :=
      lt_top_of_isHallPiSubgroup_of_exists_prime_not_mem hHpr hq hqdvd
        (by simp [hpq_ne.symm, hrq.symm])
    obtain ⟨R₁, hR₁⟩ := exists_sylow_le_of_isHallPiSubgroup hHpr (p := r) (Or.inr rfl)
    exact isMulCommutative_of_no_pWitness_of_sylow_le hno_r R₁ hlt hR₁
  have hHall_qr_comm : ∀ Hqr : Subgroup G, Hqr.IsHallPiSubgroup ({q, r} : Set ℕ) →
      IsMulCommutative Hqr := by
    intro Hqr hHqr
    have hlt : Hqr < ⊤ :=
      lt_top_of_isHallPiSubgroup_of_exists_prime_not_mem hHqr hp hpdvd
        (by simp [hpq_ne, hrp.symm])
    obtain ⟨R₁, hR₁⟩ := exists_sylow_le_of_isHallPiSubgroup hHqr (p := r) (Or.inr rfl)
    exact isMulCommutative_of_no_pWitness_of_sylow_le hno_r R₁ hlt hR₁
  -- All Sylow subgroups of `G` are abelian.
  have hall_sylow_comm : ∀ (s : ℕ) [Fact s.Prime] (S : Sylow s G), IsMulCommutative S := by
    intro s hs_fact S
    have hs : s.Prime := hs_fact.out
    by_cases hsdvd : s ∣ Nat.card G
    · have hs_mem : s ∈ ({p, q, r} : Finset ℕ) :=
        hpf_eq ▸ Nat.mem_primeFactors.mpr ⟨hs, hsdvd, Nat.card_pos.ne'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with hsp | hsq | hsr
      · subst s; exact isMulCommutative_sylow_of_hall (Or.inl rfl) S hHall_pr_comm
      · subst s; exact isMulCommutative_sylow_of_hall (Or.inl rfl) S hHall_qr_comm
      · subst s; exact isMulCommutative_sylow_of_hall (Or.inr rfl) S hHall_pr_comm
    · have hcard1 : Nat.card S = 1 := by
        rw [S.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hsdvd, pow_zero]
      have : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp hcard1.le
      infer_instance
  -- Choose a Sylow `r`-subgroup `R`: it is nontrivial, central, and cyclic.
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow r G))
  have hR_nt : Nontrivial R := by
    rw [← Finite.one_lt_card_iff_nontrivial, R.card_eq_multiplicity]
    have hfac_pos : 1 ≤ (Nat.card G).factorization r :=
      (hr.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hrdvd
    exact lt_of_lt_of_le hr.one_lt (Nat.le_self_pow (by omega) r)
  have hR_center : (R : Subgroup G) ≤ Subgroup.center G := by
    have hC_top : Subgroup.centralizer (R : Set G) = ⊤ := by
      refine eq_top_of_forall_prime_exists_sylow_le fun s hs hsdvd ↦ ?_
      have : Fact s.Prime := ⟨hs⟩
      have hs_mem : s ∈ ({p, q, r} : Finset ℕ) :=
        hpf_eq ▸ Nat.mem_primeFactors.mpr ⟨hs, hsdvd, Nat.card_pos.ne'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with hsp | hsq | hsr
      · subst s
        obtain ⟨P, hP⟩ := exists_sylow_le_centralizer_of_hall_comm (s := p) R hHall_pr_comm
        exact ⟨inferInstance, P, hP⟩
      · subst s
        obtain ⟨Q, hQ⟩ := exists_sylow_le_centralizer_of_hall_comm (s := q) R hHall_qr_comm
        exact ⟨inferInstance, Q, hQ⟩
      · subst s
        have := hall_sylow_comm r R
        refine ⟨inferInstance, R, fun y hyR ↦ Subgroup.mem_centralizer_iff.mpr fun x hxR ↦ ?_⟩
        exact congrArg (Subtype.val : R → G) (mul_comm' (⟨x, hxR⟩ : R) (⟨y, hyR⟩ : R))
    intro x hxR
    refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
    have hg : g ∈ Subgroup.centralizer (R : Set G) := hC_top ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_iff.mp hg x hxR).symm
  have hR_cyc : IsCyclic R := by
    by_contra hnotcyc
    obtain ⟨x, hx_ord⟩ := exists_orderOf_eq_exponent_of_isPGroup hr (P := R) R.isPGroup
    let X : Subgroup G := Subgroup.zpowers (x : G)
    have hXR : X ≤ (R : Subgroup G) := Subgroup.zpowers_le.mpr x.2
    have hXR_lt : X < (R : Subgroup G) := by
      refine lt_of_le_of_ne hXR fun heq ↦ hnotcyc ⟨x, fun y ↦ ?_⟩
      have hyX : (y : G) ∈ X := by rw [heq]; exact y.2
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyX
      exact ⟨k, Subtype.ext (by simpa only [Subgroup.coe_zpow] using hk)⟩
    have : X.Normal := normal_of_le_center (hXR.trans hR_center)
    let K : Subgroup G := X ⊔ Hpq
    have hK_nc : ¬ IsMulCommutative K := fun _ ↦
      hHpq_nc (isMulCommutative_of_le (le_sup_right : Hpq ≤ K))
    have hdisj_RH : Disjoint (R : Subgroup G) Hpq :=
      IsPiGroup.disjoint_of_disjoint
        (Set.disjoint_singleton_left.mpr (by simp [hrp, hrq]))
        (isPiGroup_sylow (π := ({r} : Set ℕ)) rfl R)
        hHpq.isPiGroup
    have hK_lt : K < ⊤ := by
      have hcard_lt : Nat.card K < Nat.card G :=
        calc Nat.card K
            ≤ Nat.card X * Nat.card Hpq := card_sup_le_card_mul_of_normal
          _ < Nat.card R * Nat.card Hpq :=
              Nat.mul_lt_mul_of_pos_right (card_lt_card_of_lt hXR_lt) Nat.card_pos
          _ ≤ Nat.card G := card_mul_le_card_of_disjoint hdisj_RH
      exact lt_of_le_of_ne le_top fun htop ↦ hcard_lt.ne (by rw [htop, Subgroup.card_top])
    have hx_dvd : ordProj[r] (Monoid.exponent G) ∣ orderOf (x : G) := by
      rw [Subgroup.orderOf_coe x, hx_ord]
      exact ordProj_exponent_dvd_exponent_sylow R
    exact hno_r ⟨K, isPWitness_of_exists_ordProj_dvd_orderOf hK_nc hK_lt
      ⟨(x : G), Subgroup.mem_sup_left (Subgroup.mem_zpowers (x : G)), hx_dvd⟩⟩
  exact ⟨⟨r, inferInstance, R, hR_nt, hR_center, hR_cyc⟩, hall_sylow_comm⟩

/-! ### 4. Theorem B: Classification of Exponent-Critical Groups of Order Divisible by 3 Primes -/

/-- **Theorem B**: A non-abelian finite group `G` whose order is
divisible by exactly three distinct primes is exponent-critical if and only if `G` is the internal
direct product of a cyclic Sylow subgroup and a minimal non-abelian normal complement. -/
theorem isExponentCritical_iff_directProduct_of_three_primes {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) (h3 : (Nat.card G).primeFactors.card = 3) :
    IsExponentCritical G ↔
      ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G) (H : Subgroup G),
        (P : Subgroup G).Normal ∧ H.Normal ∧ (P : Subgroup G).IsComplement' H ∧
          IsCyclic P ∧ Group.IsMinimalNonAbelian H := by
  constructor
  · intro hG
    have : Group.IsSolvable G := isSolvable_of_isExponentCritical hG
    obtain ⟨⟨p, hp_fact, P, hP_nt, hP_center, hP_cyc⟩, _⟩ :=
      exists_central_cyclic_sylow_and_all_sylow_abelian_of_three_primes hnc hG h3
    have hp : p.Prime := hp_fact.out
    have hP_norm : (P : Subgroup G).Normal := normal_of_le_center hP_center
    obtain ⟨H, hH⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) ({p}ᶜ : Set ℕ)
    have hdisj : Disjoint (P : Subgroup G) H :=
      IsPiGroup.disjoint_of_disjoint disjoint_compl_right
        (isPiGroup_sylow (π := ({p} : Set ℕ)) rfl P) hH.isPiGroup
    have hcard_prod : Nat.card P * Nat.card H = Nat.card G := by
      classical
      have hfac_H := Subgroup.isHallPiSubgroup_iff_factorization.mp hH
      refine Nat.eq_of_factorization_eq (Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
        Nat.card_pos.ne' fun s ↦ ?_
      rw [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply,
        P.card_eq_multiplicity]
      by_cases hs : s.Prime
      · rw [hfac_H s hs]
        by_cases hsp : s = p
        · subst hsp
          simp [hp.factorization_pow]
        · simp [hp.factorization_pow, hsp]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hs]
    have hsup : (P : Subgroup G) ⊔ H = ⊤ := by
      have hle : Nat.card G ≤ Nat.card ((P : Subgroup G) ⊔ H : Subgroup G) := by
        let f : P × H → ↥((P : Subgroup G) ⊔ H : Subgroup G) :=
          fun x ↦ ⟨(x.1 : G) * (x.2 : G),
            ((P : Subgroup G) ⊔ H).mul_mem
              (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)⟩
        have hinj : Function.Injective f := fun x y hxy ↦
          mul_injective_of_disjoint hdisj (congrArg Subtype.val hxy)
        rw [← hcard_prod, ← Nat.card_prod]
        exact Nat.card_le_card_of_injective f hinj
      exact Subgroup.eq_top_of_card_eq _
        (le_antisymm (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)) hle)
    have hcompl : (P : Subgroup G).IsComplement' H :=
      isComplement'_of_normal_disjoint_sup_eq_top hdisj hsup
    have hH_norm : H.Normal := ⟨fun h hh g ↦ by
      have hg : g ∈ ((P : Subgroup G) : Set G) * (H : Set G) := by
        rw [← Subgroup.normal_mul (P : Subgroup G) H, hsup]
        exact Subgroup.mem_top g
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
      have ha_comm : a * (b * h * b⁻¹) = (b * h * b⁻¹) * a :=
        (Subgroup.mem_center_iff.mp (hP_center ha) (b * h * b⁻¹)).symm
      have heq : a * b * h * (a * b)⁻¹ = b * h * b⁻¹ := by
        calc a * b * h * (a * b)⁻¹
            = a * (b * h * b⁻¹) * a⁻¹ := by group
          _ = (b * h * b⁻¹) * a * a⁻¹ := by rw [ha_comm]
          _ = b * h * b⁻¹ := mul_inv_cancel_right _ _
      rw [heq]
      exact H.mul_mem (H.mul_mem hb hh) (H.inv_mem hb)⟩
    let e : P × H ≃* G := mulEquivProdOfNormalIsComplement hcompl
    have hH_nc : ¬ IsMulCommutative H := fun _ ↦ by
      have : IsMulCommutative P := inferInstance
      have : IsMulCommutative (P × H) :=
        ⟨⟨fun x y ↦ Prod.ext (mul_comm' x.1 y.1) (mul_comm' x.2 y.2)⟩⟩
      exact hnc ⟨⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := e.surjective x
        obtain ⟨b, rfl⟩ := e.surjective y
        rw [← map_mul, ← map_mul, mul_comm']⟩⟩
    have hH_lt : H < ⊤ := by
      refine lt_of_le_of_ne le_top fun htop ↦ ?_
      have hPbot : (P : Subgroup G) = ⊥ := by
        have hinf : (P : Subgroup G) ⊓ H = ⊥ := disjoint_iff.mp hdisj
        rwa [htop, inf_top_eq] at hinf
      obtain ⟨x, hx⟩ := exists_ne (1 : P)
      exact hx (Subtype.ext (Subgroup.mem_bot.mp (hPbot ▸ x.2)))
    have hH_min : Group.IsMinimalNonAbelian H := by
      rw [Group.isMinimalNonAbelian_iff]
      refine ⟨hH_nc, fun K hKlt ↦ ?_⟩
      by_contra hKnc
      let K' : Subgroup G := K.map H.subtype
      have hK'_le : K' ≤ H := Subgroup.map_subtype_le K
      have hK'_lt : K' < H := by
        refine lt_of_le_of_ne hK'_le fun heq ↦ hKlt.ne (eq_top_iff.mpr fun x _ ↦ ?_)
        have hxK' : (x : G) ∈ K' := by rw [heq]; exact x.2
        obtain ⟨y, hyK, hyx⟩ := Subgroup.mem_map.mp hxK'
        have hy : y = x := Subtype.ext hyx
        exact hy ▸ hyK
      let eK : K ≃* K' := Subgroup.equivMapOfInjective K H.subtype H.subtype_injective
      have hK'_nc : ¬ IsMulCommutative K' := fun _ ↦
        hKnc ⟨⟨fun x y ↦ eK.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
      let PK : Subgroup G := (P : Subgroup G) ⊔ K'
      have hPK_nc : ¬ IsMulCommutative PK := fun _ ↦
        hK'_nc (isMulCommutative_of_le (le_sup_right : K' ≤ PK))
      have hPK_lt : PK < ⊤ := by
        have hcard_lt : Nat.card PK < Nat.card G :=
          calc Nat.card PK
              ≤ Nat.card P * Nat.card K' := card_sup_le_card_mul_of_normal
            _ < Nat.card P * Nat.card H :=
                Nat.mul_lt_mul_of_pos_left (card_lt_card_of_lt hK'_lt) Nat.card_pos
            _ = Nat.card G := hcard_prod
        exact lt_of_le_of_ne le_top fun htop ↦ hcard_lt.ne (by rw [htop, Subgroup.card_top])
      -- Now `exp(G) ∣ lcm(exp(PK), exp(H)) ∣ properNonAbelianExpLcm G`, contradiction.
      have hPK_dvd : Monoid.exponent PK ∣ properNonAbelianExpLcm G :=
        exponent_dvd_properNonAbelianExpLcm hPK_lt hPK_nc
      have hH_dvd : Monoid.exponent H ∣ properNonAbelianExpLcm G :=
        exponent_dvd_properNonAbelianExpLcm hH_lt hH_nc
      have hP_dvd : Monoid.exponent (P : Subgroup G) ∣ Monoid.exponent PK := by
        refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext ?_
        have hpow := congrArg Subtype.val
          (Monoid.pow_exponent_eq_one (⟨(x : G), Subgroup.mem_sup_left x.2⟩ : PK))
        simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hpow
      have hexp_dvd : Monoid.exponent G ∣ properNonAbelianExpLcm G := by
        refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ ?_
        obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective g
        rw [mulEquivProdOfNormalIsComplement_apply]
        have hcomm_ab : Commute (a : G) (b : G) :=
          (Subgroup.mem_center_iff.mp (hP_center a.2) (b : G)).symm
        rw [hcomm_ab.mul_pow]
        have ha_pow : (a : G) ^ properNonAbelianExpLcm G = 1 := by
          have hdvd := (Monoid.order_dvd_exponent a).trans (hP_dvd.trans hPK_dvd)
          have hsub : a ^ properNonAbelianExpLcm G = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
          simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hsub
        have hb_pow : (b : G) ^ properNonAbelianExpLcm G = 1 := by
          have hdvd := (Monoid.order_dvd_exponent b).trans hH_dvd
          have hsub : b ^ properNonAbelianExpLcm G = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
          simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hsub
        rw [ha_pow, hb_pow, mul_one]
      exact (isExponentCritical_iff_not_dvd.mp hG) hexp_dvd
    exact ⟨p, hp_fact, P, H, hP_norm, hH_norm, hcompl, hP_cyc, hH_min⟩
  · rintro ⟨p, hp_fact, P, H, hP_norm, hH_norm, hcompl, hP_cyc, hH_min⟩
    have hp : p.Prime := hp_fact.out
    let e : P × H ≃* G := mulEquivProdOfNormalIsComplement hcompl
    have hcard_prod : Nat.card P * Nat.card H = Nat.card G := by
      rw [← Nat.card_prod, Nat.card_congr e.toEquiv]
    have hpdvd : p ∣ Nat.card G := by
      by_contra hnotdvd
      have hP1 : Nat.card P = 1 := by
        rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hnotdvd, pow_zero]
      have hcardH : Nat.card H = Nat.card G := by simpa [hP1] using hcard_prod
      have hle2 : (Nat.card H).primeFactors.card ≤ 2 := hH_min.card_primeFactors_le_two
      rw [hcardH, h3] at hle2
      omega
    refine isExponentCritical_of_no_pWitness hp hpdvd fun K hW ↦ ?_
    obtain ⟨hKnc, hKlt, hKord⟩ := isPWitness_iff.mp hW
    -- Since `P` is cyclic and normal, any `p`-witness `K` must contain `P`.
    have hPK : (P : Subgroup G) ≤ K := by
      obtain ⟨g, hg⟩ := hP_cyc
      have hord_g : orderOf g = Nat.card P := by
        rw [← Nat.card_zpowers]
        have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
        rw [htop, Subgroup.card_top]
      have hP_dvd_expG : Nat.card P ∣ Monoid.exponent G :=
        (hord_g ▸ Monoid.order_dvd_exponent g).trans (exponent_subgroup_dvd (P : Subgroup G))
      have hP_dvd_ordProj : Nat.card P ∣ ordProj[p] (Monoid.exponent G) := by
        rw [P.card_eq_multiplicity] at hP_dvd_expG ⊢
        exact (hp.pow_dvd_iff_dvd_ordProj Monoid.exponent_ne_zero_of_finite).mp hP_dvd_expG
      obtain ⟨PK⟩ := (inferInstance : Nonempty (Sylow p K))
      have hP_dvd_PK : Nat.card P ∣ Nat.card PK :=
        hP_dvd_ordProj.trans (hKord ▸
          (ordProj_exponent_dvd_exponent_sylow PK).trans Group.exponent_dvd_nat_card)
      let P' : Subgroup G := (PK : Subgroup K).map K.subtype
      have hP'_p : IsPGroup p P' := PK.isPGroup.map K.subtype
      obtain ⟨Q, hQ⟩ := hP'_p.exists_le_sylow
      obtain ⟨z, hz⟩ := MulAction.exists_smul_eq G P Q
      have hQP : (Q : Subgroup G) = (P : Subgroup G) := by
        rw [← hz, sylow_smul_coe_eq_conj_smul]
        ext x
        constructor
        · rintro ⟨y, hyP, rfl⟩
          exact hP_norm.conj_mem y hyP z
        · intro hxP
          have hconj : z⁻¹ * x * z ∈ (P : Subgroup G) := by
            simpa only [inv_inv] using hP_norm.conj_mem x hxP z⁻¹
          exact ⟨z⁻¹ * x * z, hconj, by simp [MulAut.conj_apply, mul_assoc]⟩
      have hP'_le_P : P' ≤ (P : Subgroup G) := hQP ▸ hQ
      let eP' : (PK : Subgroup K) ≃* P' :=
        Subgroup.equivMapOfInjective (PK : Subgroup K) K.subtype K.subtype_injective
      have hcard_P' : Nat.card P' = Nat.card PK := (Nat.card_congr eP'.toEquiv).symm
      have hcard_ge : Nat.card P ≤ Nat.card P' :=
        hcard_P' ▸ Nat.le_of_dvd Nat.card_pos hP_dvd_PK
      have hP'_eq_P : P' = (P : Subgroup G) := by
        by_contra hne
        exact not_lt_of_ge hcard_ge (card_lt_card_of_lt (lt_of_le_of_ne hP'_le_P hne))
      exact hP'_eq_P ▸ Subgroup.map_subtype_le (PK : Subgroup K)
    -- Then `K ∩ H` is a proper subgroup of minimal non-abelian `H`, hence abelian.
    let L : Subgroup H := K.subgroupOf H
    have hL_lt : L < ⊤ := by
      refine lt_of_le_of_ne le_top fun htop ↦ hKlt.ne (eq_top_iff.mpr fun g _ ↦ ?_)
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective g
      rw [mulEquivProdOfNormalIsComplement_apply]
      have hbL : b ∈ L := by rw [htop]; exact Subgroup.mem_top b
      exact K.mul_mem (hPK a.2) (Subgroup.mem_subgroupOf.mp hbL)
    have hL_comm : IsMulCommutative L := hH_min.isMulCommutative_of_lt_top hL_lt
    have : IsMulCommutative P := inferInstance
    refine hKnc ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
    obtain ⟨⟨a₁, b₁⟩, h₁⟩ := e.surjective (x : G)
    obtain ⟨⟨a₂, b₂⟩, h₂⟩ := e.surjective (y : G)
    rw [mulEquivProdOfNormalIsComplement_apply] at h₁ h₂
    have hb₁L : b₁ ∈ L := Subgroup.mem_subgroupOf.mpr (by
      rw [eq_inv_mul_of_mul_eq h₁]
      exact K.mul_mem (K.inv_mem (hPK a₁.2)) x.2)
    have hb₂L : b₂ ∈ L := Subgroup.mem_subgroupOf.mpr (by
      rw [eq_inv_mul_of_mul_eq h₂]
      exact K.mul_mem (K.inv_mem (hPK a₂.2)) y.2)
    have ha_comm : a₁ * a₂ = a₂ * a₁ := mul_comm' a₁ a₂
    have hb_comm : b₁ * b₂ = b₂ * b₁ := by
      have h := congrArg (Subtype.val : L → H) (mul_comm' (⟨b₁, hb₁L⟩ : L) (⟨b₂, hb₂L⟩ : L))
      simpa only [Subgroup.coe_mul] using h
    calc (x : G) * (y : G)
        = e (a₁, b₁) * e (a₂, b₂) := by
            rw [mulEquivProdOfNormalIsComplement_apply,
              mulEquivProdOfNormalIsComplement_apply, h₁, h₂]
      _ = e ((a₁, b₁) * (a₂, b₂)) := (map_mul e (a₁, b₁) (a₂, b₂)).symm
      _ = e ((a₂, b₂) * (a₁, b₁)) := by
            change e (a₁ * a₂, b₁ * b₂) = e (a₂ * a₁, b₂ * b₁)
            rw [ha_comm, hb_comm]
      _ = e (a₂, b₂) * e (a₁, b₁) := map_mul e (a₂, b₂) (a₁, b₁)
      _ = (y : G) * (x : G) := by
            rw [mulEquivProdOfNormalIsComplement_apply,
              mulEquivProdOfNormalIsComplement_apply, h₁, h₂]

/-- Direct-product isomorphism form of Theorem B: every non-abelian finite exponent-critical group
whose order is divisible by three distinct primes is isomorphic to `P × H` for a nontrivial cyclic
Sylow subgroup `P` and a minimal non-abelian complement `H`. -/
theorem exists_mulEquiv_prod_cyclic_sylow_minimalNonAbelian_of_three_primes {G : Type*}
    [Group G] [Finite G] (hnc : ¬ IsMulCommutative G) (hG : IsExponentCritical G)
    (h3 : (Nat.card G).primeFactors.card = 3) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G) (H : Subgroup G),
      Nontrivial P ∧ IsCyclic P ∧ Group.IsMinimalNonAbelian H ∧ Nonempty ((P × H) ≃* G) := by
  obtain ⟨p, hp_fact, P, H, hP_norm, hH_norm, hcompl, hP_cyc, hH_min⟩ :=
    (isExponentCritical_iff_directProduct_of_three_primes hnc h3).mp hG
  let e : P × H ≃* G := mulEquivProdOfNormalIsComplement hcompl
  have hP_nt : Nontrivial P := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hcardH : Nat.card H = Nat.card G := by
      have h1 : Nat.card P = 1 := Nat.card_unique
      have hprod : Nat.card P * Nat.card H = Nat.card G := by
        rw [← Nat.card_prod, Nat.card_congr e.toEquiv]
      simpa [h1] using hprod
    have hle2 : (Nat.card H).primeFactors.card ≤ 2 := hH_min.card_primeFactors_le_two
    rw [hcardH, h3] at hle2
    omega
  exact ⟨p, hp_fact, P, H, hP_nt, hP_cyc, hH_min, ⟨e⟩⟩

/-! ### 5. Concrete Intended-Domain Witness ($C_5 \times S_3$) -/

/-- Concrete intended-domain witness for Theorem 2.1 and Theorem B: the direct product
$C_5 \times S_3$ (`Multiplicative (ZMod 5) × Equiv.Perm (Fin 3)`, of order $30 = 2 \cdot 3 \cdot 5$)
is non-abelian, has order divisible by three distinct primes, and is exponent-critical. -/
theorem isExponentCritical_multiplicative_zmod_five_prod_perm_fin_three :
    ¬ IsMulCommutative (Multiplicative (ZMod 5) × Equiv.Perm (Fin 3)) ∧
      (Nat.card (Multiplicative (ZMod 5) × Equiv.Perm (Fin 3))).primeFactors.card = 3 ∧
      IsExponentCritical (Multiplicative (ZMod 5) × Equiv.Perm (Fin 3)) := by
  let G := Multiplicative (ZMod 5) × Equiv.Perm (Fin 3)
  have hnc : ¬ IsMulCommutative G := fun _ ↦
    Equiv.Perm.isMinimalNonAbelian_fin_three.not_isMulCommutative
      ⟨⟨fun x y ↦ by
        have h := congrArg Prod.snd (mul_comm' ((1 : Multiplicative (ZMod 5)), x) (1, y))
        simpa only [Prod.snd_mul] using h⟩⟩
  have hcardG : Nat.card G = 30 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card 5, Fintype.card_perm, Fintype.card_fin]
    decide
  have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
    have h30 : (30 : ℕ) = 2 * (3 * 5) := rfl
    rw [h30, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide : Nat.Prime 2),
      Nat.Prime.primeFactors (by decide : Nat.Prime 3),
      Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
    decide
  have h3 : (Nat.card G).primeFactors.card = 3 := by
    rw [hcardG, hpf30]
    decide
  refine ⟨hnc, h3, (isExponentCritical_iff_directProduct_of_three_primes hnc h3).mpr ?_⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P_sub : Subgroup G := (⊤ : Subgroup (Multiplicative (ZMod 5))).prod ⊥
  let H : Subgroup G := (⊥ : Subgroup (Multiplicative (ZMod 5))).prod ⊤
  let eP : P_sub ≃* Multiplicative (ZMod 5) :=
    { toFun := fun x ↦ x.1.1
      invFun := fun a ↦ ⟨(a, 1), Subgroup.mem_top a, Subgroup.mem_bot.mpr rfl⟩
      left_inv := fun ⟨⟨a, b⟩, _, hb⟩ ↦ by
        have hb1 : b = 1 := Subgroup.mem_bot.mp hb
        subst hb1
        rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eH : H ≃* Equiv.Perm (Fin 3) :=
    { toFun := fun x ↦ x.1.2
      invFun := fun b ↦ ⟨(1, b), Subgroup.mem_bot.mpr rfl, Subgroup.mem_top b⟩
      left_inv := fun ⟨⟨a, b⟩, ha, _⟩ ↦ by
        have ha1 : a = 1 := Subgroup.mem_bot.mp ha
        subst ha1
        rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcardP : Nat.card P_sub = 5 := by
    rw [Nat.card_congr eP.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card 5]
  have hfac30_5 : (30 : ℕ).factorization 5 = 1 := by
    have h30 : (30 : ℕ) = 6 * 5 := rfl
    rw [h30, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 6),
      (by decide : Nat.Prime 5).factorization_self, zero_add]
  have hP_card_mult : Nat.card P_sub = 5 ^ (Nat.card G).factorization 5 := by
    rw [hcardP, hcardG, hfac30_5, pow_one]
  let P : Sylow 5 G := Sylow.ofCard P_sub hP_card_mult
  have hP_coe : (P : Subgroup G) = P_sub := rfl
  have hP_norm : (P : Subgroup G).Normal := ⟨fun x hx g ↦ by
    rw [hP_coe] at hx ⊢
    refine ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr ?_⟩
    have hx2 : x.2 = 1 := Subgroup.mem_bot.mp hx.2
    change g.2 * x.2 * g.2⁻¹ = 1
    rw [hx2, mul_one, mul_inv_cancel]⟩
  have hH_norm : H.Normal := ⟨fun x hx g ↦ by
    refine ⟨Subgroup.mem_bot.mpr ?_, Subgroup.mem_top _⟩
    have hx1 : x.1 = 1 := Subgroup.mem_bot.mp hx.1
    change g.1 * x.1 * g.1⁻¹ = 1
    rw [hx1, mul_one, mul_inv_cancel]⟩
  have hdisj : Disjoint (P : Subgroup G) H := by
    rw [disjoint_iff, eq_bot_iff]
    rintro ⟨a, b⟩ ⟨hP_mem, hH_mem⟩
    rw [hP_coe] at hP_mem
    exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp hH_mem.1)
      (Subgroup.mem_bot.mp hP_mem.2))
  have hsup : (P : Subgroup G) ⊔ H = ⊤ := by
    refine eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ ?_
    have ha : (a, (1 : Equiv.Perm (Fin 3))) ∈ (P : Subgroup G) :=
      ⟨Subgroup.mem_top a, Subgroup.mem_bot.mpr rfl⟩
    have hb : ((1 : Multiplicative (ZMod 5)), b) ∈ H :=
      ⟨Subgroup.mem_bot.mpr rfl, Subgroup.mem_top b⟩
    have hmul : (a, (1 : Equiv.Perm (Fin 3))) * ((1 : Multiplicative (ZMod 5)), b) = (a, b) := by
      simp
    exact hmul ▸ ((P : Subgroup G) ⊔ H).mul_mem (Subgroup.mem_sup_left ha)
      (Subgroup.mem_sup_right hb)
  have hcompl : (P : Subgroup G).IsComplement' H :=
    isComplement'_of_normal_disjoint_sup_eq_top hdisj hsup
  have hP_cyc : IsCyclic P := by
    let eP' : P ≃* Multiplicative (ZMod 5) := (MulEquiv.subgroupCongr hP_coe).trans eP
    refine ⟨eP'.symm (Multiplicative.ofAdd (1 : ZMod 5)), fun x ↦ ?_⟩
    refine ⟨((Multiplicative.toAdd (eP' x)).val : ℤ), ?_⟩
    apply eP'.injective
    rw [map_zpow, MulEquiv.apply_symm_apply, zpow_natCast, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hH_min : Group.IsMinimalNonAbelian H :=
    Equiv.Perm.isMinimalNonAbelian_fin_three.of_mulEquiv eH.symm
  exact ⟨5, inferInstance, P, H, hP_norm, hH_norm, hcompl, hP_cyc, hH_min⟩

end Papers.arxiv_2401_07834
