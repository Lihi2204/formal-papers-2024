module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "A result on the
   Chermak-Delgado measure of a finite group", arXiv:2408.16781 (2024-08-15),
   https://arxiv.org/abs/2408.16781. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16781.MainTheorem

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Papers.arxiv_2408_16781.Examples

/-!
# Classification When $\lvert Z(G) \rvert = p$ (`arXiv:2408.16781`, Corollary 1.2)

Formalization of Corollary 1.2 of Marius Tărnăuceanu, "A result on the Chermak-Delgado measure of a
finite group" (`arXiv:2408.16781`, Section 1 statement and Section 2 proof):

1. **Order-$p$ uniqueness and $k = 1$ classification**: under the hypothesis of the main theorem
   for a nontrivial finite $p$-group $G$ ($p$ prime), if $\lvert Z(G) \rvert = p$ (so $k = 1$),
   then $Z(G)$ is the unique subgroup of $G$ of order $p$; Burnside's classification of finite
   $p$-groups with a unique subgroup of order $p$
   (`IsPGroup.existsUnique_subgroup_card_eq_prime_iff`) implies that $G$ is either cyclic (forcing
   $G \simeq* C_p$) or a generalized quaternion $2$-group $Q_{2^{r+2}}$ ($r \ge 1$), and the
   exponent–center inequality $1 \le (r + 2) - 2(r + 1) + 2$ forces $r = 1$, i.e., $G \simeq* Q_8$.
2. **Reduction of conditions (a) and (b) to $k = 1$**:
   - **(a)** If $m_G(H_1) = m_G(H_2) = m^*(G)$ for all $H_1, H_2 \in C(G)^*$, then
     $p^{n+k} = m_G(\top) \le m^*(G) = p^{n+1}$, hence $k = 1$.
   - **(b)** If $m_G(H_1) = m_G(H_2)$ for all nontrivial abelian subgroups $H_1, H_2 \le G$, then
     $m_G$ is constant on $C(G)^*$ and $m_G(Z(G)) = p^{n+k} = p^{n+1}$, hence $k = 1$.
3. **Full Corollary 1.2, trivial-group counterexample, and converse sanity checks**: any nontrivial
   finite group satisfying either condition (a) or condition (b) is isomorphic either to $C_p$ for
   some prime $p$ or to $Q_8$ (with the unrestricted trichotomy allowing `Subsingleton G`); the
   literal statement without `[Nontrivial G]` fails for the trivial group (`Unit`), which satisfies
   both (a) and (b) vacuously; conversely, both $C_p$ and $Q_8$ satisfy both (a) and (b).

## Main declarations

- `Papers.arxiv_2408_16781.existsUnique_subgroup_card_eq_prime_of_card_center_eq`: when
  $\lvert Z(G) \rvert = p$, $Z(G)$ is the unique subgroup of $G$ of order $p$.
- `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_card_center_eq_prime`: under
  constant measure on $C(G)^*$ and $\lvert Z(G) \rvert = p$, $G \simeq* C_p$ or $G \simeq* Q_8$.
- `Papers.arxiv_2408_16781.card_center_eq_prime_of_chermakDelgadoMeasure_eq_max`: condition (a)
  implies $\lvert Z(G) \rvert = p$.
- `Papers.arxiv_2408_16781.card_center_eq_prime_of_chermakDelgadoMeasure_const_abelian`:
  condition (b) implies $\lvert Z(G) \rvert = p$.
- `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_eq_max`,
  `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const`,
  `isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const_abelian`, and
  `subsingleton_or_isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const`:
  parts (a), (b), combined statement under `[Nontrivial G]`, and unrestricted trichotomy.
- `Papers.arxiv_2408_16781.trivial_satisfies_corollary_hypotheses_and_fails_conclusion` and
  `Papers.arxiv_2408_16781.not_forall_finite_group_corollary_one_two`:
  trivial-group (`Unit`) counterexample refuting the unguarded statement of Corollary 1.2.
- `Papers.arxiv_2408_16781.chermakDelgadoMeasure_eq_max_and_const_abelian_zmod_prime`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_eq_max_and_const_abelian_quaternion_two`:
  converse verification that $C_p$ and $Q_8$ satisfy both (a) and (b).

## Source correspondence

- `main.tex` (Section 1, lines 81–87; Section 2, lines 117–122):
  - Unique subgroup of order $p$ and $k = 1$ dichotomy (lines 120–121):
    `Papers.arxiv_2408_16781.existsUnique_subgroup_card_eq_prime_of_card_center_eq`,
    `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_card_center_eq_prime`.
  - Conditions (a) and (b) imply $k = 1$ (line 122):
    `Papers.arxiv_2408_16781.card_center_eq_prime_of_chermakDelgadoMeasure_eq_max`,
    `Papers.arxiv_2408_16781.card_center_eq_prime_of_chermakDelgadoMeasure_const_abelian`.
  - Corollary 1.2 (lines 81–87):
    `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_eq_max`,
    `Papers.arxiv_2408_16781.isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const`
    (and `..._const_abelian`), with trivial-group counterexample
    `Papers.arxiv_2408_16781.not_forall_finite_group_corollary_one_two`.

## Formalization Notes

- In Corollary 1.2 (`main.tex`, lines 81–87), the source statement omits the nontriviality
  assumption $G \neq 1$ used tacitly in the proof (`main.tex`, line 122, where conditions (a)
  and (b) are said to force $k = 1$). When $G$ is trivial (`Unit`), both $C(G)^*$ and the
  set of nontrivial abelian subgroups are empty, so conditions (a) and (b) hold vacuously while
  $G \not\simeq C_p$ and $G \not\cong Q_8$ (`not_forall_finite_group_corollary_one_two`).
  Accordingly, the Corollary 1.2 theorems carry an explicit `[Nontrivial G]` hypothesis, and
  `subsingleton_or_isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const` states the
  corresponding unrestricted trichotomy.
-/

public section

namespace Papers.arxiv_2408_16781

section Corollary

private lemma exponent_eq_of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Monoid.exponent G = Monoid.exponent G' := by
  refine Nat.dvd_antisymm ?_ ?_ <;> rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  · exact fun g ↦ e.injective (by rw [map_pow, map_one, Monoid.pow_exponent_eq_one])
  · exact fun g' ↦ e.symm.injective (by rw [map_pow, map_one, Monoid.pow_exponent_eq_one])

/-- In a finite $p$-group ($p$ prime) with constant Chermak–Delgado measure on $C(G)^*$ and
$\lvert Z(G) \rvert = p$, $Z(G)$ is the unique subgroup of $G$ of order $p$. -/
theorem existsUnique_subgroup_card_eq_prime_of_card_center_eq
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure)
    (hZ : Nat.card ↥(Subgroup.center G) = p) :
    ∃! H : Subgroup G, Nat.card H = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hohm : (⊤ : Subgroup G).ohm p 1 = Subgroup.center G :=
    (isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const hp hP hconst).2
  refine ⟨Subgroup.center G, hZ, fun H hH ↦ ?_⟩
  have hH_le : H ≤ (⊤ : Subgroup G).ohm p 1 := by
    intro g hg
    refine Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top g) ?_
    rw [pow_one]
    have hpow : (⟨g, hg⟩ : H) ^ p = 1 := by rw [← hH]; exact pow_card_eq_one'
    exact congrArg Subtype.val hpow
  rw [hohm] at hH_le
  exact Subgroup.eq_of_le_of_card_ge hH_le (by rw [hH, hZ])

/-- If $G$ is a finite $p$-group ($p$ prime) with constant Chermak–Delgado measure on $C(G)^*$ and
$\lvert Z(G) \rvert = p$ ($k = 1$), then either $G \simeq* C_p$ or $G \simeq* Q_8$. -/
theorem isCyclic_prime_or_quaternion_eight_of_card_center_eq_prime
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure)
    (hZ : Nat.card ↥(Subgroup.center G) = p) :
    Nonempty (G ≃* Multiplicative (ZMod p)) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hZ_gt : 1 < Nat.card ↥(Subgroup.center G) := hZ ▸ hp.one_lt
  have hnt : Nontrivial G := by
    refine Finite.one_lt_card_iff_nontrivial.mp ?_
    exact hZ_gt.trans_le (Subgroup.card_le_card_group _)
  have huniq : ∃! H : Subgroup G, Nat.card H = p :=
    existsUnique_subgroup_card_eq_prime_of_card_center_eq hp hP hconst hZ
  rcases (hP.existsUnique_subgroup_card_eq_prime_iff).mp huniq with
    hcyc | ⟨rfl, r, hr, ⟨e⟩⟩
  · left
    have htop : Subgroup.center G = ⊤ := Subgroup.center_eq_top
    have hG : Nat.card G = p := by rw [← Subgroup.card_top, ← htop, hZ]
    exact nonempty_mulEquiv_multiplicative_zmod_of_isCyclic hG hp.pos
  · right
    have hn : Nat.card G = 2 ^ (r + 2) := by
      rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card_two_pow r]
    have hm : Monoid.exponent G = 2 ^ (r + 1) := by
      rw [exponent_eq_of_mulEquiv e, quaternionGroup_exponent_two_pow hr]
    have hk : Nat.card ↥(Subgroup.center G) = 2 ^ 1 := by rw [hZ, pow_one]
    have hineq := center_exp_add_two_mul_le_of_chermakDelgadoMeasure_const
      Nat.prime_two hP hconst hn hm hk
    have hr1 : r = 1 := by omega
    subst hr1
    let castQuat : ∀ {n : ℕ}, n = 2 → G ≃* QuaternionGroup n → G ≃* QuaternionGroup 2 := by
      rintro n rfl eqv
      exact eqv
    exact ⟨castQuat (pow_one 2) e⟩

/-- If $G$ is a nontrivial finite group such that $m_G(H_1) = m_G(H_2) = m^*(G)$ for all
nontrivial cyclic subgroups $H_1, H_2 \in C(G)^*$, then $G$ is a $p$-group for some prime $p$
and $\lvert Z(G) \rvert = p$. -/
theorem card_center_eq_prime_of_chermakDelgadoMeasure_eq_max
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (ha : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure ∧
        H₂.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ Nat.card ↥(Subgroup.center G) = p := by
  have hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := fun H₁ h₁ H₂ h₂ ↦ (ha H₁ h₁ H₂ h₂).1
  obtain ⟨p, hp, hP⟩ := exists_prime_isPGroup_of_chermakDelgadoMeasure_const hconst
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (Subgroup.center G))
  have hZ_nt : Nontrivial ↥(Subgroup.center G) := hP.center_nontrivial
  have hZ_gt1 : 1 < Nat.card ↥(Subgroup.center G) := Finite.one_lt_card
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, pow_zero] at hk
    omega
  obtain ⟨H, hH⟩ := nontrivialCyclicSubgroups_nonempty G
  have hH_meas : H.chermakDelgadoMeasure = p * Nat.card G :=
    chermakDelgadoMeasure_eq_prime_mul_natCard_of_mem_nontrivialCyclic hp hP hconst hH
  have hmax_eq : Group.maxChermakDelgadoMeasure G = p ^ (n + 1) := by
    rw [← (ha H hH H hH).2, hH_meas, hn, ← pow_succ']
  have htop_le : Nat.card G * Nat.card ↥(Subgroup.center G) ≤ Group.maxChermakDelgadoMeasure G :=
    Group.natCard_mul_center_le_maxChermakDelgadoMeasure G
  rw [hn, hk, ← pow_add, hmax_eq] at htop_le
  have hle : n + k ≤ n + 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp htop_le
  have hk1 : k = 1 := by omega
  rw [hk1, pow_one] at hk
  exact ⟨p, hp, hP, hk⟩

/-- If $G$ is a nontrivial finite group such that $m_G(H_1) = m_G(H_2)$ for all nontrivial
abelian subgroups $H_1, H_2 \le G$, then $G$ is a $p$-group for some prime $p$ and
$\lvert Z(G) \rvert = p$. -/
theorem card_center_eq_prime_of_chermakDelgadoMeasure_const_abelian
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hb : ∀ H₁ ∈ nontrivialAbelianSubgroups G, ∀ H₂ ∈ nontrivialAbelianSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ Nat.card ↥(Subgroup.center G) = p := by
  have hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := fun H₁ h₁ H₂ h₂ ↦
    hb H₁ (mem_nontrivialAbelianSubgroups_of_mem_nontrivialCyclicSubgroups h₁)
      H₂ (mem_nontrivialAbelianSubgroups_of_mem_nontrivialCyclicSubgroups h₂)
  obtain ⟨p, hp, hP⟩ := exists_prime_isPGroup_of_chermakDelgadoMeasure_const hconst
  have : Fact p.Prime := ⟨hp⟩
  have hZ_nt : Nontrivial ↥(Subgroup.center G) := hP.center_nontrivial
  have hZ_ne : Subgroup.center G ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot _).mp hZ_nt
  have hZ_mem : Subgroup.center G ∈ nontrivialAbelianSubgroups G :=
    mem_nontrivialAbelianSubgroups_iff.mpr ⟨hZ_ne, inferInstance⟩
  obtain ⟨H, hH⟩ := nontrivialCyclicSubgroups_nonempty G
  have hH_ab : H ∈ nontrivialAbelianSubgroups G :=
    mem_nontrivialAbelianSubgroups_of_mem_nontrivialCyclicSubgroups hH
  have heq := hb (Subgroup.center G) hZ_mem H hH_ab
  have hH_meas : H.chermakDelgadoMeasure = p * Nat.card G :=
    chermakDelgadoMeasure_eq_prime_mul_natCard_of_mem_nontrivialCyclic hp hP hconst hH
  have hcent_Z : Subgroup.centralizer (Subgroup.center G : Set G) = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.mpr le_rfl
  rw [Subgroup.chermakDelgadoMeasure_def, hcent_Z, Subgroup.card_top, hH_meas] at heq
  exact ⟨p, hp, hP, Nat.eq_of_mul_eq_mul_right Nat.card_pos heq⟩

/-- If $G$ is a nontrivial finite group such that $m_G(H_1) = m_G(H_2) = m^*(G)$ for all
$H_1, H_2 \in C(G)^*$, then either $G \simeq* C_p$ for some prime $p$ or $G \simeq* Q_8$. -/
theorem isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_eq_max
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (ha : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure ∧
        H₂.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G) :
    (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))) ∨
      Nonempty (G ≃* QuaternionGroup 2) := by
  have hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := fun H₁ h₁ H₂ h₂ ↦ (ha H₁ h₁ H₂ h₂).1
  obtain ⟨p, hp, hP, hZ⟩ := card_center_eq_prime_of_chermakDelgadoMeasure_eq_max ha
  rcases isCyclic_prime_or_quaternion_eight_of_card_center_eq_prime hp hP hconst hZ with hC | hQ
  · exact Or.inl ⟨p, hp, hC⟩
  · exact Or.inr hQ

/-- If $G$ is a nontrivial finite group such that $m_G(H_1) = m_G(H_2)$ for all nontrivial
abelian subgroups $H_1, H_2 \le G$, then either $G \simeq* C_p$ for some prime $p$ or
$G \simeq* Q_8$. -/
theorem isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const_abelian
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hb : ∀ H₁ ∈ nontrivialAbelianSubgroups G, ∀ H₂ ∈ nontrivialAbelianSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))) ∨
      Nonempty (G ≃* QuaternionGroup 2) := by
  have hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := fun H₁ h₁ H₂ h₂ ↦
    hb H₁ (mem_nontrivialAbelianSubgroups_of_mem_nontrivialCyclicSubgroups h₁)
      H₂ (mem_nontrivialAbelianSubgroups_of_mem_nontrivialCyclicSubgroups h₂)
  obtain ⟨p, hp, hP, hZ⟩ := card_center_eq_prime_of_chermakDelgadoMeasure_const_abelian hb
  rcases isCyclic_prime_or_quaternion_eight_of_card_center_eq_prime hp hP hconst hZ with hC | hQ
  · exact Or.inl ⟨p, hp, hC⟩
  · exact Or.inr hQ

/-- If $G$ is a nontrivial finite group such that either $m_G(H_1) = m_G(H_2) = m^*(G)$ for all
$H_1, H_2 \in C(G)^*$ or $m_G(H_1) = m_G(H_2)$ for all nontrivial abelian subgroups
$H_1, H_2 \le G$, then either $G \simeq* C_p$ for some prime $p$ or $G \simeq* Q_8$. -/
theorem isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (h : (∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
        H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure ∧
          H₂.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G) ∨
      (∀ H₁ ∈ nontrivialAbelianSubgroups G, ∀ H₂ ∈ nontrivialAbelianSubgroups G,
        H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure)) :
    (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))) ∨
      Nonempty (G ≃* QuaternionGroup 2) :=
  h.elim isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_eq_max
    isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const_abelian

/-- Unrestricted form of Corollary 1.2 without `[Nontrivial G]`: every finite group satisfying
either condition (a) or condition (b) is trivial (`Subsingleton G`), isomorphic to $C_p$ for some
prime $p$, or isomorphic to $Q_8$. -/
theorem subsingleton_or_isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G]
    (h : (∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
        H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure ∧
          H₂.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G) ∨
      (∀ H₁ ∈ nontrivialAbelianSubgroups G, ∀ H₂ ∈ nontrivialAbelianSubgroups G,
        H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure)) :
    Subsingleton G ∨
      (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))) ∨
      Nonempty (G ≃* QuaternionGroup 2) := by
  rcases subsingleton_or_nontrivial G with hsub | _
  · exact Or.inl hsub
  · exact Or.inr (isCyclic_prime_or_quaternion_eight_of_chermakDelgadoMeasure_const h)

/-- Counterexample showing that `[Nontrivial G]` is essential in Corollary 1.2 (`main.tex`,
lines 81–87): the trivial finite group `Unit` vacuously satisfies both conditions (a) and (b),
yet is neither isomorphic to $C_p$ for any prime $p$ nor isomorphic to $Q_8$ (nor does there exist
a prime $p$ with $\lvert Z(\mathrm{Unit}) \rvert = p$). -/
theorem trivial_satisfies_corollary_hypotheses_and_fails_conclusion :
    (∀ H₁ ∈ nontrivialCyclicSubgroups Unit, ∀ H₂ ∈ nontrivialCyclicSubgroups Unit,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure ∧
        H₂.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure Unit) ∧
    (∀ H₁ ∈ nontrivialAbelianSubgroups Unit, ∀ H₂ ∈ nontrivialAbelianSubgroups Unit,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) ∧
    ¬ ((∃ p : ℕ, p.Prime ∧ Nonempty (Unit ≃* Multiplicative (ZMod p))) ∨
      Nonempty (Unit ≃* QuaternionGroup 2)) ∧
    ¬ (∃ p : ℕ, p.Prime ∧ IsPGroup p Unit ∧ Nat.card ↥(Subgroup.center Unit) = p) := by
  refine ⟨fun H₁ h₁ ↦ ?_, fun H₁ h₁ ↦ ?_, ?_, ?_⟩
  · exact absurd (Subsingleton.elim H₁ ⊥) h₁.1
  · exact absurd (Subsingleton.elim H₁ ⊥) h₁.1
  · rintro (⟨p, hp, ⟨e⟩⟩ | hq)
    · have : NeZero p := ⟨hp.ne_zero⟩
      have hcard := Nat.card_congr e.toEquiv
      rw [Nat.card_unique, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcard
      exact hp.ne_one hcard.symm
    · obtain ⟨e⟩ := hq
      have hcard := Nat.card_congr e.toEquiv
      rw [Nat.card_unique, QuaternionGroup.nat_card 2] at hcard
      omega
  · rintro ⟨p, hp, _, hZ⟩
    rw [Nat.card_unique] at hZ
    exact hp.ne_one hZ.symm

/-- The literal statement of Corollary 1.2 (`main.tex`, lines 81–87) without `[Nontrivial G]`
is false, witnessed by `Unit`. -/
theorem not_forall_finite_group_corollary_one_two :
    ¬ (∀ (G : Type) [Group G] [Finite G],
      ((∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure ∧
            H₂.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G) ∨
        (∀ H₁ ∈ nontrivialAbelianSubgroups G, ∀ H₂ ∈ nontrivialAbelianSubgroups G,
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure)) →
      (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))) ∨
        Nonempty (G ≃* QuaternionGroup 2)) := by
  intro h
  obtain ⟨ha, _, hfail, _⟩ := trivial_satisfies_corollary_hypotheses_and_fails_conclusion
  exact hfail (h Unit (Or.inl ha))

end Corollary

section ConverseWitnesses

/-- Every cyclic group `Multiplicative (ZMod p)` of prime order $p$ is nontrivial, finite, has
all nontrivial cyclic subgroups attaining Chermak–Delgado measure $p^2 = m^*(C_p)$, and has
constant Chermak–Delgado measure on all nontrivial abelian subgroups. -/
theorem chermakDelgadoMeasure_eq_max_and_const_abelian_zmod_prime {p : ℕ} (hp : p.Prime) :
    Nontrivial (Multiplicative (ZMod p)) ∧
      Finite (Multiplicative (ZMod p)) ∧
      (∀ H₁ ∈ nontrivialCyclicSubgroups (Multiplicative (ZMod p)),
        ∀ H₂ ∈ nontrivialCyclicSubgroups (Multiplicative (ZMod p)),
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure ∧
            H₂.chermakDelgadoMeasure =
              @Group.maxChermakDelgadoMeasure (Multiplicative (ZMod p)) _
                (let _ : Fact p.Prime := ⟨hp⟩; inferInstance)) ∧
      (∀ H₁ ∈ nontrivialAbelianSubgroups (Multiplicative (ZMod p)),
        ∀ H₂ ∈ nontrivialAbelianSubgroups (Multiplicative (ZMod p)),
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hnt : Nontrivial (Multiplicative (ZMod p)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp.one_lt)
  have hsub_top : ∀ H : Subgroup (Multiplicative (ZMod p)), H ≠ ⊥ → H = ⊤ := fun H hne ↦ by
    have hdvd : Nat.card H ∣ p :=
      Eq.subst (motive := fun m ↦ Nat.card H ∣ m) hcard (Subgroup.card_subgroup_dvd_card H)
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
    · exact absurd (Subgroup.card_eq_one.mp h1) hne
    · exact Subgroup.eq_top_of_card_eq H (hp_eq.trans hcard.symm)
  have hmax : Group.maxChermakDelgadoMeasure (Multiplicative (ZMod p)) = p ^ 2 := by
    rw [(Group.maxChermakDelgadoMeasure_eq_sq_iff (Multiplicative (ZMod p))).mpr inferInstance,
      hcard]
  have hmeas_top : ∀ H : Subgroup (Multiplicative (ZMod p)), H ≠ ⊥ →
      H.chermakDelgadoMeasure = p ^ 2 := fun H hne ↦ by
    rw [hsub_top H hne, Subgroup.chermakDelgadoMeasure_top, Subgroup.center_eq_top,
      Subgroup.card_top, hcard, ← sq]
  refine ⟨hnt, inferInstance, fun H₁ h₁ H₂ h₂ ↦ ?_, fun H₁ h₁ H₂ h₂ ↦ ?_⟩
  · rw [mem_nontrivialCyclicSubgroups_iff] at h₁ h₂
    rw [hmeas_top H₁ h₁.1, hmeas_top H₂ h₂.1, hmax]
    exact ⟨rfl, rfl⟩
  · rw [mem_nontrivialAbelianSubgroups_iff] at h₁ h₂
    rw [hmeas_top H₁ h₁.1, hmeas_top H₂ h₂.1]

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) is a nontrivial finite non-abelian group
whose nontrivial cyclic subgroups all attain Chermak–Delgado measure $16 = m^*(Q_8)$ and whose
nontrivial abelian subgroups (all cyclic) share the same Chermak–Delgado measure. -/
theorem chermakDelgadoMeasure_eq_max_and_const_abelian_quaternion_two :
    Nontrivial (QuaternionGroup 2) ∧
      Finite (QuaternionGroup 2) ∧
      ¬ IsMulCommutative (QuaternionGroup 2) ∧
      (∀ H₁ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2),
        ∀ H₂ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2),
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure ∧
            H₂.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure (QuaternionGroup 2)) ∧
      (∀ H₁ ∈ nontrivialAbelianSubgroups (QuaternionGroup 2),
        ∀ H₂ ∈ nontrivialAbelianSubgroups (QuaternionGroup 2),
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) := by
  have hcard : Nat.card (QuaternionGroup 2) = 8 := by rw [QuaternionGroup.nat_card]
  have hnt : Nontrivial (QuaternionGroup 2) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ by decide)
  have hab_cyc : ∀ H : Subgroup (QuaternionGroup 2), IsMulCommutative H → IsCyclic H := by
    intro H hcomm
    have hlt8 : Nat.card H < 8 := by
      have hne_top : H ≠ ⊤ := fun htop ↦ chermakDelgadoMeasure_const_quaternion_two.1
        (isMulCommutative_iff.mpr fun x y ↦ congrArg Subtype.val
          (hcomm.is_comm.comm ⟨x, htop.symm ▸ Subgroup.mem_top x⟩
            ⟨y, htop.symm ▸ Subgroup.mem_top y⟩))
      rw [← hcard]
      simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hne_top)
    have hdvd8 : Nat.card H ∣ 2 ^ 3 := by
      rw [show (2 ^ 3 : ℕ) = 8 by decide, ← hcard]
      exact Subgroup.card_subgroup_dvd_card H
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd8 with ⟨k, hk, hcardH⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp (by simpa using hcardH)).1
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card (p := 2) (by simpa using hcardH)
    · have h4 : Nat.card H = 4 := by simpa using hcardH
      by_contra hnot_cyc
      -- An abelian subgroup of order 4 in Q8 has a unique element of order 2, hence is cyclic.
      have hex : ∃ x : H, orderOf x = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact exists_prime_orderOf_dvd_card' 2 (by rw [h4]; decide)
      obtain ⟨x, hx⟩ := hex
      have hx_val : (x : QuaternionGroup 2) = QuaternionGroup.a 2 :=
        (QuaternionGroup.orderOf_eq_two_iff (by decide)).mp ((Subgroup.orderOf_coe x).trans hx)
      have hnot_all2 : ∃ y : H, y ≠ 1 ∧ y ≠ x := by
        let instFin : Fintype H := Fintype.ofFinite H
        have hcard_f : Fintype.card H = 4 := by rw [← Nat.card_eq_fintype_card, h4]
        have hsub : ¬ (Finset.univ : Finset H) ⊆ {1, x} := fun hs ↦ by
          have hle : Fintype.card H ≤ 2 := (Finset.card_le_card hs).trans Finset.card_le_two
          omega
        rw [Finset.not_subset] at hsub
        obtain ⟨y, _, hy⟩ := hsub
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        exact ⟨y, hy.1, hy.2⟩
      obtain ⟨y, hy1, hyx⟩ := hnot_all2
      have hy_ord_dvd : orderOf y ∣ 2 ^ 2 := by
        rw [show (2 ^ 2 : ℕ) = 4 by decide, ← h4]
        exact orderOf_dvd_natCard y
      have hy_ne4 : orderOf y ≠ 4 := fun h4y ↦
        hnot_cyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨y, h4y.trans h4.symm⟩)
      have hy_ne1 : orderOf y ≠ 1 := fun h1y ↦ hy1 (orderOf_eq_one_iff.mp h1y)
      have hy_ord2 : orderOf y = 2 := by
        obtain ⟨j, hj_le, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy_ord_dvd
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact absurd hj hy_ne1
        · exact hj
        · exact absurd hj hy_ne4
      have hy_val : (y : QuaternionGroup 2) = QuaternionGroup.a 2 :=
        (QuaternionGroup.orderOf_eq_two_iff (by decide)).mp
          ((Subgroup.orderOf_coe y).trans hy_ord2)
      exact hyx (Subtype.ext (hy_val.trans hx_val.symm))
    · exact absurd (by simpa using hcardH : Nat.card H = 8) hlt8.ne
  have hmeas_q8 : ∀ H ∈ nontrivialCyclicSubgroups (QuaternionGroup 2),
      H.chermakDelgadoMeasure = 16 := by
    intro H hH
    let e : QuaternionGroup 2 × (Fin 0 → Multiplicative (ZMod 2)) ≃* QuaternionGroup 2 :=
      { toFun := Prod.fst
        invFun := fun q ↦ (q, 1)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hK := (map_mem_nontrivialCyclicSubgroups_iff e.symm).mpr hH
    rw [← Subgroup.chermakDelgadoMeasure_map_mulEquiv e.symm H,
      chermakDelgadoMeasure_quaternion_two_prod 0 hK]
    decide
  have hmax_q8 : Group.maxChermakDelgadoMeasure (QuaternionGroup 2) = 16 := by
    obtain ⟨M, hM⟩ := Group.exists_chermakDelgadoMeasure_eq_max (QuaternionGroup 2)
    have hM_le16 : M.chermakDelgadoMeasure ≤ 16 := by
      have hcard_le : Nat.card M ≤ 8 := hcard ▸ Subgroup.card_le_card_group M
      have hcent_le : Nat.card ↥(Subgroup.centralizer (M : Set (QuaternionGroup 2))) ≤ 8 :=
        hcard ▸ Subgroup.card_le_card_group _
      rw [Subgroup.chermakDelgadoMeasure_def]
      by_cases htop : M = ⊤
      · subst htop
        rw [Subgroup.card_top, hcard, Subgroup.coe_top, Subgroup.centralizer_univ,
          QuaternionGroup.natCard_center le_rfl]
      · have hlt8 : Nat.card M < 8 := by
          rw [← hcard]
          simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr htop)
        by_cases hbot : M = ⊥
        · subst hbot
          rw [Subgroup.card_bot, one_mul, Subgroup.coe_bot,
            Subgroup.centralizer_eq_top_iff_subset.mpr
              (Set.singleton_subset_iff.mpr (Subgroup.one_mem _)),
            Subgroup.card_top, hcard]
          decide
        · have hdvd8 : Nat.card M ∣ 2 ^ 3 := by
            rw [show (2 ^ 3 : ℕ) = 8 by decide, ← hcard]
            exact Subgroup.card_subgroup_dvd_card M
          have hle4 : Nat.card M ≤ 4 := by
            obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd8
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
            · exact absurd (Subgroup.card_eq_one.mp (by simpa using hk)) hbot
            · norm_num [hk]
            · norm_num [hk]
            · exact absurd (by simpa using hk : Nat.card M = 8) hlt8.ne
          by_cases hcent_top : Subgroup.centralizer (M : Set (QuaternionGroup 2)) = ⊤
          · have hle_Z : M ≤ Subgroup.center (QuaternionGroup 2) := by
              intro x hx
              rw [Subgroup.mem_center_iff]
              intro y
              have hy : y ∈ Subgroup.centralizer (M : Set (QuaternionGroup 2)) :=
                hcent_top.symm ▸ Subgroup.mem_top y
              exact (Subgroup.mem_centralizer_iff.mp hy x hx).symm
            have hM_le2 : Nat.card M ≤ 2 :=
              (Subgroup.card_le_of_le hle_Z).trans_eq (QuaternionGroup.natCard_center le_rfl)
            calc Nat.card M * Nat.card ↥(Subgroup.centralizer (M : Set (QuaternionGroup 2)))
                ≤ 2 * 8 := Nat.mul_le_mul hM_le2 hcent_le
              _ = 16 := by decide
          · have hcent_lt8 :
                Nat.card ↥(Subgroup.centralizer (M : Set (QuaternionGroup 2))) < 8 := by
              rw [← hcard]
              simpa only [Subgroup.card_top] using
                Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hcent_top)
            have hcent_dvd8 :
                Nat.card ↥(Subgroup.centralizer (M : Set (QuaternionGroup 2))) ∣ 2 ^ 3 := by
              rw [show (2 ^ 3 : ℕ) = 8 by decide, ← hcard]
              exact Subgroup.card_subgroup_dvd_card _
            have hcent_le4 :
                Nat.card ↥(Subgroup.centralizer (M : Set (QuaternionGroup 2))) ≤ 4 := by
              obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcent_dvd8
              rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
              · simp [hk]
              · norm_num [hk]
              · norm_num [hk]
              · exact absurd (by simpa using hk :
                  Nat.card ↥(Subgroup.centralizer (M : Set (QuaternionGroup 2))) = 8)
                  hcent_lt8.ne
            exact Nat.mul_le_mul hle4 hcent_le4
    obtain ⟨H, hH⟩ := nontrivialCyclicSubgroups_nonempty (QuaternionGroup 2)
    have h16_le : 16 ≤ Group.maxChermakDelgadoMeasure (QuaternionGroup 2) :=
      (hmeas_q8 H hH).symm ▸ Group.chermakDelgadoMeasure_le_max H
    exact le_antisymm (hM ▸ hM_le16) h16_le
  refine ⟨hnt, inferInstance, chermakDelgadoMeasure_const_quaternion_two.1, ?_, ?_⟩
  · intro H₁ h₁ H₂ h₂
    rw [hmeas_q8 H₁ h₁, hmeas_q8 H₂ h₂, hmax_q8]
    exact ⟨rfl, rfl⟩
  · intro H₁ h₁ H₂ h₂
    rw [mem_nontrivialAbelianSubgroups_iff] at h₁ h₂
    have hc₁ : H₁ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2) :=
      mem_nontrivialCyclicSubgroups_iff.mpr ⟨h₁.1, hab_cyc H₁ h₁.2⟩
    have hc₂ : H₂ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2) :=
      mem_nontrivialCyclicSubgroups_iff.mpr ⟨h₂.1, hab_cyc H₂ h₂.2⟩
    rw [hmeas_q8 H₁ hc₁, hmeas_q8 H₂ hc₂]

end ConverseWitnesses

end Papers.arxiv_2408_16781
