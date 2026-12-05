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

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import Papers.arxiv_2408_16781.MainTheorem

import PaperLib.GroupTheory.SpecificGroups.Quaternion

/-!
# Abelian Characterization and the Family $Q_8 \times C_2^n$ (`arXiv:2408.16781`, Section 1)

Formalization of the abelian characterization and the infinite non-abelian family
$Q_8 \times C_2^n$ following the main theorem of Marius Tărnăuceanu, "A result on the
Chermak-Delgado measure of a finite group" (`arXiv:2408.16781`, Section 1):

1. **Abelian characterization**: a finite abelian group has constant Chermak–Delgado measure on
   $C(G)^*$ if and only if it is an elementary abelian $p$-group for some prime $p$.
2. **Infinite family $Q_8 \times C_2^n$**: for every $n \in \mathbb{N}$, the group
   `QuaternionGroup 2 × (Fin n → Multiplicative (ZMod 2))` is non-abelian of order $2^{n+3}$ and
   every subgroup $H \in C(G)^*$ has Chermak–Delgado measure $2^{n+4}$; specialized to $Q_8$
   ($n = 0$, order $8$, measure $16$) and $Q_8 \times C_2$ ($n = 1$, order $16$, measure $32$).

## Main declarations

- `Papers.arxiv_2408_16781.isElementaryAbelianPGroup_of_chermakDelgadoMeasure_const_of_isPGroup`,
  `Papers.arxiv_2408_16781.exists_prime_isElementaryAbelianPGroup_of_chermakDelgadoMeasure_const`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_of_isElementaryAbelianPGroup`, and
  `chermakDelgadoMeasure_const_iff_exists_prime_isElementaryAbelianPGroup`:
  characterization of finite abelian groups with constant measure on $C(G)^*$.
- `Papers.arxiv_2408_16781.not_isMulCommutative_quaternion_two_prod`,
  `Papers.arxiv_2408_16781.natCard_quaternion_two_prod`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_quaternion_two_prod`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_quaternion_two_prod`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_of_mulEquiv`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_quaternion_two`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_quaternion_two_prod_zmod_two`:
  the non-abelian family $Q_8 \times C_2^n$ ($n \in \mathbb{N}$) and specializations $Q_8$,
  $Q_8 \times C_2$.

## Source correspondence

- `main.tex` (Section 1, line 77):
  - Abelian case (`Group.IsElementaryAbelianPGroup`):
    `chermakDelgadoMeasure_const_iff_exists_prime_isElementaryAbelianPGroup`
    (in `Papers.arxiv_2408_16781`).
  - Infinite family $Q_8 \times C_2^n$ and $Q_8, Q_8 \times C_2$:
    `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_quaternion_two_prod`,
    `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_quaternion_two`,
    `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_quaternion_two_prod_zmod_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_16781

/-! ### 1. Abelian Characterization -/

section Abelian

private lemma subgroup_eq_zpowers_of_isCyclic {G : Type*} [Group G] {H : Subgroup G}
    (hcyc : IsCyclic H) : ∃ g : G, g ∈ H ∧ H = Subgroup.zpowers g := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := H)
  refine ⟨x.1, x.2, le_antisymm (fun y hy ↦ ?_) (Subgroup.zpowers_le.mpr x.2)⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx ⟨y, hy⟩)
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩

/-- A finite abelian $p$-group (for prime $p$) with constant Chermak–Delgado measure on $C(G)^*$
is an elementary abelian $p$-group. -/
theorem isElementaryAbelianPGroup_of_chermakDelgadoMeasure_const_of_isPGroup
    {G : Type*} [Group G] [Finite G] [IsMulCommutative G] {p : ℕ} (hp : p.Prime)
    (hP : IsPGroup p G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    Group.IsElementaryAbelianPGroup p G := by
  refine (Group.isElementaryAbelianPGroup_iff).mpr ⟨inferInstance, fun g ↦ ?_⟩
  exact pow_prime_eq_one_of_mem_center_of_chermakDelgadoMeasure_const hp hP hconst
    (Subgroup.center_eq_top (G := G) ▸ Subgroup.mem_top g)

/-- Every finite abelian group whose nontrivial cyclic subgroups have constant Chermak–Delgado
measure is an elementary abelian $p$-group for some prime $p$. -/
theorem exists_prime_isElementaryAbelianPGroup_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] [IsMulCommutative G]
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    ∃ p : ℕ, p.Prime ∧ Group.IsElementaryAbelianPGroup p G := by
  obtain ⟨p, hp, hP⟩ := exists_prime_isPGroup_of_chermakDelgadoMeasure_const hconst
  exact ⟨p, hp, isElementaryAbelianPGroup_of_chermakDelgadoMeasure_const_of_isPGroup hp hP hconst⟩

/-- In any elementary abelian $p$-group ($p$ prime), every nontrivial cyclic subgroup has
Chermak–Delgado measure $p \cdot \mathrm{Nat.card}\; G$, so $m_G$ is constant on $C(G)^*$. -/
theorem chermakDelgadoMeasure_const_of_isElementaryAbelianPGroup
    {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hEA : Group.IsElementaryAbelianPGroup p G) :
    ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := by
  have : Fact p.Prime := ⟨hp⟩
  have hcomm := (Group.isElementaryAbelianPGroup_iff.mp hEA).1
  have hpow := (Group.isElementaryAbelianPGroup_iff.mp hEA).2
  have hmeas : ∀ H ∈ nontrivialCyclicSubgroups G, H.chermakDelgadoMeasure = p * Nat.card G := by
    intro H hH
    rw [mem_nontrivialCyclicSubgroups_iff] at hH
    obtain ⟨g, _, rfl⟩ := subgroup_eq_zpowers_of_isCyclic hH.2
    have hg1 : g ≠ 1 := fun h1 ↦ hH.1 (by rw [h1, Subgroup.zpowers_one_eq_bot])
    have hcent : Subgroup.centralizer (Subgroup.zpowers g : Set G) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr
        (le_top.trans (Subgroup.center_eq_top (G := G)).ge)
    rw [Subgroup.chermakDelgadoMeasure_def, hcent, Subgroup.card_top, Nat.card_zpowers,
      orderOf_eq_prime (hpow g) hg1]
  intro H₁ hH₁ H₂ hH₂
  rw [hmeas H₁ hH₁, hmeas H₂ hH₂]

/-- A finite abelian group has constant Chermak–Delgado measure on $C(G)^*$ if and only if it is
an elementary abelian $p$-group for some prime $p$. -/
theorem chermakDelgadoMeasure_const_iff_exists_prime_isElementaryAbelianPGroup
    {G : Type*} [Group G] [Finite G] [IsMulCommutative G] :
    (∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) ↔
      ∃ p : ℕ, p.Prime ∧ Group.IsElementaryAbelianPGroup p G :=
  ⟨exists_prime_isElementaryAbelianPGroup_of_chermakDelgadoMeasure_const,
    fun ⟨_, hp, hEA⟩ ↦ chermakDelgadoMeasure_const_of_isElementaryAbelianPGroup hp hEA⟩

end Abelian

/-! ### 2. The Infinite Non-Abelian Family $Q_8 \times C_2^n$ -/

section QuaternionFamily

private lemma quaternion_two_cases (q : QuaternionGroup 2) :
    q = 1 ∨ q = QuaternionGroup.a 2 ∨
      (q ^ 4 = 1 ∧ q ^ 2 ≠ 1 ∧ ∃ r : QuaternionGroup 2, r * q ≠ q * r) := by
  rcases q with i | i <;> fin_cases i
  · exact Or.inl rfl
  · refine Or.inr (Or.inr ⟨by decide, by decide, QuaternionGroup.xa 0, by decide⟩)
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨by decide, by decide, QuaternionGroup.xa 0, by decide⟩)
  · refine Or.inr (Or.inr ⟨by decide, by decide, QuaternionGroup.a 1, by decide⟩)
  · refine Or.inr (Or.inr ⟨by decide, by decide, QuaternionGroup.a 1, by decide⟩)
  · refine Or.inr (Or.inr ⟨by decide, by decide, QuaternionGroup.a 1, by decide⟩)
  · refine Or.inr (Or.inr ⟨by decide, by decide, QuaternionGroup.a 1, by decide⟩)

private lemma natCard_centralizer_quaternion_two_of_ne {q : QuaternionGroup 2}
    (hq1 : q ≠ 1) (hqa : q ≠ QuaternionGroup.a 2) :
    orderOf q = 4 ∧ Nat.card ↥(Subgroup.centralizer ({q} : Set (QuaternionGroup 2))) = 4 := by
  rcases quaternion_two_cases q with rfl | rfl | ⟨hpow4, hpow2, r, hr⟩
  · exact absurd rfl hq1
  · exact absurd rfl hqa
  · have hord : orderOf q = 4 := by
      have h1 : ¬ q ^ 2 ^ 1 = 1 := by simpa using hpow2
      have h2 : q ^ 2 ^ 2 = 1 := by simpa using hpow4
      simpa using orderOf_eq_prime_pow h1 h2
    let C := Subgroup.centralizer ({q} : Set (QuaternionGroup 2))
    have hle : Subgroup.zpowers q ≤ C :=
      Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    have hdvd : 4 ∣ Nat.card C := by
      rw [← hord, ← Nat.card_zpowers]
      exact Subgroup.card_dvd_of_le hle
    have hne_top : C ≠ ⊤ := fun htop ↦ by
      have hrC : r ∈ C := htop.symm ▸ Subgroup.mem_top r
      exact hr (Subgroup.mem_centralizer_singleton_iff.mp hrC)
    have hlt : Nat.card C < 8 := by
      have hcard_q8 : Nat.card (QuaternionGroup 2) = 8 := by
        rw [QuaternionGroup.nat_card]
      rw [← hcard_q8]
      simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hne_top)
    have hpos : 0 < Nat.card C := Nat.card_pos
    obtain ⟨m, hm⟩ := hdvd
    have hm1 : m = 1 := by omega
    exact ⟨hord, by rw [hm, hm1, mul_one]⟩

/-- For every $n \in \mathbb{N}$, $Q_8 \times C_2^n$ is non-abelian. -/
theorem not_isMulCommutative_quaternion_two_prod (n : ℕ) :
    ¬ IsMulCommutative (QuaternionGroup 2 × (Fin n → Multiplicative (ZMod 2))) := by
  intro hcomm
  have hq : QuaternionGroup.a (1 : ZMod (2 * 2)) * QuaternionGroup.xa (0 : ZMod (2 * 2)) =
      QuaternionGroup.xa (0 : ZMod (2 * 2)) * QuaternionGroup.a (1 : ZMod (2 * 2)) :=
    congrArg Prod.fst (hcomm.is_comm.comm
      (QuaternionGroup.a (1 : ZMod (2 * 2)), (1 : Fin n → Multiplicative (ZMod 2)))
      (QuaternionGroup.xa (0 : ZMod (2 * 2)), (1 : Fin n → Multiplicative (ZMod 2))))
  exact absurd hq (by decide)

/-- For every $n \in \mathbb{N}$, $\lvert Q_8 \times C_2^n \rvert = 2^{n+3}$. -/
theorem natCard_quaternion_two_prod (n : ℕ) :
    Nat.card (QuaternionGroup 2 × (Fin n → Multiplicative (ZMod 2))) = 2 ^ (n + 3) := by
  rw [Nat.card_prod, QuaternionGroup.nat_card 2, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, show (4 * 2 : ℕ) = 2 ^ 3 by decide, ← pow_add, add_comm]

private lemma elem_sq_eq_one_fin_zmod_two (n : ℕ) (v : Fin n → Multiplicative (ZMod 2)) :
    v ^ 2 = 1 := by
  funext i
  apply Multiplicative.toAdd.injective
  change (2 : ℕ) • Multiplicative.toAdd (v i) = 0
  rw [nsmul_eq_mul]
  exact mul_eq_zero_of_left (by decide : (2 : ZMod 2) = 0) _

private def centralizer_zpowers_prod_equiv {G A : Type*} [Group G] [Group A]
    [IsMulCommutative A] (q : G) (v : A) :
    ↥(Subgroup.centralizer (Subgroup.zpowers (q, v) : Set (G × A))) ≃
      ↥(Subgroup.centralizer ({q} : Set G)) × A :=
  { toFun := fun ⟨⟨q', v'⟩, h⟩ ↦
      (⟨q', Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Prod.fst
          (Subgroup.mem_centralizer_iff.mp h (q, v) (Subgroup.mem_zpowers (q, v)))).symm⟩, v')
    invFun := fun ⟨⟨q', hq'⟩, v'⟩ ↦
      ⟨(q', v'), Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        refine Commute.zpow_left (Prod.ext ?_ (mul_comm' v v')) k
        exact (Subgroup.mem_centralizer_singleton_iff.mp hq').symm⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- For every $n \in \mathbb{N}$, every nontrivial cyclic subgroup of $Q_8 \times C_2^n$ has
Chermak–Delgado measure $2^{n+4}$. -/
theorem chermakDelgadoMeasure_quaternion_two_prod (n : ℕ)
    {H : Subgroup (QuaternionGroup 2 × (Fin n → Multiplicative (ZMod 2)))}
    (hH : H ∈ nontrivialCyclicSubgroups (QuaternionGroup 2 × (Fin n → Multiplicative (ZMod 2)))) :
    H.chermakDelgadoMeasure = 2 ^ (n + 4) := by
  rw [mem_nontrivialCyclicSubgroups_iff] at hH
  obtain ⟨⟨q, v⟩, _, rfl⟩ := subgroup_eq_zpowers_of_isCyclic hH.2
  have hne : (q, v) ≠ 1 := fun h1 ↦ hH.1 (by rw [h1, Subgroup.zpowers_one_eq_bot])
  have hv_sq : v ^ 2 = 1 := elem_sq_eq_one_fin_zmod_two n v
  have hcard_fin : Nat.card (Fin n → Multiplicative (ZMod 2)) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcent_card :
      Nat.card ↥(Subgroup.centralizer
        (Subgroup.zpowers (q, v) : Set (QuaternionGroup 2 × (Fin n → Multiplicative (ZMod 2))))) =
        Nat.card ↥(Subgroup.centralizer ({q} : Set (QuaternionGroup 2))) * 2 ^ n := by
    rw [Nat.card_congr (centralizer_zpowers_prod_equiv q v), Nat.card_prod, hcard_fin]
  have hcent_top : ∀ {z : QuaternionGroup 2}, z = 1 ∨ z = QuaternionGroup.a 2 →
      Nat.card ↥(Subgroup.centralizer ({z} : Set (QuaternionGroup 2))) = 8 := by
    intro z hz
    have hz_cent : z ∈ Subgroup.center (QuaternionGroup 2) := by
      rw [QuaternionGroup.center_eq_zpowers_a le_rfl]
      rcases hz with rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
    have htop : Subgroup.centralizer ({z} : Set (QuaternionGroup 2)) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hz_cent)
    rw [htop, Subgroup.card_top, QuaternionGroup.nat_card]
  rw [Subgroup.chermakDelgadoMeasure_def, Nat.card_zpowers, Prod.orderOf, hcent_card]
  by_cases hq1 : q = 1
  · subst hq1
    have hv1 : v ≠ 1 := fun hv ↦ hne (Prod.ext rfl hv)
    have hord_v : orderOf v = 2 := orderOf_eq_prime hv_sq hv1
    rw [orderOf_one, hord_v, Nat.lcm_one_left, hcent_top (Or.inl rfl)]
    ring
  · by_cases hqa : q = QuaternionGroup.a 2
    · subst hqa
      have hord_q : orderOf (QuaternionGroup.a (2 : ZMod (2 * 2))) = 2 :=
        orderOf_eq_prime (by decide) (by decide)
      have hv_dvd : orderOf v ∣ 2 := orderOf_dvd_of_pow_eq_one hv_sq
      have hord_lcm : Nat.lcm (orderOf (QuaternionGroup.a (2 : ZMod (2 * 2)))) (orderOf v) = 2 := by
        rw [hord_q]
        exact Nat.lcm_eq_left hv_dvd
      rw [hord_lcm, hcent_top (Or.inr rfl)]
      ring
    · obtain ⟨hord_q, hcent_q⟩ := natCard_centralizer_quaternion_two_of_ne hq1 hqa
      have hv_dvd4 : orderOf v ∣ 4 := (orderOf_dvd_of_pow_eq_one hv_sq).trans (by decide)
      have hord_lcm : Nat.lcm (orderOf q) (orderOf v) = 4 := by
        rw [hord_q]
        exact Nat.lcm_eq_left hv_dvd4
      rw [hord_lcm, hcent_q]
      ring

/-- For every $n \in \mathbb{N}$, $Q_8 \times C_2^n$ satisfies the constant Chermak–Delgado measure
hypothesis on $C(G)^*$. -/
theorem chermakDelgadoMeasure_const_quaternion_two_prod (n : ℕ) :
    ∀ H₁ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2 × (Fin n → Multiplicative (ZMod 2))),
      ∀ H₂ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2 × (Fin n → Multiplicative (ZMod 2))),
        H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := by
  intro H₁ hH₁ H₂ hH₂
  rw [chermakDelgadoMeasure_quaternion_two_prod n hH₁,
    chermakDelgadoMeasure_quaternion_two_prod n hH₂]

/-- Group isomorphisms preserve constancy of the Chermak–Delgado measure on $C(G)^*$. -/
theorem chermakDelgadoMeasure_const_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G')
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    ∀ K₁ ∈ nontrivialCyclicSubgroups G', ∀ K₂ ∈ nontrivialCyclicSubgroups G',
      K₁.chermakDelgadoMeasure = K₂.chermakDelgadoMeasure := by
  intro K₁ hK₁ K₂ hK₂
  let H₁ : Subgroup G := K₁.map e.symm.toMonoidHom
  let H₂ : Subgroup G := K₂.map e.symm.toMonoidHom
  have hH₁ : H₁ ∈ nontrivialCyclicSubgroups G :=
    (map_mem_nontrivialCyclicSubgroups_iff e.symm).mpr hK₁
  have hH₂ : H₂ ∈ nontrivialCyclicSubgroups G :=
    (map_mem_nontrivialCyclicSubgroups_iff e.symm).mpr hK₂
  rw [← Subgroup.chermakDelgadoMeasure_map_mulEquiv e.symm K₁,
    ← Subgroup.chermakDelgadoMeasure_map_mulEquiv e.symm K₂]
  exact hconst H₁ hH₁ H₂ hH₂

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) of order $8$ is non-abelian and has constant
Chermak–Delgado measure on $C(Q_8)^*$. -/
theorem chermakDelgadoMeasure_const_quaternion_two :
    ¬ IsMulCommutative (QuaternionGroup 2) ∧
      Nat.card (QuaternionGroup 2) = 8 ∧
      ∀ H₁ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2),
        ∀ H₂ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2),
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := by
  refine ⟨fun hc ↦ not_isMulCommutative_quaternion_two_prod 0 ?_, ?_, ?_⟩
  · refine ⟨⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Prod.ext (hc.is_comm.comm a₁ a₂) ?_⟩⟩
    exact Subsingleton.elim _ _
  · rw [QuaternionGroup.nat_card]
  · let e : QuaternionGroup 2 × (Fin 0 → Multiplicative (ZMod 2)) ≃* QuaternionGroup 2 :=
      { toFun := Prod.fst
        invFun := fun q ↦ (q, 1)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact chermakDelgadoMeasure_const_of_mulEquiv e
      (chermakDelgadoMeasure_const_quaternion_two_prod 0)

/-- The direct product $Q_8 \times C_2$ (`QuaternionGroup 2 × Multiplicative (ZMod 2)`) of order
$16$ is non-abelian and has constant Chermak–Delgado measure on $C(Q_8 \times C_2)^*$. -/
theorem chermakDelgadoMeasure_const_quaternion_two_prod_zmod_two :
    ¬ IsMulCommutative (QuaternionGroup 2 × Multiplicative (ZMod 2)) ∧
      Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 2)) = 16 ∧
      ∀ H₁ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2 × Multiplicative (ZMod 2)),
        ∀ H₂ ∈ nontrivialCyclicSubgroups (QuaternionGroup 2 × Multiplicative (ZMod 2)),
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := by
  let e : QuaternionGroup 2 × (Fin 1 → Multiplicative (ZMod 2)) ≃*
      QuaternionGroup 2 × Multiplicative (ZMod 2) :=
    { toFun := fun ⟨q, f⟩ ↦ (q, f 0)
      invFun := fun ⟨q, x⟩ ↦ (q, fun _ ↦ x)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨fun hc ↦ not_isMulCommutative_quaternion_two_prod 1 ?_, ?_, ?_⟩
  · exact ⟨⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, hc.is_comm.comm])⟩⟩
  · rw [← Nat.card_congr e.toEquiv, natCard_quaternion_two_prod 1]
    decide
  · exact chermakDelgadoMeasure_const_of_mulEquiv e
      (chermakDelgadoMeasure_const_quaternion_two_prod 1)

end QuaternionFamily

end Papers.arxiv_2408_16781
