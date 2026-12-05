module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, Carmine Monetta, "On
   neighborhoods in the enhanced power graph associated with a finite group", arXiv:2408.16545,
   https://arxiv.org/abs/2408.16545. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16545.Defs
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.OddCyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Classification and Neighborhood Bounds for Maximal-Cyclic `p`-Groups

This module formalizes the classification of finite nonabelian `p`-groups with a cyclic maximal
subgroup and computes or bounds the exponent and maximum closed cyclic neighborhood size `n_G`
across the four resulting families — dihedral `2`-groups, generalized quaternion groups, modular
`p`-groups, and semidihedral `2`-groups — together with a counterexample on `S_16` to an
overstated intermediate neighborhood claim, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_16545.classification_nonabelian_cyclic_maximal`: classification of finite
  nonabelian `p`-groups of order `p ^ (α + 1)` admitting a cyclic subgroup of order `p ^ α`.
- `Papers.arxiv_2408_16545.exponent_dihedralGroup_two_pow`,
  `Papers.arxiv_2408_16545.exponent_dihedralGroup_one`, and
  `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_dihedralGroup_two_pow`: exponent and
  equality `n_G = exp(G)` for every dihedral `2`-group `DihedralGroup (2 ^ α)`.
- `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_quaternionGroup_two_pow`:
  `n_G = 2 ^ (α + 1) > exp(G)` for generalized quaternion groups `QuaternionGroup (2 ^ (α - 1))`.
- `Papers.arxiv_2408_16545.le_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup` and
  `Papers.arxiv_2408_16545.exponent_lt_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup`:
  explicit lower bound `p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤ n_G` and strict inequality
  `exp(G) < n_G` for modular `p`-groups `ModularMaximalCyclicGroup p (α - 2)`.
- `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_semidihedralGroup` and
  `Papers.arxiv_2408_16545.exponent_lt_maxCyclicNeighborhoodSize_semidihedralGroup`: exact
  value `n_G = 2 ^ (k + 4) - 2 ^ (k + 3) + 2 ^ (k + 2)` and strict inequality `exp(G) < n_G` for
  semidihedral `2`-groups `SemidihedralGroup k`.
- `Papers.arxiv_2408_16545.counterexample_semidihedral_yx_neighborhood`: concrete witness on
  `SemidihedralGroup 0` (order `16`) showing `|I_C(y * x)| = 4 < 8 = exp(S_16)` whereas
  `|I_C((y * x) ^ 2)| = 12 > 8`.

## Source correspondence

Formalized from Mark L. Lewis and Carmine Monetta, *On neighborhoods in the enhanced power graph
associated with a finite group* (`arXiv:2408.16545`), subsection on nonabelian `p`-groups:

- Classification theorem (`thm:class`), extended in part (iii) to `3 ≤ α` (covering `α = 3`,
  order `16`, where all four families already occur).
- Exponent and closed cyclic neighborhood calculations for `D_{2^{α+1}}`, `Q_{2^{α+1}}`,
  `M_{p^{α+1}}`, and `S_{2^{α+1}}` used in the proof of Proposition `pro:maxcyc`.
- Witness refuting the proof step `|I_C(yx)| > exp(G)` for `S_{2^{α+1}}` while confirming the
  repaired step `|I_C((yx)^2)| > exp(G)`.
-/

namespace Papers.arxiv_2408_16545

public section

/-! ### Classification of nonabelian `p`-groups with a cyclic maximal subgroup -/

section Classification

private lemma isMulCommutative_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsMulCommutative G := by
  obtain ⟨g, hg⟩ := ‹IsCyclic G›
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := hg x
  obtain ⟨b, rfl⟩ := hg y
  rw [← zpow_add, add_comm, zpow_add]

private lemma not_isMulCommutative_of_mulEquiv_prod {G H K : Type*} [Group G] [CommGroup H]
    [CommGroup K] (hnc : ¬ IsMulCommutative G) (e : G ≃* H × K) : False :=
  hnc ⟨⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Classification of finite nonabelian `p`-groups of order `p ^ (α + 1)` admitting a cyclic
subgroup of order `p ^ α`: odd primes yield only `ModularMaximalCyclicGroup p (α - 2)` (`2 ≤ α`),
order `8` yields `DihedralGroup 4` or `QuaternionGroup 2`, and `p = 2`, `3 ≤ α` yields one of the
four maximal-cyclic `2`-group families. -/
theorem classification_nonabelian_cyclic_maximal {G : Type*} [Group G] {p α : ℕ}
    (hp : p.Prime) (hnc : ¬ IsMulCommutative G) (hcard : Nat.card G = p ^ (α + 1))
    (hcyc : ∃ A : Subgroup G, IsCyclic A ∧ Nat.card A = p ^ α) :
    (p ≠ 2 → 2 ≤ α ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (α - 2))) ∧
      (p = 2 → α = 2 →
        Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2)) ∧
      (p = 2 → 3 ≤ α →
        Nonempty (G ≃* ModularMaximalCyclicGroup 2 (α - 2)) ∨
          Nonempty (G ≃* DihedralGroup (2 ^ α)) ∨
          Nonempty (G ≃* QuaternionGroup (2 ^ (α - 1))) ∨
          Nonempty (G ≃* SemidihedralGroup (α - 3))) := by
  obtain ⟨A, hA_cyc, hA_card⟩ := hcyc
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hA_idx : A.index = p := by
    have hmul := A.card_mul_index
    rw [hA_card, hcard, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos α) hmul
  refine ⟨?_, ?_, ?_⟩
  · intro hp2
    have hncyc : ¬ IsCyclic G := fun _ ↦ hnc isMulCommutative_of_isCyclic
    rcases IsPGroup.nonempty_mulEquiv_of_card_odd_prime_pow_of_index_eq
        hp hp2 hcard hncyc hA_idx with hP | ⟨h3, hM⟩
    · obtain ⟨e⟩ := hP
      exact (not_isMulCommutative_of_mulEquiv_prod hnc e).elim
    · exact ⟨by omega, (show α + 1 - 3 = α - 2 by omega) ▸ hM⟩
  · rintro rfl rfl
    have hncyc : ¬ IsCyclic G := fun _ ↦ hnc isMulCommutative_of_isCyclic
    rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hncyc hA_idx with
      hP | ⟨h4, _⟩ | ⟨_, hD⟩ | ⟨_, hQ⟩ | ⟨h4, _⟩
    · obtain ⟨e⟩ := hP
      exact (not_isMulCommutative_of_mulEquiv_prod hnc e).elim
    · omega
    · exact Or.inl hD
    · exact Or.inr hQ
    · omega
  · rintro rfl hα
    have hncyc : ¬ IsCyclic G := fun _ ↦ hnc isMulCommutative_of_isCyclic
    rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hncyc hA_idx with
      hP | ⟨_, hM⟩ | ⟨_, hD⟩ | ⟨_, hQ⟩ | ⟨_, hS⟩
    · obtain ⟨e⟩ := hP
      exact (not_isMulCommutative_of_mulEquiv_prod hnc e).elim
    · exact Or.inl ((show α + 1 - 3 = α - 2 by omega) ▸ hM)
    · exact Or.inr (Or.inl ((show α + 1 - 1 = α by omega) ▸ hD))
    · exact Or.inr (Or.inr (Or.inl ((show α + 1 - 2 = α - 1 by omega) ▸ hQ)))
    · exact Or.inr (Or.inr (Or.inr ((show α + 1 - 4 = α - 3 by omega) ▸ hS)))

end Classification

/-! ### Dihedral `2`-groups `DihedralGroup (2 ^ α)` -/

section DihedralTwoPow

/-- For `1 ≤ α`, the exponent of `DihedralGroup (2 ^ α)` equals `2 ^ α`. -/
theorem exponent_dihedralGroup_two_pow {α : ℕ} (hα : 1 ≤ α) :
    Monoid.exponent (DihedralGroup (2 ^ α)) = 2 ^ α := by
  rw [DihedralGroup.exponent]
  exact Nat.lcm_eq_left (dvd_pow_self 2 (by omega))

/-- The exponent of `DihedralGroup 1` equals `2`. -/
theorem exponent_dihedralGroup_one :
    Monoid.exponent (DihedralGroup 1) = 2 := by
  rw [DihedralGroup.exponent]; decide

private lemma cyclicNeighborhood_dihedral_sr_subset {n : ℕ} (i : ZMod n) :
    cyclicNeighborhood (DihedralGroup.sr i) ⊆ {1, DihedralGroup.sr i} := by
  intro y hy
  obtain ⟨z, hzs, hzy⟩ := mem_cyclicNeighborhood_iff_exists_zpowers.mp hy
  cases z with
  | r j =>
    exact (TauCeti.sr_notMem_dihedralRotations i
      (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations j) hzs)).elim
  | sr j =>
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hzs with h1 | hEq
    · exact (TauCeti.dihedralSr_ne_one i h1).elim
    · rw [← hEq] at hzy
      rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hzy with rfl | rfl
      · exact Set.mem_insert 1 _
      · exact Set.mem_insert_of_mem 1 (Set.mem_singleton _)

private lemma cyclicNeighborhood_dihedral_r_subset {n : ℕ} {i : ZMod n}
    (hi : DihedralGroup.r i ≠ 1) :
    cyclicNeighborhood (DihedralGroup.r i) ⊆ (TauCeti.dihedralRotations n : Set _) := by
  intro y hy
  obtain ⟨z, hzr, hzy⟩ := mem_cyclicNeighborhood_iff_exists_zpowers.mp hy
  cases z with
  | r j => exact Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations j) hzy
  | sr j =>
    exact (hi (TauCeti.eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr
      (TauCeti.r_mem_dihedralRotations i) hzr)).elim

/-- For every `α : ℕ`, the maximum closed cyclic neighborhood size of `DihedralGroup (2 ^ α)`
equals its exponent. -/
theorem maxCyclicNeighborhoodSize_dihedralGroup_two_pow (α : ℕ) :
    maxCyclicNeighborhoodSize (DihedralGroup (2 ^ α)) =
      Monoid.exponent (DihedralGroup (2 ^ α)) := by
  have : NeZero (2 ^ α) := ⟨pow_ne_zero α (by decide)⟩
  have hP : IsPGroup 2 (DihedralGroup (2 ^ α)) :=
    IsPGroup.of_card (n := α + 1) (by rw [DihedralGroup.nat_card, pow_succ'])
  apply le_antisymm _ (exponent_le_maxCyclicNeighborhoodSize Nat.prime_two hP)
  cases α with
  | zero =>
    rw [pow_zero, exponent_dihedralGroup_one]
    exact (maxCyclicNeighborhoodSize_le_natCard (G := DihedralGroup 1)).trans_eq
      (by rw [DihedralGroup.nat_card])
  | succ m =>
    rw [exponent_dihedralGroup_two_pow (Nat.succ_le_succ (Nat.zero_le m))]
    refine maxCyclicNeighborhoodSize_le_iff.mpr fun x hx ↦ ?_
    cases x with
    | r i =>
      calc
        (cyclicNeighborhood (DihedralGroup.r i)).ncard
            ≤ (TauCeti.dihedralRotations (2 ^ (m + 1)) : Set _).ncard :=
          Set.ncard_le_ncard (cyclicNeighborhood_dihedral_r_subset hx) (Set.toFinite _)
        _ = Nat.card (TauCeti.dihedralRotations (2 ^ (m + 1))) := (Nat.card_coe_set_eq _).symm
        _ = 2 ^ (m + 1) := TauCeti.card_dihedralRotations (2 ^ (m + 1))
    | sr i =>
      have h2 : 2 ≤ 2 ^ (m + 1) :=
        (pow_succ' 2 m).symm ▸ Nat.le_mul_of_pos_right 2 (pow_pos (by decide) m)
      calc
        (cyclicNeighborhood (DihedralGroup.sr i)).ncard
            ≤ ({(1 : DihedralGroup (2 ^ (m + 1))), DihedralGroup.sr i} : Set _).ncard :=
          Set.ncard_le_ncard (cyclicNeighborhood_dihedral_sr_subset i) (Set.toFinite _)
        _ = 2 := Set.ncard_pair (TauCeti.dihedralSr_ne_one i).symm
        _ ≤ 2 ^ (m + 1) := h2

end DihedralTwoPow

/-! ### Generalized quaternion groups `QuaternionGroup (2 ^ (α - 1))` -/

section QuaternionTwoPow

/-- For `2 ≤ α`, the exponent of `QuaternionGroup (2 ^ (α - 1))` equals `2 ^ α`. -/
theorem exponent_quaternionGroup_two_pow {α : ℕ} (hα : 2 ≤ α) :
    Monoid.exponent (QuaternionGroup (2 ^ (α - 1))) = 2 ^ α := by
  rw [QuaternionGroup.exponent]
  have hlcm : lcm (2 ^ (α - 1)) 2 = 2 ^ (α - 1) :=
    Nat.lcm_eq_left (dvd_pow_self 2 (by omega))
  rw [hlcm, ← pow_succ', Nat.sub_add_cancel (by omega)]

/-- For `2 ≤ α`, the maximum closed cyclic neighborhood size of `QuaternionGroup (2 ^ (α - 1))`
equals the full group order `2 ^ (α + 1)`. -/
theorem maxCyclicNeighborhoodSize_quaternionGroup_two_pow {α : ℕ} (hα : 2 ≤ α) :
    maxCyclicNeighborhoodSize (QuaternionGroup (2 ^ (α - 1))) = 2 ^ (α + 1) := by
  set n := 2 ^ (α - 1) with hn_def
  have hn : n ≠ 0 := pow_ne_zero _ (by decide)
  have : NeZero n := ⟨hn⟩
  have hcard : Nat.card (QuaternionGroup n) = 2 ^ (α + 1) := by
    rw [hn_def, QuaternionGroup.nat_card_two_pow, show α - 1 + 2 = α + 1 by omega]
  have hP : IsPGroup 2 (QuaternionGroup n) := IsPGroup.of_card hcard
  let z : QuaternionGroup n := QuaternionGroup.a n
  have hz1 : z ≠ 1 :=
    ne_one_of_orderOf_eq_prime Nat.prime_two ((QuaternionGroup.orderOf_eq_two_iff hn).mpr rfl)
  have huniv : cyclicNeighborhood z = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    by_cases hy : y = 1
    · rw [hy]; exact one_mem_cyclicNeighborhood z
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP y
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦
        hy (orderOf_eq_one_iff.mp (by rwa [hk0, pow_zero] at hk))
      have hord_pow : orderOf (y ^ (2 ^ (k - 1))) = 2 := by
        rw [orderOf_pow y, hk, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (Nat.sub_le k 1)),
          show 2 ^ k = 2 ^ (k - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hk1],
          Nat.mul_div_cancel_left 2 (pow_pos (by decide) _)]
      have heq : y ^ (2 ^ (k - 1)) = z := (QuaternionGroup.orderOf_eq_two_iff hn).mp hord_pow
      exact mem_cyclicNeighborhood_iff_exists_zpowers.mpr
        ⟨y, Subgroup.mem_zpowers_iff.mpr ⟨(2 ^ (k - 1) : ℕ), by rw [zpow_natCast, heq]⟩,
          Subgroup.mem_zpowers y⟩
  apply le_antisymm
  · exact (maxCyclicNeighborhoodSize_le_natCard (G := QuaternionGroup n)).trans_eq hcard
  · exact hcard.symm.trans_le
      ((by rw [huniv, Set.ncard_univ] : Nat.card (QuaternionGroup n) =
          (cyclicNeighborhood z).ncard).trans_le (ncard_cyclicNeighborhood_le_max hz1))

/-- For `2 ≤ α`, `2 ^ (α + 1) - 2 ^ α + 2 ^ (α - 1) ≤ n_G` for
`G = QuaternionGroup (2 ^ (α - 1))`. -/
theorem le_maxCyclicNeighborhoodSize_quaternionGroup_two_pow {α : ℕ} (hα : 2 ≤ α) :
    2 ^ (α + 1) - 2 ^ α + 2 ^ (α - 1) ≤
      maxCyclicNeighborhoodSize (QuaternionGroup (2 ^ (α - 1))) := by
  rw [maxCyclicNeighborhoodSize_quaternionGroup_two_pow hα]
  have h1 : 2 ^ α = 2 ^ (α - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h2 : 2 ^ (α + 1) = 2 ^ α * 2 := pow_succ 2 α
  omega

/-- For `2 ≤ α`, `exp(G) < n_G` for `G = QuaternionGroup (2 ^ (α - 1))`. -/
theorem exponent_lt_maxCyclicNeighborhoodSize_quaternionGroup_two_pow {α : ℕ} (hα : 2 ≤ α) :
    Monoid.exponent (QuaternionGroup (2 ^ (α - 1))) <
      maxCyclicNeighborhoodSize (QuaternionGroup (2 ^ (α - 1))) := by
  rw [exponent_quaternionGroup_two_pow hα, maxCyclicNeighborhoodSize_quaternionGroup_two_pow hα]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self α)

end QuaternionTwoPow

/-! ### Modular `p`-groups `ModularMaximalCyclicGroup p k` -/

section ModularPGroup

private lemma inl_ofAdd_pow {m d : ℕ} {u : (ZMod m)ˣ} {hu : u ^ d = 1}
    (x : ZMod m) (r : ℕ) :
    (SemidirectProduct.inl (φ := SplitMetacyclicGroup.action m d u hu)
      (Multiplicative.ofAdd x)) ^ r =
      SemidirectProduct.inl (Multiplicative.ofAdd ((r : ZMod m) * x)) := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]

private lemma orderOf_splitMetacyclic_a {m d : ℕ} (hm : m ≠ 0) (u : (ZMod m)ˣ)
    (hu : u ^ d = 1) :
    orderOf (SplitMetacyclicGroup.a m d u hu) = m := by
  have : NeZero m := ⟨hm⟩
  rw [SplitMetacyclicGroup.a_def,
    orderOf_injective (SemidirectProduct.inl (φ := SplitMetacyclicGroup.action m d u hu))
      SemidirectProduct.inl_injective]
  have hpow : ∀ r : ℕ, (Multiplicative.ofAdd (1 : ZMod m)) ^ r = 1 ↔ m ∣ r := fun r ↦ by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr ((hpow m).mpr dvd_rfl))
    ((hpow _).mp (pow_orderOf_eq_one _))

private lemma pow_split_eq {G : Type*} [Monoid G] (g : G) {a b c : ℕ} (h : c = a * b) :
    g ^ c = (g ^ a) ^ b := by
  rw [h, pow_mul]

/-- For every prime `p` and `k : ℕ`, the exponent of `ModularMaximalCyclicGroup p k` equals
`p ^ (k + 2)`. -/
theorem exponent_modularMaximalCyclicGroup {p k : ℕ} (hp : p.Prime) :
    Monoid.exponent (ModularMaximalCyclicGroup p k) = p ^ (k + 2) := by
  have hpow : ∀ g : ModularMaximalCyclicGroup p k, g ^ (p ^ (k + 2)) = 1 := by
    intro g
    rw [pow_split_eq g (pow_succ' p (k + 1))]
    by_cases hp2 : p = 2
    · subst hp2
      rw [ModularMaximalCyclicGroup.sq_two k g, inl_ofAdd_pow]
      have hcast : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))) * 2 = 0 := by
        simpa [Nat.cast_mul] using
          (by rw [← pow_succ, ZMod.natCast_self] :
            ((2 ^ (k + 1) * 2 : ℕ) : ZMod (2 ^ (k + 2))) = 0)
      have h0 : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))) *
          (2 * Multiplicative.toAdd g.left *
            (1 + ((Multiplicative.toAdd g.right).val : ZMod (2 ^ (k + 2))) *
              (2 : ZMod (2 ^ (k + 2))) ^ k)) = 0 := by
        calc
          _ = (((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))) * 2) *
                (Multiplicative.toAdd g.left *
                  (1 + ((Multiplicative.toAdd g.right).val : ZMod (2 ^ (k + 2))) *
                    (2 : ZMod (2 ^ (k + 2))) ^ k)) := by ring
          _ = 0 := by rw [hcast, zero_mul]
      rw [h0, ofAdd_zero, map_one]
    · rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2) g, inl_ofAdd_pow]
      have hcast : ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) = 0 := by
        simpa [Nat.cast_mul] using
          (by rw [← pow_succ, ZMod.natCast_self] :
            ((p ^ (k + 1) * p : ℕ) : ZMod (p ^ (k + 2))) = 0)
      rw [← mul_assoc, hcast, zero_mul, ofAdd_zero, map_one]
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hpow) ?_
  have hdvd := Monoid.order_dvd_exponent (SplitMetacyclicGroup.a (p ^ (k + 2)) p
    (ModularMaximalCyclicGroup.scaleUnit p k) (ModularMaximalCyclicGroup.scaleUnit_pow p k))
  rwa [orderOf_splitMetacyclic_a (pow_ne_zero (k + 2) hp.ne_zero)] at hdvd

private lemma ncard_zmod_dvd_prime {p n : ℕ} (hp : p.Prime) :
    ({i : ZMod (p ^ (n + 1)) | p ∣ i.val} : Set (ZMod (p ^ (n + 1)))).ncard = p ^ n := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f : ZMod (p ^ n) → ZMod (p ^ (n + 1)) := fun t ↦ ((p * t.val : ℕ) : ZMod (p ^ (n + 1)))
  have hf_val : ∀ t : ZMod (p ^ n), (f t).val = p * t.val := fun t ↦
    ZMod.val_natCast_of_lt
      ((Nat.mul_lt_mul_of_pos_left t.val_lt hp.pos).trans_eq (pow_succ' p n).symm)
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
    ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hf_val t₁, ← hf_val t₂, h]))
  have hrange : Set.range f = {i : ZMod (p ^ (n + 1)) | p ∣ i.val} := by
    ext i
    refine ⟨by rintro ⟨t, rfl⟩; exact ⟨t.val, hf_val t⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    have hq_lt : q < p ^ n :=
      Nat.lt_of_mul_lt_mul_left (by rw [← hq, ← pow_succ']; exact i.val_lt)
    refine ⟨(q : ZMod (p ^ n)), ?_⟩
    change ((p * (q : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) = i
    rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_zmod]

private lemma ncard_zmod_not_dvd_prime {p n : ℕ} (hp : p.Prime) :
    ({i : ZMod (p ^ (n + 1)) | ¬ p ∣ i.val} : Set (ZMod (p ^ (n + 1)))).ncard =
      p ^ (n + 1) - p ^ n := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdiff : {i : ZMod (p ^ (n + 1)) | ¬ p ∣ i.val} =
      Set.univ \ {i : ZMod (p ^ (n + 1)) | p ∣ i.val} := by ext i; simp
  rw [hdiff, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ, Nat.card_zmod,
    ncard_zmod_dvd_prime hp]

private lemma pow_arith_modular {p k : ℕ} (hp : 1 ≤ p) :
    p ^ (k + 2) + (p ^ (k + 2) - p ^ (k + 1)) * (p - 1) =
      p ^ (k + 3) - p ^ (k + 2) + p ^ (k + 1) := by
  set a := p ^ (k + 1)
  have h2 : p ^ (k + 2) = a * p := pow_succ p (k + 1)
  have h3 : p ^ (k + 3) = a * p * p := by rw [pow_succ, h2]
  have hle1 : a ≤ a * p := Nat.le_mul_of_pos_right a (by omega)
  have hle2 : a * p ≤ a * p * p := Nat.le_mul_of_pos_right (a * p) (by omega)
  rw [h2, h3]; zify [hp, hle1, hle2]; ring

private lemma isUnit_of_not_dvd_val {p m : ℕ} (hp : p.Prime) {i : ZMod (p ^ m)}
    (hi : ¬ p ∣ i.val) : IsUnit i := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val i]
  exact (ZMod.isUnit_iff_coprime i.val (p ^ m)).mpr
    (((hp.coprime_iff_not_dvd.mpr hi).symm).pow_right m)

private lemma mem_zpowers_of_pow_eq_inl_mul_unit {p k : ℕ} (hp : p.Prime)
    {g : ModularMaximalCyclicGroup p k} {w : ZMod (p ^ (k + 2))} (hw : IsUnit w)
    (hg : g ^ p = SemidirectProduct.inl
      (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) * w))) :
    SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) ^ (k + 1))) ∈
      Subgroup.zpowers g := by
  obtain ⟨u, hu⟩ := hw
  let m : ℕ := ((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))).val * p ^ k
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine Subgroup.mem_zpowers_iff.mpr ⟨(p * m : ℕ), ?_⟩
  rw [zpow_natCast, pow_mul, hg, inl_ofAdd_pow]
  congr 2
  have hval : ((m : ℕ) : ZMod (p ^ (k + 2))) =
      ((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ k := by
    simp [m]
  rw [hval, ← hu]
  calc
    ((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ k *
        ((p : ZMod (p ^ (k + 2))) * (u : ZMod (p ^ (k + 2))))
        = (((u⁻¹ : (ZMod (p ^ (k + 2)))ˣ) : ZMod (p ^ (k + 2))) * (u : ZMod (p ^ (k + 2)))) *
            ((p : ZMod (p ^ (k + 2))) ^ k * (p : ZMod (p ^ (k + 2)))) := by ring
    _ = (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, ← pow_succ]

/-- For prime `p`, `2 ≤ α`, and `3 ≤ α` when `p = 2`, the modular `p`-group
`ModularMaximalCyclicGroup p (α - 2)` satisfies
`p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤ n_G`. -/
theorem le_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup {p α : ℕ} (hp : p.Prime)
    (hα : 2 ≤ α) (h2 : p = 2 → 3 ≤ α) :
    p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤
      maxCyclicNeighborhoodSize (ModularMaximalCyclicGroup p (α - 2)) := by
  classical
  set k := α - 2 with hk_def
  have hα2 : k + 2 = α := by omega
  have hα1 : k + 1 = α - 1 := by omega
  have hα3 : k + 3 = α + 1 := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite (ModularMaximalCyclicGroup p k) := ModularMaximalCyclicGroup.finite hp k
  let z : ModularMaximalCyclicGroup p k :=
    SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ (k + 2))) ^ (k + 1)))
  have hz1 : z ≠ 1 := by
    intro h
    have h0 : (p : ZMod (p ^ (k + 2))) ^ (k + 1) = 0 :=
      Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective (by simpa [z] using h))
    have hval : ((p : ZMod (p ^ (k + 2))) ^ (k + 1)).val = p ^ (k + 1) := by
      rw [← Nat.cast_pow]
      exact ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self (k + 1)))
    rw [h0, ZMod.val_zero] at hval
    exact pow_ne_zero (k + 1) hp.ne_zero hval.symm
  let S₁ : Set (ModularMaximalCyclicGroup p k) :=
    Set.range fun i : ZMod (p ^ (k + 2)) ↦
      (SemidirectProduct.inl (Multiplicative.ofAdd i) : ModularMaximalCyclicGroup p k)
  let S₂ : Set (ModularMaximalCyclicGroup p k) :=
    {g | Multiplicative.toAdd g.right ≠ 0 ∧ ¬ p ∣ (Multiplicative.toAdd g.left).val}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨hr, _⟩ ↦
    hr (hi ▸ by simp)
  have hS₁_sub : S₁ ⊆ cyclicNeighborhood z := by
    rintro _ ⟨i, rfl⟩
    let a : ModularMaximalCyclicGroup p k := SemidirectProduct.inl (Multiplicative.ofAdd 1)
    exact mem_cyclicNeighborhood_iff_exists_zpowers.mpr ⟨a,
      Subgroup.mem_zpowers_iff.mpr ⟨(p ^ (k + 1) : ℕ), by
        rw [zpow_natCast, inl_ofAdd_pow, mul_one, Nat.cast_pow]⟩,
      Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℕ), by
        rw [zpow_natCast, inl_ofAdd_pow, mul_one, ZMod.natCast_zmod_val]⟩⟩
  have hS₂_sub : S₂ ⊆ cyclicNeighborhood z := by
    rintro g ⟨-, hndvd⟩
    have hi_unit : IsUnit (Multiplicative.toAdd g.left) := isUnit_of_not_dvd_val hp hndvd
    have hz_mem : z ∈ Subgroup.zpowers g := by
      by_cases hp2 : p = 2
      · subst hp2
        have hkpos : 0 < k := by have := h2 rfl; omega
        apply mem_zpowers_of_pow_eq_inl_mul_unit Nat.prime_two
          (hi_unit.mul (ModularMaximalCyclicGroup.isUnit_one_add_val_mul_two_pow hkpos
            (Multiplicative.toAdd g.right)))
        rw [ModularMaximalCyclicGroup.sq_two k g, mul_assoc]; rfl
      · exact mem_zpowers_of_pow_eq_inl_mul_unit hp hi_unit
          (ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2) g)
    exact mem_cyclicNeighborhood_iff_exists_zpowers.mpr ⟨g, hz_mem, Subgroup.mem_zpowers g⟩
  have hS₁_card : S₁.ncard = p ^ (k + 2) := by
    have hinj : Function.Injective (fun i : ZMod (p ^ (k + 2)) ↦
        (SemidirectProduct.inl (Multiplicative.ofAdd i) : ModularMaximalCyclicGroup p k)) :=
      SemidirectProduct.inl_injective.comp Multiplicative.ofAdd.injective
    rw [Set.ncard_range_of_injective hinj, Nat.card_zmod]
  have hS₂_card : S₂.ncard = (p ^ (k + 2) - p ^ (k + 1)) * (p - 1) := by
    let e : ModularMaximalCyclicGroup p k ≃ ZMod (p ^ (k + 2)) × ZMod p :=
      { toFun := fun g ↦ (Multiplicative.toAdd g.left, Multiplicative.toAdd g.right)
        invFun := fun x ↦ ⟨Multiplicative.ofAdd x.1, Multiplicative.ofAdd x.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have himg : e '' S₂ =
        {i : ZMod (p ^ (k + 2)) | ¬ p ∣ i.val} ×ˢ {j : ZMod p | j ≠ 0} := by
      ext ⟨i, j⟩
      refine ⟨?_, fun ⟨hl, hr⟩ ↦ ⟨⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩, ⟨hr, hl⟩, rfl⟩⟩
      rintro ⟨g, ⟨hr, hl⟩, hEq⟩
      exact ⟨congrArg Prod.fst hEq ▸ hl, congrArg Prod.snd hEq ▸ hr⟩
    have hj_card : ({j : ZMod p | j ≠ 0} : Set (ZMod p)).ncard = p - 1 := by
      rw [show {j : ZMod p | j ≠ 0} = Set.univ \ {(0 : ZMod p)} by ext j; simp,
        Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
        Nat.card_zmod, Set.ncard_singleton]
    rw [← Set.ncard_image_of_injective S₂ e.injective, himg, Set.ncard_prod,
      ncard_zmod_not_dvd_prime hp, hj_card]
  have hcard_le : p ^ (k + 2) + (p ^ (k + 2) - p ^ (k + 1)) * (p - 1) ≤
      (cyclicNeighborhood z).ncard := by
    have hunion : (S₁ ∪ S₂).ncard = p ^ (k + 2) + (p ^ (k + 2) - p ^ (k + 1)) * (p - 1) := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hS₁_card, hS₂_card]
    exact hunion.symm.trans_le
      (Set.ncard_le_ncard (Set.union_subset hS₁_sub hS₂_sub) (Set.toFinite _))
  calc
    p ^ (α + 1) - p ^ α + p ^ (α - 1)
        = p ^ (k + 3) - p ^ (k + 2) + p ^ (k + 1) := by rw [hα3, hα2, hα1]
    _ = p ^ (k + 2) + (p ^ (k + 2) - p ^ (k + 1)) * (p - 1) :=
        (pow_arith_modular (le_of_lt hp.one_lt)).symm
    _ ≤ (cyclicNeighborhood z).ncard := hcard_le
    _ ≤ maxCyclicNeighborhoodSize (ModularMaximalCyclicGroup p k) :=
        ncard_cyclicNeighborhood_le_max hz1

/-- For prime `p`, `2 ≤ α`, and `3 ≤ α` when `p = 2`, the modular `p`-group
`ModularMaximalCyclicGroup p (α - 2)` satisfies `exp(G) < n_G`. -/
theorem exponent_lt_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup {p α : ℕ}
    (hp : p.Prime) (hα : 2 ≤ α) (h2 : p = 2 → 3 ≤ α) :
    Monoid.exponent (ModularMaximalCyclicGroup p (α - 2)) <
      maxCyclicNeighborhoodSize (ModularMaximalCyclicGroup p (α - 2)) := by
  have hexp : Monoid.exponent (ModularMaximalCyclicGroup p (α - 2)) = p ^ α := by
    rw [exponent_modularMaximalCyclicGroup hp]; congr 1; omega
  have hge := le_maxCyclicNeighborhoodSize_modularMaximalCyclicGroup hp hα h2
  have h2p : 2 * p ^ α ≤ p ^ (α + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right (p ^ α) hp.two_le
  have hpos : 0 < p ^ (α - 1) := pow_pos hp.pos (α - 1)
  omega

end ModularPGroup

/-! ### Semidihedral `2`-groups `SemidihedralGroup k` and `S_16` counterexample -/

section Semidihedral

private lemma pow_eq_one_of_orderOf_eq {G : Type*} [Group G] {g : G} {n : ℕ}
    (h : orderOf g = n) : g ^ n = 1 :=
  h ▸ pow_orderOf_eq_one g

private lemma zpow_mod_of_orderOf_eq {G : Type*} [Group G] {g : G} {n : ℕ} {d : ℤ}
    (h : orderOf g = n) (hd : (n : ℤ) = d) (m : ℤ) : g ^ (m % d) = g ^ m := by
  rw [← hd, ← h, zpow_mod_orderOf]

private lemma finite_semidihedralGroup (k : ℕ) : Finite (SemidihedralGroup k) :=
  Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)

private lemma semidihedral_cases (k : ℕ) (g : SemidihedralGroup k) :
    (∃ i : ZMod (2 ^ (k + 3)), g = SemidirectProduct.inl (Multiplicative.ofAdd i)) ∨
      (∃ i : ZMod (2 ^ (k + 3)), g = ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩) := by
  rcases g with ⟨l, r⟩
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (Multiplicative.toAdd r) with h0 | h1
  · left; refine ⟨Multiplicative.toAdd l, ?_⟩
    have hr : r = 1 := Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
    rw [hr]; rfl
  · right; refine ⟨Multiplicative.toAdd l, ?_⟩
    have hr : r = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
    rw [hr]; rfl

private lemma semidihedral_inl_zpow_right (k : ℕ) (i : ZMod (2 ^ (k + 3))) (m : ℤ) :
    ((SemidirectProduct.inl (Multiplicative.ofAdd i) : SemidihedralGroup k) ^ m).right = 1 := by
  change SemidirectProduct.rightHom
    ((SemidirectProduct.inl (Multiplicative.ofAdd i) : SemidihedralGroup k) ^ m) = 1
  rw [map_zpow, SemidirectProduct.rightHom_inl, one_zpow]

private lemma semidihedral_zpow_eq_one_right_ne {k : ℕ} {i j : ZMod (2 ^ (k + 3))} {m : ℤ}
    (h : (SemidirectProduct.inl (Multiplicative.ofAdd i) : SemidihedralGroup k) ^ m =
      ⟨Multiplicative.ofAdd j, Multiplicative.ofAdd 1⟩) : False := by
  have hright := (semidihedral_inl_zpow_right k i m).symm.trans
    (congrArg SemidirectProduct.right h)
  exact absurd (Multiplicative.ofAdd.injective hright) (by decide)

/-- For every `k : ℕ`, the exponent of `SemidihedralGroup k` equals `2 ^ (k + 3)`. -/
theorem exponent_semidihedralGroup (k : ℕ) :
    Monoid.exponent (SemidihedralGroup k) = 2 ^ (k + 3) := by
  have hpow : ∀ g : SemidihedralGroup k, g ^ (2 ^ (k + 3)) = 1 := by
    intro g
    rcases semidihedral_cases k g with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [inl_ofAdd_pow, ZMod.natCast_self, zero_mul, ofAdd_zero, map_one]
    · rcases Nat.even_or_odd i.val with he | ho
      · refine orderOf_dvd_iff_pow_eq_one.mp ?_
        rw [SemidihedralGroup.orderOf_coset_of_even k he]
        exact dvd_pow_self 2 (Nat.succ_ne_zero _)
      · refine orderOf_dvd_iff_pow_eq_one.mp ?_
        rw [SemidihedralGroup.orderOf_coset_of_odd k ho, show (4 : ℕ) = 2 ^ 2 by decide]
        exact Nat.pow_dvd_pow 2 (by omega)
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hpow) ?_
  have hdvd := Monoid.order_dvd_exponent (SplitMetacyclicGroup.a (2 ^ (k + 3)) 2
    (SemidihedralGroup.scaleUnit k) (SemidihedralGroup.scaleUnit_sq k))
  rwa [orderOf_splitMetacyclic_a (pow_ne_zero (k + 3) (by decide))] at hdvd

private lemma semidihedral_center_orderOf (k : ℕ) :
    orderOf (SemidirectProduct.inl (Multiplicative.ofAdd
      ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) : SemidihedralGroup k) = 2 := by
  have : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ (by decide)⟩
  have hsq : (SemidirectProduct.inl (Multiplicative.ofAdd
      ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) : SemidihedralGroup k) ^ 2 = 1 := by
    rw [inl_ofAdd_pow]
    have h0 : ((2 : ℕ) : ZMod (2 ^ (k + 3))) * (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = 0 := by
      simpa [Nat.cast_mul, Nat.cast_pow] using
        (by rw [← pow_succ', ZMod.natCast_self] :
          ((2 * 2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) = 0)
    rw [h0, ofAdd_zero, map_one]
  have hne : (SemidirectProduct.inl (Multiplicative.ofAdd
      ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) : SemidihedralGroup k) ≠ 1 := by
    intro h
    have h0 : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = 0 :=
      Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective (by simpa using h))
    have hval : ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)).val = 2 ^ (k + 2) := by
      have hcast : ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) =
          (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := by push_cast; rfl
      rw [← hcast]
      exact ZMod.val_natCast_of_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (k + 2)))
    rw [h0, ZMod.val_zero] at hval
    exact pow_ne_zero (k + 2) (by decide) hval.symm
  exact orderOf_eq_prime hsq hne (hp := ⟨Nat.prime_two⟩)

private lemma semidihedral_coset_sq_of_odd (k : ℕ) {i : ZMod (2 ^ (k + 3))} (hi : Odd i.val) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup k) ^ 2 =
      SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) := by
  rw [SemidihedralGroup.coset_sq k i]
  congr 2
  obtain ⟨q, hq⟩ := hi
  have hi_eq : i = 2 * (q : ZMod (2 ^ (k + 3))) + 1 := by
    rw [← ZMod.natCast_zmod_val i, hq]; push_cast; ring
  have h0 : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) * 2 = 0 := by
    simpa [Nat.cast_mul, Nat.cast_pow] using
      (by rw [← pow_succ, ZMod.natCast_self] :
        ((2 ^ (k + 2) * 2 : ℕ) : ZMod (2 ^ (k + 3))) = 0)
  rw [hi_eq, mul_add, mul_one, ← mul_assoc, h0, zero_mul, zero_add]

private lemma ncard_cyclicNeighborhood_semidihedral_center (k : ℕ) :
    (cyclicNeighborhood (SemidirectProduct.inl (Multiplicative.ofAdd
      ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) : SemidihedralGroup k)).ncard =
      2 ^ (k + 4) - 2 ^ (k + 3) + 2 ^ (k + 2) := by
  have : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ (by decide)⟩
  have : Finite (SemidihedralGroup k) := finite_semidihedralGroup k
  let z : SemidihedralGroup k :=
    SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)))
  have hz_ord : orderOf z = 2 := semidihedral_center_orderOf k
  have hz1 : z ≠ 1 := ne_one_of_orderOf_eq_prime Nat.prime_two hz_ord
  let f : ZMod (2 ^ (k + 3)) → SemidihedralGroup k :=
    fun i ↦ ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
  let E : Set (SemidihedralGroup k) := f '' {i : ZMod (2 ^ (k + 3)) | 2 ∣ i.val}
  have hset : cyclicNeighborhood z = Set.univ \ E := by
    ext g
    simp only [Set.mem_sdiff, Set.mem_univ, true_and]
    constructor
    · rintro hg ⟨i, hi, rfl⟩
      have hg_ord := SemidihedralGroup.orderOf_coset_of_even k (even_iff_two_dvd.mpr hi)
      have hg1 : f i ≠ 1 := ne_one_of_orderOf_eq_prime Nat.prime_two hg_ord
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
        ((mem_cyclicNeighborhood_of_orderOf_eq_prime Nat.prime_two
          (SemidihedralGroup.isPGroup k) hz_ord hg1).mp hg)
      rw [← zpow_mod_of_orderOf_eq hg_ord (d := 2) rfl m] at hm
      rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
      · rw [h0, zpow_zero] at hm; exact hz1 hm.symm
      · rw [h1, zpow_one] at hm
        have hright := congrArg SemidirectProduct.right hm
        simp [z] at hright
    · intro hgE
      rcases semidihedral_cases k g with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · let a : SemidihedralGroup k := SemidirectProduct.inl (Multiplicative.ofAdd 1)
        exact mem_cyclicNeighborhood_iff_exists_zpowers.mpr ⟨a,
          Subgroup.mem_zpowers_iff.mpr ⟨(2 ^ (k + 2) : ℕ), by
            rw [zpow_natCast, inl_ofAdd_pow, mul_one, Nat.cast_pow, Nat.cast_ofNat]⟩,
          Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℕ), by
            rw [zpow_natCast, inl_ofAdd_pow, mul_one, ZMod.natCast_zmod_val]⟩⟩
      · have hodd : Odd i.val := by
          rcases Nat.even_or_odd i.val with he | ho
          · exact (hgE ⟨i, even_iff_two_dvd.mp he, rfl⟩).elim
          · exact ho
        exact mem_cyclicNeighborhood_iff_exists_zpowers.mpr
          ⟨f i, Subgroup.mem_zpowers_iff.mpr
            ⟨(2 : ℕ), by rw [zpow_natCast, semidihedral_coset_sq_of_odd k hodd]⟩,
            Subgroup.mem_zpowers (f i)⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left h)
  have hE_card : E.ncard = 2 ^ (k + 2) := by
    rw [Set.ncard_image_of_injective _ hf_inj]
    exact ncard_zmod_dvd_prime Nat.prime_two
  rw [hset, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
    SemidihedralGroup.nat_card, hE_card]
  have h1 : 2 ^ (k + 3) = 2 ^ (k + 2) * 2 := pow_succ 2 (k + 2)
  have h2 : 2 ^ (k + 4) = 2 ^ (k + 3) * 2 := pow_succ 2 (k + 3)
  omega

/-- For every `k : ℕ`, the maximum closed cyclic neighborhood size of `SemidihedralGroup k` equals
`2 ^ (k + 4) - 2 ^ (k + 3) + 2 ^ (k + 2)`. -/
theorem maxCyclicNeighborhoodSize_semidihedralGroup (k : ℕ) :
    maxCyclicNeighborhoodSize (SemidihedralGroup k) =
      2 ^ (k + 4) - 2 ^ (k + 3) + 2 ^ (k + 2) := by
  have : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ (by decide)⟩
  have : Finite (SemidihedralGroup k) := finite_semidihedralGroup k
  have : Nontrivial (SemidihedralGroup k) :=
    Finite.one_lt_card_iff_nontrivial.mp (by
      rw [SemidihedralGroup.nat_card]
      exact Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide))
  let z : SemidihedralGroup k :=
    SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)))
  have hz1 : z ≠ 1 := ne_one_of_orderOf_eq_prime Nat.prime_two (semidihedral_center_orderOf k)
  apply le_antisymm
  · obtain ⟨w, hw_ord, hw_max⟩ := exists_orderOf_eq_prime_ncard_cyclicNeighborhood_eq_max
      Nat.prime_two (SemidihedralGroup.isPGroup k)
    rw [← hw_max]
    rcases semidihedral_cases k w with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hw1 : (SemidirectProduct.inl (Multiplicative.ofAdd i) : SemidihedralGroup k) ≠ 1 :=
        ne_one_of_orderOf_eq_prime Nat.prime_two hw_ord
      have hsq := pow_eq_one_of_orderOf_eq hw_ord
      rw [inl_ofAdd_pow] at hsq
      have hdvd : 2 ^ (k + 3) ∣ 2 * i.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ZMod.natCast_zmod_val] using
          Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective (by simpa using hsq))
      have hi0 : i.val ≠ 0 := fun h0 ↦ hw1 (by
        rw [show i = 0 from ZMod.val_injective _ (by simpa using h0), ofAdd_zero, map_one])
      obtain ⟨q, hq⟩ := hdvd
      have hlt : 2 * i.val < 2 * 2 ^ (k + 3) := Nat.mul_lt_mul_of_pos_left i.val_lt (by decide)
      have hq1 : q = 1 := by
        have hpos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; omega
        have hlt2 : q < 2 :=
          Nat.lt_of_mul_lt_mul_left (by linarith : 2 ^ (k + 3) * q < 2 ^ (k + 3) * 2)
        omega
      have hival : i.val = 2 ^ (k + 2) := by
        have h2eq : 2 * i.val = 2 * 2 ^ (k + 2) := by
          rw [hq, hq1, mul_one, pow_succ' 2 (k + 2)]
        omega
      have hieq : i = (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := by
        rw [← ZMod.natCast_zmod_val i, hival, Nat.cast_pow, Nat.cast_ofNat]
      rw [hieq]
      exact (ncard_cyclicNeighborhood_semidihedral_center k).le
    · let c : SemidihedralGroup k := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
      have hsub : cyclicNeighborhood c ⊆ {1, c} := by
        intro y hy
        by_cases hy1 : y = 1
        · rw [hy1]; exact Set.mem_insert 1 _
        · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
            ((mem_cyclicNeighborhood_of_orderOf_eq_prime Nat.prime_two
              (SemidihedralGroup.isPGroup k) hw_ord hy1).mp hy)
          rcases semidihedral_cases k y with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact (semidihedral_zpow_eq_one_right_ne hm).elim
          · rcases Nat.even_or_odd j.val with hj | hj
            · have hy_ord := SemidihedralGroup.orderOf_coset_of_even k hj
              rw [← zpow_mod_of_orderOf_eq hy_ord (d := 2) rfl m] at hm
              rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
              · rw [h0, zpow_zero] at hm
                exact (ne_one_of_orderOf_eq_prime Nat.prime_two hw_ord hm.symm).elim
              · rw [h1, zpow_one] at hm
                exact Set.mem_insert_of_mem 1 (Set.mem_singleton_iff.mpr hm)
            · have hy_ord := SemidihedralGroup.orderOf_coset_of_odd k hj
              rw [← zpow_mod_of_orderOf_eq hy_ord (d := 4) rfl m] at hm
              rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with
                h0 | h1 | h2 | h3
              · rw [h0, zpow_zero] at hm
                exact (ne_one_of_orderOf_eq_prime Nat.prime_two hw_ord hm.symm).elim
              · rw [h1, zpow_one] at hm; rw [hm, hw_ord] at hy_ord; omega
              · rw [h2, zpow_two, ← sq, semidihedral_coset_sq_of_odd k hj] at hm
                have hright : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 :=
                  congrArg SemidirectProduct.right hm
                exact absurd (Multiplicative.ofAdd.injective hright) (by decide)
              · have hinv : (⟨Multiplicative.ofAdd j, Multiplicative.ofAdd 1⟩ :
                    SemidihedralGroup k) ^ (3 : ℤ) =
                    (⟨Multiplicative.ofAdd j, Multiplicative.ofAdd 1⟩ :
                      SemidihedralGroup k)⁻¹ := by
                  apply mul_right_cancel (b := (⟨Multiplicative.ofAdd j,
                    Multiplicative.ofAdd 1⟩ : SemidihedralGroup k))
                  rw [inv_mul_cancel, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, ← pow_succ]
                  exact pow_eq_one_of_orderOf_eq hy_ord
                rw [h3, hinv] at hm
                have hord_inv : orderOf (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ :
                    SemidihedralGroup k) = 4 := by rw [← hm, orderOf_inv, hy_ord]
                omega
      have hne : c ≠ 1 := ne_one_of_orderOf_eq_prime Nat.prime_two hw_ord
      have hle2 : (cyclicNeighborhood c).ncard ≤ 2 :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_pair hne.symm)
      have h1 : 2 ^ (k + 3) = 2 ^ (k + 2) * 2 := pow_succ 2 (k + 2)
      have h2 : 2 ^ (k + 4) = 2 ^ (k + 3) * 2 := pow_succ 2 (k + 3)
      have h3 : 4 ≤ 2 ^ (k + 2) := by
        simpa [show (4 : ℕ) = 2 ^ 2 by decide] using
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k + 2)
      change (cyclicNeighborhood c).ncard ≤ _
      omega
  · rw [← ncard_cyclicNeighborhood_semidihedral_center k]
    exact ncard_cyclicNeighborhood_le_max hz1

/-- For `3 ≤ α`, `2 ^ (α + 1) - 2 ^ α + 2 ^ (α - 1) ≤ n_G` for
`G = SemidihedralGroup (α - 3)`. -/
theorem le_maxCyclicNeighborhoodSize_semidihedralGroup {α : ℕ} (hα : 3 ≤ α) :
    2 ^ (α + 1) - 2 ^ α + 2 ^ (α - 1) ≤
      maxCyclicNeighborhoodSize (SemidihedralGroup (α - 3)) := by
  rw [maxCyclicNeighborhoodSize_semidihedralGroup (α - 3),
    show α - 3 + 4 = α + 1 by omega, show α - 3 + 3 = α by omega,
    show α - 3 + 2 = α - 1 by omega]

/-- For `3 ≤ α`, `exp(G) < n_G` for `G = SemidihedralGroup (α - 3)`. -/
theorem exponent_lt_maxCyclicNeighborhoodSize_semidihedralGroup {α : ℕ} (hα : 3 ≤ α) :
    Monoid.exponent (SemidihedralGroup (α - 3)) <
      maxCyclicNeighborhoodSize (SemidihedralGroup (α - 3)) := by
  rw [exponent_semidihedralGroup (α - 3), maxCyclicNeighborhoodSize_semidihedralGroup (α - 3),
    show α - 3 + 4 = α + 1 by omega, show α - 3 + 3 = α by omega,
    show α - 3 + 2 = α - 1 by omega]
  have h1 : 2 ^ (α + 1) = 2 ^ α * 2 := pow_succ 2 α
  have hpos : 0 < 2 ^ (α - 1) := pow_pos (by decide) (α - 1)
  omega

private lemma ncard_zpowers_eq_orderOf {G : Type*} [Group G] (g : G) :
    ((Subgroup.zpowers g : Subgroup G) : Set G).ncard = orderOf g := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_zpowers g

/-- Concrete counterexample on `SemidihedralGroup 0` (the semidihedral group `S_16` of order `16`)
showing that `|I_C(y * x)| = 4 < 8 = exp(S_16)` (refuting the claim `|I_C(yx)| > exp(G)`), while
`(y * x) ^ 2 = x ^ 4` satisfies `|I_C((y * x) ^ 2)| = 12 > 8 = exp(S_16)`. -/
theorem counterexample_semidihedral_yx_neighborhood :
    let x := SplitMetacyclicGroup.a (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
      (SemidihedralGroup.scaleUnit_sq 0)
    let y := SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
      (SemidihedralGroup.scaleUnit_sq 0)
    (y * x) ^ 2 = x ^ 4 ∧
      orderOf (y * x) = 4 ∧
      (cyclicNeighborhood (y * x)).ncard = 4 ∧
      Monoid.exponent (SemidihedralGroup 0) = 8 ∧
      ¬ (Monoid.exponent (SemidihedralGroup 0) < (cyclicNeighborhood (y * x)).ncard) ∧
      (cyclicNeighborhood ((y * x) ^ 2)).ncard = 12 ∧
      Monoid.exponent (SemidihedralGroup 0) < (cyclicNeighborhood ((y * x) ^ 2)).ncard := by
  intro x y
  have : Finite (SemidihedralGroup 0) := finite_semidihedralGroup 0
  have hyx_eq : y * x = (⟨Multiplicative.ofAdd (3 : ZMod (2 ^ 3)), Multiplicative.ofAdd 1⟩ :
      SemidihedralGroup 0) := by
    ext
    · rw [SemidirectProduct.mul_left, SplitMetacyclicGroup.left_s, one_mul,
        SplitMetacyclicGroup.right_s, SplitMetacyclicGroup.left_a,
        SplitMetacyclicGroup.action_ofAdd_one, SemidihedralGroup.val_scaleUnit 0, mul_one]
      congr 1
    · rw [SemidirectProduct.mul_right, SplitMetacyclicGroup.right_s,
        SplitMetacyclicGroup.right_a, mul_one]
  have hodd3 : Odd ((3 : ZMod (2 ^ 3)).val) := ⟨1, by decide⟩
  have hsq : (y * x) ^ 2 =
      (SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ 3)) ^ 2)) :
        SemidihedralGroup 0) :=
    hyx_eq ▸ semidihedral_coset_sq_of_odd 0 hodd3
  have hx4 : x ^ 4 =
      (SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ 3)) ^ 2)) :
        SemidihedralGroup 0) := by
    change (SplitMetacyclicGroup.a _ _ _ _) ^ 4 = _
    rw [SplitMetacyclicGroup.a_def, inl_ofAdd_pow, mul_one]
    congr 2
  have hord : orderOf (y * x) = 4 := hyx_eq ▸ SemidihedralGroup.orderOf_coset_of_odd 0 hodd3
  have hneigh : cyclicNeighborhood (y * x) = (Subgroup.zpowers (y * x) : Set _) := by
    apply Set.Subset.antisymm _ (zpowers_subset_cyclicNeighborhood (y * x))
    intro u hu
    obtain ⟨w, hwyx, hwu⟩ := mem_cyclicNeighborhood_iff_exists_zpowers.mp hu
    rcases semidihedral_cases 0 w with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hwyx
      exact (semidihedral_zpow_eq_one_right_ne (hm.trans hyx_eq)).elim
    · let g : SemidihedralGroup 0 := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
      have hg_ord_le : orderOf g ≤ 4 := by
        rcases Nat.even_or_odd i.val with he | ho
        · rw [SemidihedralGroup.orderOf_coset_of_even 0 he]; decide
        · rw [SemidihedralGroup.orderOf_coset_of_odd 0 ho]
      have hle : (Subgroup.zpowers (y * x) : Set (SemidihedralGroup 0)) ⊆
          (Subgroup.zpowers g : Set (SemidihedralGroup 0)) :=
        SetLike.coe_subset_coe.mpr (Subgroup.zpowers_le.mpr hwyx)
      have hcard_le : (Subgroup.zpowers g : Set (SemidihedralGroup 0)).ncard ≤
          (Subgroup.zpowers (y * x) : Set (SemidihedralGroup 0)).ncard := by
        rw [ncard_zpowers_eq_orderOf, ncard_zpowers_eq_orderOf, hord]
        exact hg_ord_le
      exact (Set.eq_of_subset_of_ncard_le hle hcard_le (Set.toFinite _)) ▸ hwu
  have hncard_yx : (cyclicNeighborhood (y * x)).ncard = 4 := by
    rw [hneigh, ncard_zpowers_eq_orderOf, hord]
  have hexp : Monoid.exponent (SemidihedralGroup 0) = 8 := by
    rw [exponent_semidihedralGroup 0]; decide
  have hncard_sq : (cyclicNeighborhood ((y * x) ^ 2)).ncard = 12 := by
    rw [hsq, ncard_cyclicNeighborhood_semidihedral_center 0]; decide
  exact ⟨hsq.trans hx4.symm, hord, hncard_yx, hexp, by omega, hncard_sq, by omega⟩

end Semidihedral

end

end Papers.arxiv_2408_16545
