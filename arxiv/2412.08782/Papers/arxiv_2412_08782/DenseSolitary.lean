module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   dense solitary subgroups", arXiv:2412.08782, https://arxiv.org/abs/2412.08782v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Subgroup.Density
public import PaperLib.GroupTheory.Subgroup.Solitary
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Groups with Dense Solitary Subgroups, Finite $p$-Groups, and Sylow Cyclicity

This module formalizes the focal subgroup-lattice property of Marius Tărnăuceanu, *Finite groups
with dense solitary subgroups* (`arXiv:2412.08782v1`), together with Theorem A, Lemma 2.1, and
the opening Sylow-cyclicity deduction of Theorem 1.1.

## Main declarations

* `Papers.arxiv_2412_08782.HasDenseSolitarySubgroups`: a group $G$ has dense solitary subgroups
  when solitary subgroups are dense in the subgroup lattice $L(G)$.
* `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_iff_ioo_nonempty`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_iff_not_isCoatom_subgroupOf`,
  `Papers.arxiv_2412_08782.HasDenseSolitarySubgroups.of_mulEquiv`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_iff_of_mulEquiv`,
  `Papers.arxiv_2412_08782.HasDenseSolitarySubgroups.subgroup`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_of_isCyclic`,
  `Papers.arxiv_2412_08782.not_hasDenseSolitarySubgroups_multiplicative_int`:
  open-interval and non-maximal-subgroup formulations, isomorphism invariance, subgroup heredity,
  and cyclic group behavior.
* `Papers.arxiv_2412_08782.burnside_roquette_unique_prime_subgroup`:
  Theorem A (Burnside–Roquette unique prime-order subgroup theorem).
* `Papers.arxiv_2412_08782.not_hasDenseSolitarySubgroups_quaternionGroup_two`,
  `Papers.arxiv_2412_08782.not_hasDenseSolitarySubgroups_quaternionGroup_two_pow`,
  `Papers.arxiv_2412_08782.isCyclic_of_isPGroup_of_hasDenseSolitarySubgroups`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_isPGroup_iff_isCyclic`:
  Lemma 2.1 (exclusion of generalized quaternion $2$-groups and cyclicity of finite $p$-groups
  with dense solitary subgroups).
* `Papers.arxiv_2412_08782.HasDenseSolitarySubgroups.isZGroup`:
  Sylow cyclicity for finite groups with dense solitary subgroups.
* `Papers.arxiv_2412_08782.not_hasDenseSolitarySubgroups_dihedralGroup_four`,
  `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_dihedralGroup_three`:
  dihedral separation witnesses ($D_8$ vs. $D_6 \cong S_3$).

## Source correspondence

* `main.tex` (`arXiv:2412.08782v1`):
  * Abstract & Section 1 (lines 42, 54–56): `HasDenseSolitarySubgroups`,
    `hasDenseSolitarySubgroups_iff_ioo_nonempty`,
    `hasDenseSolitarySubgroups_iff_not_isCoatom_subgroupOf`.
  * Section 1, Theorem A (lines 91–98): `burnside_roquette_unique_prime_subgroup`.
  * Section 2, Lemma 2.1 (lines 106–112):
    `not_hasDenseSolitarySubgroups_quaternionGroup_two`,
    `not_hasDenseSolitarySubgroups_quaternionGroup_two_pow`,
    `isCyclic_of_isPGroup_of_hasDenseSolitarySubgroups`,
    `hasDenseSolitarySubgroups_isPGroup_iff_isCyclic`.
  * Section 2, Proof of Theorem 1.1 opening step (line 129):
    `HasDenseSolitarySubgroups.isZGroup`.
-/

public section

namespace Papers.arxiv_2412_08782

open Subgroup

/-! ### 1. Groups with Dense Solitary Subgroups and Permanence Properties -/

/-- A group `G` has *dense solitary subgroups* if solitary subgroups are dense in the subgroup
lattice of `G`. -/
@[expose] def HasDenseSolitarySubgroups (G : Type*) [Group G] : Prop :=
  Group.HasDenseSubgroups (Subgroup.IsSolitary (G := G))

/-- Definitional expansion of `HasDenseSolitarySubgroups`. -/
theorem hasDenseSolitarySubgroups_def (G : Type*) [Group G] :
    HasDenseSolitarySubgroups G =
      Group.HasDenseSubgroups (Subgroup.IsSolitary (G := G)) := rfl

@[grind =]
theorem hasDenseSolitarySubgroups_iff {G : Type*} [Group G] :
    HasDenseSolitarySubgroups G ↔
      ∀ ⦃H K : Subgroup G⦄, H < K → ¬ H ⋖ K →
        ∃ X : Subgroup G, X.IsSolitary ∧ H < X ∧ X < K := Iff.rfl

/-- Open-interval characterization of `HasDenseSolitarySubgroups`: every nonempty open interval
`Set.Ioo H K` in `Subgroup G` contains a solitary subgroup. -/
theorem hasDenseSolitarySubgroups_iff_ioo_nonempty {G : Type*} [Group G] :
    HasDenseSolitarySubgroups G ↔
      ∀ ⦃H K : Subgroup G⦄, (Set.Ioo H K).Nonempty →
        ∃ X : Subgroup G, X.IsSolitary ∧ H < X ∧ X < K :=
  Group.hasDenseSubgroups_iff_forall_ioo_nonempty

/-- Non-maximal-subgroup characterization of `HasDenseSolitarySubgroups`: for every strict
inclusion `H < K` where `H.subgroupOf K` is not maximal in `K`, there exists a solitary subgroup
`X` with `H < X < K`. -/
theorem hasDenseSolitarySubgroups_iff_not_isCoatom_subgroupOf {G : Type*} [Group G] :
    HasDenseSolitarySubgroups G ↔
      ∀ ⦃H K : Subgroup G⦄, H < K → ¬ IsCoatom (H.subgroupOf K) →
        ∃ X : Subgroup G, X.IsSolitary ∧ H < X ∧ X < K :=
  Group.hasDenseSubgroups_iff_forall_not_isCoatom_subgroupOf

/-- Group isomorphisms preserve and reflect `HasDenseSolitarySubgroups`. -/
theorem hasDenseSolitarySubgroups_iff_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) :
    HasDenseSolitarySubgroups G₁ ↔ HasDenseSolitarySubgroups G₂ :=
  e.hasDenseSubgroups_iff fun H ↦
    ⟨fun hH ↦ hH.map_mulEquiv e, fun hH ↦ by
      have hback := hH.map_mulEquiv e.symm
      have heq : (H.map (e : G₁ →* G₂)).map (e.symm : G₂ →* G₁) = H := by
        ext x
        simp
      rwa [heq] at hback⟩

/-- Transport of `HasDenseSolitarySubgroups` across a multiplicative isomorphism `G₁ ≃* G₂`. -/
theorem HasDenseSolitarySubgroups.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG : HasDenseSolitarySubgroups G₁) (e : G₁ ≃* G₂) :
    HasDenseSolitarySubgroups G₂ :=
  (hasDenseSolitarySubgroups_iff_of_mulEquiv e).mp hG

/-- Every subgroup `M ≤ G` of a group with dense solitary subgroups also has dense solitary
subgroups. -/
theorem HasDenseSolitarySubgroups.subgroup {G : Type*} [Group G]
    (hG : HasDenseSolitarySubgroups G) (M : Subgroup G) :
    HasDenseSolitarySubgroups M :=
  Group.HasDenseSubgroups.subgroup hG M fun _ hXM hXsol ↦ hXsol.subgroupOf hXM

/-- Every subsingleton group has dense solitary subgroups. -/
theorem hasDenseSolitarySubgroups_of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    HasDenseSolitarySubgroups G :=
  Group.hasDenseSubgroups_of_forall Subgroup.isSolitary_of_subsingleton

/-- Every finite cyclic group has dense solitary subgroups. -/
theorem hasDenseSolitarySubgroups_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    HasDenseSolitarySubgroups G :=
  Group.hasDenseSubgroups_of_forall IsCyclic.isSolitary

/-- The infinite cyclic group `Multiplicative ℤ` does not have dense solitary subgroups. -/
theorem not_hasDenseSolitarySubgroups_multiplicative_int :
    ¬ HasDenseSolitarySubgroups (Multiplicative ℤ) := by
  intro hdense
  let H₄ : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (4 : ℤ))
  let H₂ : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
  have hbot_lt : (⊥ : Subgroup (Multiplicative ℤ)) < H₄ := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem : Multiplicative.ofAdd (4 : ℤ) ∈ (⊥ : Subgroup (Multiplicative ℤ)) :=
      hbot ▸ Subgroup.mem_zpowers _
    exact absurd (congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)) (by decide)
  have h4_lt_2 : H₄ < H₂ := by
    refine lt_of_le_of_ne (Subgroup.zpowers_le.mpr ?_) fun heq ↦ ?_
    · exact ⟨2, Multiplicative.toAdd.injective (by simp)⟩
    · have hmem : Multiplicative.ofAdd (2 : ℤ) ∈ H₄ := heq.symm ▸ Subgroup.mem_zpowers _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hval : k * 4 = 2 := by
        simpa [toAdd_zpow, zsmul_eq_mul] using congrArg Multiplicative.toAdd hk
      omega
  obtain ⟨X, hXsol, hXbot, -⟩ :=
    (hasDenseSolitarySubgroups_iff_ioo_nonempty.mp hdense) ⟨H₄, hbot_lt, h4_lt_2⟩
  exact Subgroup.not_isSolitary_of_ne_bot_multiplicative_int hXbot.ne' hXsol

/-! ### 2. Burnside–Roquette Unique Prime-Order Subgroup Theorem and Finite $p$-Groups -/

/-- A nontrivial finite $p$-group $G$ has a unique subgroup of order $p$ if and only if $G$ is
either cyclic or a generalized quaternion $2$-group $Q_{2^n}$ ($n \ge 3$). -/
theorem burnside_roquette_unique_prime_subgroup
    {G : Type*} [Group G] [Finite G] [Nontrivial G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) :
    (∃! H : Subgroup G, Nat.card H = p) ↔
      IsCyclic G ∨
        (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) :=
  hG.existsUnique_natCard_subgroup_eq_prime_iff

private lemma nonempty_cyclicMulEquivZMod {G : Type*} [Group G] {n : ℕ} [NeZero n]
    (hcyc : IsCyclic G) (hcard : Nat.card G = n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hg_ord : orderOf g = n := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top, hcard]
  let φ : Multiplicative (ZMod n) →* G :=
    { toFun := fun t ↦ g ^ (Multiplicative.toAdd t).val
      map_one' := by simp
      map_mul' := fun t₁ t₂ ↦ by
        change g ^ (Multiplicative.toAdd t₁ + Multiplicative.toAdd t₂).val =
          g ^ (Multiplicative.toAdd t₁).val * g ^ (Multiplicative.toAdd t₂).val
        have hgn : g ^ n = 1 := hg_ord ▸ pow_orderOf_eq_one g
        rw [ZMod.val_add]
        conv_rhs =>
          rw [← pow_add,
            ← Nat.mod_add_div ((Multiplicative.toAdd t₁).val + (Multiplicative.toAdd t₂).val) n,
            pow_add, pow_mul, hgn, one_pow, mul_one] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro t ht
    have hdvd := orderOf_dvd_of_pow_eq_one ht
    rw [hg_ord] at hdvd
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd t).val_lt
    exact Multiplicative.toAdd.injective (ZMod.val_injective n (by simpa using h0))
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg.symm ▸ Subgroup.mem_top x)
    refine ⟨Multiplicative.ofAdd (m : ZMod n), ?_⟩
    change g ^ ((m : ZMod n).val) = g ^ m
    have hmod : ((m : ZMod n).val : ℤ) ≡ m [ZMOD (n : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hg_ord]
    exact hmod
  exact ⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

/-- The quaternion group `QuaternionGroup 2` ($Q_8$) does not have dense solitary subgroups. -/
theorem not_hasDenseSolitarySubgroups_quaternionGroup_two :
    ¬ HasDenseSolitarySubgroups (QuaternionGroup 2) := by
  intro hdense
  let Z : Subgroup (QuaternionGroup 2) := Subgroup.center (QuaternionGroup 2)
  let R : Subgroup (QuaternionGroup 2) := TauCeti.quaternionRotations 2
  have hcardZ : Nat.card Z = 2 := QuaternionGroup.natCard_center (by decide)
  have hcardR : Nat.card R = 4 := QuaternionGroup.card_quaternionRotations 2
  have hcardTop : Nat.card (⊤ : Subgroup (QuaternionGroup 2)) = 8 := by
    rw [Subgroup.card_top, QuaternionGroup.nat_card]
  have hZR : Z < R := by
    have hle : Z ≤ R := by
      dsimp only [Z]
      rw [QuaternionGroup.center_eq_zpowers_a (by decide), Subgroup.zpowers_le]
      exact TauCeti.a_mem_quaternionRotations 2
    exact lt_of_le_of_ne hle fun h ↦ by
      have := congrArg (fun S : Subgroup (QuaternionGroup 2) ↦ Nat.card S) h; omega
  have hRTop : R < ⊤ :=
    lt_of_le_of_ne le_top fun h ↦ by
      have := congrArg (fun S : Subgroup (QuaternionGroup 2) ↦ Nat.card S) h; omega
  obtain ⟨X, hXsol, hZX, hXTop⟩ :=
    (hasDenseSolitarySubgroups_iff_ioo_nonempty.mp hdense) ⟨R, hZR, hRTop⟩
  have hcardX : Nat.card X = 4 := by
    have hdvd8 : Nat.card X ∣ 8 := by
      have := X.card_subgroup_dvd_card
      rwa [QuaternionGroup.nat_card 2] at this
    have hZ_lt : 2 < Nat.card X := by
      by_contra hle
      have hge : Nat.card Z ≥ Nat.card X := by omega
      exact hZX.ne (Subgroup.eq_of_le_of_card_ge hZX.le hge)
    have hX_lt : Nat.card X < 8 := by
      by_contra hge
      have hge' : Nat.card X ≥ Nat.card (⊤ : Subgroup (QuaternionGroup 2)) := by omega
      exact hXTop.ne (Subgroup.eq_of_le_of_card_ge le_top hge')
    obtain ⟨r, hr, hXr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card X ∣ 2 ^ 3 from hdvd8)
    interval_cases r <;> omega
  have hXcyc : IsCyclic X := by
    by_contra hncyc
    have hall_sq : ∀ x : X, x ^ 2 = 1 := fun x ↦ by
      have hdvd4 : orderOf x ∣ 4 := hcardX ▸ orderOf_dvd_natCard x
      obtain ⟨r, hr, hxr⟩ :=
        (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf x ∣ 2 ^ 2 from hdvd4)
      interval_cases r
      · simp [orderOf_eq_one_iff.mp hxr]
      · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hxr, pow_one])
      · exfalso
        have hcard_zx : Nat.card (Subgroup.zpowers x) = Nat.card X := by
          rw [Nat.card_zpowers, hxr, hcardX]
          rfl
        have htop_x : Subgroup.zpowers x = ⊤ :=
          (Subgroup.zpowers x).card_eq_iff_eq_top.mp hcard_zx
        exact hncyc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop_x⟩)
    let f : X → {g : QuaternionGroup 2 // g ^ 2 = 1} :=
      fun x ↦ ⟨x.1, by simpa using congrArg Subtype.val (hall_sq x)⟩
    have hf_inj : Function.Injective f := fun x y h ↦
      Subtype.ext (congrArg (Subtype.val : {g : QuaternionGroup 2 // g ^ 2 = 1} → _) h)
    have hle2 : Nat.card X ≤ Nat.card {g : QuaternionGroup 2 // g ^ 2 = 1} :=
      Nat.card_le_card_of_injective f hf_inj
    rw [hcardX, QuaternionGroup.natCard_sq_eq_one (by decide)] at hle2
    omega
  have ha1_ord : orderOf (QuaternionGroup.a (1 : ZMod (2 * 2))) = 4 :=
    orderOf_eq_iff (by decide) |>.mpr
      ⟨by decide, fun m hm1 hm0 ↦ by interval_cases m <;> decide⟩
  have hxa0_ord : orderOf (QuaternionGroup.xa (0 : ZMod (2 * 2))) = 4 :=
    orderOf_eq_iff (by decide) |>.mpr
      ⟨by decide, fun m hm1 hm0 ↦ by interval_cases m <;> decide⟩
  let K₁ : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 1)
  let K₂ : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.xa 0)
  have hcardK₁ : Nat.card K₁ = 4 := by rw [Nat.card_zpowers, ha1_ord]
  have hcardK₂ : Nat.card K₂ = 4 := by rw [Nat.card_zpowers, hxa0_ord]
  obtain ⟨eX⟩ := nonempty_cyclicMulEquivZMod hXcyc hcardX
  obtain ⟨e₁⟩ := nonempty_cyclicMulEquivZMod (inferInstance : IsCyclic K₁) hcardK₁
  obtain ⟨e₂⟩ := nonempty_cyclicMulEquivZMod (inferInstance : IsCyclic K₂) hcardK₂
  have hK₁_eq : K₁ = X := hXsol.eq_of_mulEquiv (e₁.trans eX.symm)
  have hK₂_eq : K₂ = X := hXsol.eq_of_mulEquiv (e₂.trans eX.symm)
  have hmem : QuaternionGroup.xa (0 : ZMod (2 * 2)) ∈ K₁ :=
    (hK₁_eq.trans hK₂_eq.symm) ▸ Subgroup.mem_zpowers _
  have hmemR : QuaternionGroup.xa (0 : ZMod (2 * 2)) ∈ R :=
    (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 1)) hmem
  obtain ⟨i, hi⟩ := TauCeti.mem_quaternionRotations_iff.mp hmemR
  nomatch hi

/-- For every $k \ge 1$, the generalized quaternion $2$-group `QuaternionGroup (2 ^ k)` does not
have dense solitary subgroups. -/
theorem not_hasDenseSolitarySubgroups_quaternionGroup_two_pow {k : ℕ} (hk : 1 ≤ k) :
    ¬ HasDenseSolitarySubgroups (QuaternionGroup (2 ^ k)) := by
  intro hdense
  let m : ZMod (2 * 2 ^ k) := ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))
  have hm_add : m + m = 0 := by
    dsimp only [m]
    rw [← Nat.cast_add, show 2 ^ k + 2 ^ k = 2 * 2 ^ k by omega, ZMod.natCast_self]
  let c : QuaternionGroup (2 ^ k) :=
    QuaternionGroup.a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))
  let x : QuaternionGroup (2 ^ k) := QuaternionGroup.xa 0
  have hc2 : c ^ 2 = QuaternionGroup.a m := by
    rw [sq, QuaternionGroup.a_mul_a]
    congr 1
    dsimp only [m]
    rw [← Nat.cast_add]
    congr 1
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hc2_ne : c ^ 2 ≠ 1 := by
    rw [hc2]
    intro h1
    have hord2 : orderOf (QuaternionGroup.a m) = 2 :=
      (@QuaternionGroup.orderOf_eq_two_iff (2 ^ k) (pow_ne_zero k (by decide))
        (QuaternionGroup.a m)).mpr rfl
    rw [h1, orderOf_one] at hord2
    omega
  have hc4 : c ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hc2, sq, QuaternionGroup.a_mul_a, hm_add,
      QuaternionGroup.one_def]
  have hord_c : orderOf c = 2 * 2 := by
    have hdvd4 : orderOf c ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one hc4
    obtain ⟨r, hr, hcr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd4
    interval_cases r
    · exact absurd (by simp [orderOf_eq_one_iff.mp hcr] : c ^ 2 = 1) hc2_ne
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [hcr, pow_one])) hc2_ne
    · exact hcr
  have hx_sq : x ^ 2 = c ^ 2 := by
    rw [hc2]; exact QuaternionGroup.xa_sq 0
  have hconj : x * c * x⁻¹ = c⁻¹ := by
    have hinv : x⁻¹ = QuaternionGroup.xa m := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [QuaternionGroup.xa_mul_xa, QuaternionGroup.one_def]
      congr 1
      change m + m - 0 = 0
      rw [sub_zero, hm_add]
    have hcinv : c⁻¹ = QuaternionGroup.a (-((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))) :=
      inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel,
        QuaternionGroup.a_zero])
    rw [hinv, hcinv]
    dsimp only [x, c]
    rw [QuaternionGroup.xa_mul_a, zero_add, QuaternionGroup.xa_mul_xa]
    congr 1
    change m + m - ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k)) =
      -((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))
    rw [hm_add, zero_sub]
  have hx_notMem : x ∉ Subgroup.zpowers c := by
    intro hmem
    have hrot : x ∈ TauCeti.quaternionRotations (2 ^ k) :=
      (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)) hmem
    obtain ⟨i, hi⟩ := TauCeti.mem_quaternionRotations_iff.mp hrot
    nomatch hi
  let φ : QuaternionGroup 2 →* QuaternionGroup (2 ^ k) :=
    QuaternionGroup.liftHom (hord_c ▸ pow_orderOf_eq_one c) hx_sq hconj
  have hφ_inj : Function.Injective φ :=
    QuaternionGroup.liftHom_injective hord_c hx_sq hconj hx_notMem
  let e : QuaternionGroup 2 ≃* φ.range := MonoidHom.ofInjective hφ_inj
  exact not_hasDenseSolitarySubgroups_quaternionGroup_two
    ((hdense.subgroup φ.range).of_mulEquiv e.symm)

/-- Every finite $p$-group (possibly trivial) with dense solitary subgroups is cyclic. -/
theorem isCyclic_of_isPGroup_of_hasDenseSolitarySubgroups
    {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) (hdense : HasDenseSolitarySubgroups G) :
    IsCyclic G := by
  obtain ⟨n, hcard⟩ := hG.exists_card_eq
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · rw [pow_zero] at hcard
    exact isCyclic_of_card_dvd_prime (hcard ▸ one_dvd p)
  · rw [pow_one] at hcard
    exact isCyclic_of_prime_card hcard
  · have hgt1 : 1 < Nat.card G := by
      rw [hcard]
      exact one_lt_pow₀ hp.out.one_lt (by omega)
    have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt1
    have _ : NeZero p := ⟨hp.out.ne_zero⟩
    obtain ⟨H, hHcard⟩ :=
      Sylow.exists_subgroup_card_pow_prime p (n := 2) (hcard ▸ pow_dvd_pow p hn2)
    obtain ⟨L, hLcard, hLH⟩ :=
      Sylow.exists_subgroup_card_pow_prime_le hp.out H
        (n := 1) (hHcard ▸ pow_dvd_pow p (by decide : 1 ≤ 2))
    rw [pow_one] at hLcard
    have hbotL : ⊥ < L := by
      rw [bot_lt_iff_ne_bot]
      intro hbot
      rw [hbot, Subgroup.card_bot] at hLcard
      exact hp.out.ne_one hLcard.symm
    have hltH : L < H := lt_of_le_of_ne hLH fun h ↦ by
      have := congrArg (fun S : Subgroup G ↦ Nat.card S) h
      rw [hLcard, hHcard, sq] at this
      have hp1 : p * 1 = p * p := by simpa using this
      exact hp.out.ne_one (Nat.eq_of_mul_eq_mul_left hp.out.pos hp1).symm
    obtain ⟨K, hKsol, hbotK, hKH⟩ :=
      (hasDenseSolitarySubgroups_iff_ioo_nonempty.mp hdense) ⟨L, hbotL, hltH⟩
    have hKcard : Nat.card K = p := by
      have hdvd : Nat.card K ∣ p ^ 2 := hHcard ▸ Subgroup.card_dvd_of_le hKH.le
      obtain ⟨r, hr, hKr⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
      interval_cases r
      · exfalso
        exact hbotK.ne' (Subgroup.card_eq_one.mp (by simpa using hKr))
      · simpa using hKr
      · exfalso
        exact hKH.ne (Subgroup.eq_of_le_of_card_ge hKH.le (by rw [hHcard, hKr]))
    have huniq : ∃! X : Subgroup G, Nat.card X = p := by
      refine ⟨K, hKcard, fun K' hK' ↦ ?_⟩
      have hcycK : IsCyclic K := isCyclic_of_prime_card hKcard
      have hcycK' : IsCyclic K' := isCyclic_of_prime_card hK'
      obtain ⟨eK⟩ := nonempty_cyclicMulEquivZMod hcycK hKcard
      obtain ⟨eK'⟩ := nonempty_cyclicMulEquivZMod hcycK' hK'
      exact hKsol.eq_of_mulEquiv (eK'.trans eK.symm)
    rcases (hG.existsUnique_natCard_subgroup_eq_prime_iff_quaternion_pow).mp huniq with
      hcyc | ⟨rfl, k, hk, ⟨e⟩⟩
    · exact hcyc
    · exact False.elim
        (not_hasDenseSolitarySubgroups_quaternionGroup_two_pow hk (hdense.of_mulEquiv e))

/-- A finite $p$-group has dense solitary subgroups if and only if it is cyclic. -/
theorem hasDenseSolitarySubgroups_isPGroup_iff_isCyclic
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    HasDenseSolitarySubgroups G ↔ IsCyclic G :=
  ⟨isCyclic_of_isPGroup_of_hasDenseSolitarySubgroups hG,
    fun _ ↦ hasDenseSolitarySubgroups_of_isCyclic⟩

/-- Every finite group with dense solitary subgroups has all Sylow subgroups cyclic (`IsZGroup G`).
-/
theorem HasDenseSolitarySubgroups.isZGroup {G : Type*} [Group G] [Finite G]
    (hdense : HasDenseSolitarySubgroups G) : IsZGroup G :=
  ⟨fun p hp P ↦
    have : Fact p.Prime := ⟨hp⟩
    isCyclic_of_isPGroup_of_hasDenseSolitarySubgroups P.isPGroup (hdense.subgroup P.toSubgroup)⟩

/-! ### 3. Concrete Dihedral Separation Witnesses -/

/-- The dihedral group `DihedralGroup 4` of order $8$ does not have dense solitary subgroups. -/
theorem not_hasDenseSolitarySubgroups_dihedralGroup_four :
    ¬ HasDenseSolitarySubgroups (DihedralGroup 4) := by
  intro hdense
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl)
  have hcyc : IsCyclic (DihedralGroup 4) :=
    isCyclic_of_isPGroup_of_hasDenseSolitarySubgroups h2 hdense
  have hcomm := hcyc.isMulCommutative.is_comm.comm
    (DihedralGroup.r (1 : ZMod 4)) (DihedralGroup.sr (0 : ZMod 4))
  exact absurd hcomm (by decide)

/-- The non-abelian dihedral group `DihedralGroup 3` ($D_6 \cong S_3$, order $6$) has dense
solitary subgroups. -/
theorem hasDenseSolitarySubgroups_dihedralGroup_three :
    HasDenseSolitarySubgroups (DihedralGroup 3) := by
  rw [hasDenseSolitarySubgroups_iff_ioo_nonempty]
  intro H K ⟨Y, hHY, hYK⟩
  have hcard6 : Nat.card (DihedralGroup 3) = 6 := DihedralGroup.nat_card
  have hd1 : Nat.card H ∣ Nat.card Y := Subgroup.card_dvd_of_le hHY.le
  have hd2 : Nat.card Y ∣ Nat.card K := Subgroup.card_dvd_of_le hYK.le
  have hd3 : Nat.card K ∣ 6 := hcard6 ▸ K.card_subgroup_dvd_card
  have hposH : 0 < Nat.card H := Nat.card_pos
  have hltHY : Nat.card H < Nat.card Y := by
    by_contra hle
    exact hHY.ne (Subgroup.eq_of_le_of_card_ge hHY.le (by omega))
  have hltYK : Nat.card Y < Nat.card K := by
    by_contra hle
    exact hYK.ne (Subgroup.eq_of_le_of_card_ge hYK.le (by omega))
  have hle6 : Nat.card K ≤ 6 := Nat.le_of_dvd (by decide) hd3
  have hH1 : Nat.card H = 1 := by
    have hposY : 0 < Nat.card Y := Nat.card_pos
    have hposK : 0 < Nat.card K := Nat.card_pos
    interval_cases cK : Nat.card K <;> interval_cases cY : Nat.card Y <;>
      interval_cases cH : Nat.card H <;> simp_all
  have hK6 : Nat.card K = 6 := by
    have hposY : 0 < Nat.card Y := Nat.card_pos
    interval_cases cK : Nat.card K <;> interval_cases cY : Nat.card Y <;> simp_all
  have hHbot : H = ⊥ := Subgroup.card_eq_one.mp hH1
  have hKtop : K = ⊤ := K.card_eq_iff_eq_top.mp (hK6.trans hcard6.symm)
  subst hHbot hKtop
  let R : Subgroup (DihedralGroup 3) := TauCeti.dihedralRotations 3
  have hcardR : Nat.card R = 3 := TauCeti.card_dihedralRotations 3
  have hRsol : R.IsSolitary := by
    refine Subgroup.isSolitary_of_unique_natCard fun L hL ↦ ?_
    rw [hcardR] at hL
    have hcycL : IsCyclic L := @isCyclic_of_prime_card L _ 3 ⟨by decide⟩ hL
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycL
    have hg_ord : orderOf (g : DihedralGroup 3) = 3 := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hg, Subgroup.card_top, hL]
    have hg_mem : (g : DihedralGroup 3) ∈ R := by
      rcases g with ⟨r_or_sr, hgL⟩
      rcases r_or_sr with i | i
      · exact TauCeti.mem_dihedralRotations_iff.mpr ⟨i, rfl⟩
      · rw [DihedralGroup.orderOf_sr] at hg_ord
        omega
    have hleR : L ≤ R := by
      intro z hz
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg.symm ▸ Subgroup.mem_top (⟨z, hz⟩ : L))
      have hz_eq : (g : DihedralGroup 3) ^ m = z := congrArg Subtype.val hm
      exact hz_eq ▸ R.zpow_mem hg_mem m
    exact Subgroup.eq_of_le_of_card_ge hleR (by rw [hL, hcardR])
  refine ⟨R, hRsol, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    rw [hbot, Subgroup.card_bot] at hcardR
    omega
  · exact lt_of_le_of_ne le_top fun htop ↦ by
      rw [htop, Subgroup.card_top, hcard6] at hcardR
      omega

end Papers.arxiv_2412_08782

end
