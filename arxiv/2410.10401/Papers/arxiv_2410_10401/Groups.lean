module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Surbhi and Geetha Venkataraman,
"Infinite groups with isomorphic power graph and commuting graph", arXiv:2410.10401 (v1),
https://arxiv.org/abs/2410.10401v1. Original paper copyright (c) 2024 Surbhi and Geetha
Venkataraman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDicyclic
public import PaperLib.GroupTheory.Torsion.DivisibleStructure

import Mathlib.Data.Rat.Denumerable

/-!
# Locally Quaternion and Locally Dihedral Groups (`arXiv:2410.10401v1`)

This module formalizes the Prüfer $2$-group constructions, locally quaternion group $Q_{2^\infty}$,
locally dihedral group $D_{2^\infty}$, ascending chains, and finite-subgroup dichotomy of
Section 3 ("Infinite Groups") of Surbhi and Geetha Venkataraman, *Infinite groups with isomorphic
power graph and commuting graph*, `arXiv:2410.10401v1`:

1. **Prüfer $2$-group $C_{2^\infty}$, locally quaternion group $Q_{2^\infty}$, and locally dihedral
   group $D_{2^\infty}$**:
   - The unique involution `pruferTwoInvolution` of `Multiplicative (Rat.PruferGroup 2)` and the
     characterization `sq_eq_one_pruferTwo_iff` of solutions to $c^2 = 1$ in $C_{2^\infty}$.
   - `LocallyQuaternionGroup` ($Q_{2^\infty} = \mathrm{Dic}(C_{2^\infty}, z)$) and
     `LocallyDihedralGroup` ($D_{2^\infty} = \mathrm{Dih}(C_{2^\infty})$), their $2$-primary
     torsion structure (`IsPGroup 2`, `IsMulTorsion`), unique involution of $Q_{2^\infty}$, and
     group non-isomorphism `not_nonempty_mulEquiv_locallyQuaternion_locallyDihedral`.
2. **Ascending chains and finite-subgroup dichotomy**:
   - The ascending generalized-quaternion chain `locallyQuaternionChain`
     ($Q_8 \le Q_{16} \le Q_{32} \le \cdots$ exhausting $Q_{2^\infty}$, with
     `locallyQuaternionChainMulEquiv`) and the finite-subgroup dichotomy
     `finite_subgroup_locallyQuaternionGroup_dichotomy` classifying every finite subgroup of
     $Q_{2^\infty}$ as cyclic of $2$-power order or generalized quaternion $Q_{2^{k+1}}$.
   - The ascending dihedral chain `locallyDihedralChain` ($D_8 \le D_{16} \le D_{32} \le \cdots$
     exhausting $D_{2^\infty}$, with `locallyDihedralChainMulEquiv`).

## Main declarations

* `pruferTwoInvolution`, `orderOf_pruferTwoInvolution`, `sq_eq_one_pruferTwo_iff`, `pruferTwoGen`,
  `mem_zpowers_pruferTwoGen_iff`, `zpowersMulEquivMultiplicativeZMod`,
  `closureMulEquivQuaternionGroup`.
* `LocallyQuaternionGroup`, `LocallyDihedralGroup`, `isPGroup_locallyQuaternionGroup`,
  `isPGroup_locallyDihedralGroup`, `isTorsion_locallyQuaternionGroup`,
  `isTorsion_locallyDihedralGroup`, `orderOf_eq_two_locallyQuaternionGroup_iff`,
  `existsUnique_orderOf_eq_two_locallyQuaternionGroup`,
  `not_nonempty_mulEquiv_locallyQuaternion_locallyDihedral`.
* `locallyQuaternionChain`, `monotone_locallyQuaternionChain`, `iUnion_locallyQuaternionChain`,
  `iSup_locallyQuaternionChain`, `locallyQuaternionChainMulEquiv`,
  `finite_subgroup_locallyQuaternionGroup_dichotomy`.
* `locallyDihedralChain`, `monotone_locallyDihedralChain`, `iUnion_locallyDihedralChain`,
  `iSup_locallyDihedralChain`, `locallyDihedralChainMulEquiv`.

## Source correspondence

* `arXiv:2410.10401v1`, Section 3 ("Infinite Groups", lines 258–280):
  `pruferTwoInvolution`, `LocallyQuaternionGroup`, `LocallyDihedralGroup`,
  `isPGroup_locallyQuaternionGroup`, `isPGroup_locallyDihedralGroup`,
  `not_nonempty_mulEquiv_locallyQuaternion_locallyDihedral`, `locallyQuaternionChain`,
  `locallyQuaternionChainMulEquiv`, `finite_subgroup_locallyQuaternionGroup_dichotomy`,
  `locallyDihedralChain`, `locallyDihedralChainMulEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10401

open scoped GeneralizedDicyclic

/-! ### 1. Prüfer $2$-Group, Locally Quaternion Group, and Locally Dihedral Group -/

section PruferTwo

/-- Standard generator $g_k = (1 / 2^k) + \mathbb{Z}$ of `Multiplicative (Rat.PruferGroup 2)`
written multiplicatively. -/
noncomputable def pruferTwoGen (k : ℕ) : Multiplicative (Rat.PruferGroup 2) :=
  Multiplicative.ofAdd (Rat.pruferStdTower Nat.prime_two k)

/-- Unfolding equation for `pruferTwoGen`. -/
theorem pruferTwoGen_def (k : ℕ) :
    pruferTwoGen k = Multiplicative.ofAdd (Rat.pruferStdTower Nat.prime_two k) := rfl

@[simp, grind =]
theorem pruferTwoGen_zero : pruferTwoGen 0 = 1 := by
  rw [pruferTwoGen_def, (Rat.isPDivisibleTower_pruferStdTower Nat.prime_two).1, ofAdd_zero]

/-- Compatibility identity `(pruferTwoGen (k + 1)) ^ 2 = pruferTwoGen k`. -/
@[simp, grind =]
theorem pruferTwoGen_succ_sq (k : ℕ) : pruferTwoGen (k + 1) ^ 2 = pruferTwoGen k := by
  rw [pruferTwoGen_def, pruferTwoGen_def, ← ofAdd_nsmul,
    (Rat.isPDivisibleTower_pruferStdTower Nat.prime_two).2 k]

/-- Iterated compatibility identity `(pruferTwoGen (k + d)) ^ (2 ^ d) = pruferTwoGen k`. -/
theorem pruferTwoGen_add_pow (k d : ℕ) : pruferTwoGen (k + d) ^ (2 ^ d) = pruferTwoGen k := by
  rw [pruferTwoGen_def, pruferTwoGen_def, ← ofAdd_nsmul,
    (Rat.isPDivisibleTower_pruferStdTower Nat.prime_two).pow_smul_add k d]

@[simp, grind =]
theorem pruferTwoGen_pow_eq_one (k : ℕ) : pruferTwoGen k ^ (2 ^ k) = 1 := by
  rw [pruferTwoGen_def, ← ofAdd_nsmul,
    (Rat.isPDivisibleTower_pruferStdTower Nat.prime_two).pow_smul_eq_zero k, ofAdd_zero]

/-- The unique element of order `2` in `Multiplicative (Rat.PruferGroup 2)`, corresponding to
$(1 / 2) + \mathbb{Z} \in \mathbb{Z}(2^\infty)$. -/
noncomputable def pruferTwoInvolution : Multiplicative (Rat.PruferGroup 2) :=
  Multiplicative.ofAdd (Rat.pruferStdTower Nat.prime_two 1)

/-- Unfolding equation for `pruferTwoInvolution`. -/
theorem pruferTwoInvolution_def :
    pruferTwoInvolution = Multiplicative.ofAdd (Rat.pruferStdTower Nat.prime_two 1) := rfl

theorem pruferTwoGen_one : pruferTwoGen 1 = pruferTwoInvolution := rfl

/-- `pruferTwoInvolution` squares to `1` in `Multiplicative (Rat.PruferGroup 2)`. -/
scoped instance instFactPruferTwoInvolutionSqEqOne :
    Fact (pruferTwoInvolution ^ 2 = 1) :=
  ⟨by rw [← pruferTwoGen_one]; simpa only [pow_one] using pruferTwoGen_pow_eq_one 1⟩

/-- `pruferTwoInvolution` is distinct from `1`. -/
theorem pruferTwoInvolution_ne_one : pruferTwoInvolution ≠ 1 := by
  rw [pruferTwoInvolution_def, ← ofAdd_zero, ne_eq, Multiplicative.ofAdd.injective.eq_iff]
  exact Rat.pruferStdTower_one_ne_zero Nat.prime_two

/-- For every `k : ℕ`, `pruferTwoGen k` has multiplicative order `2 ^ k`. -/
@[simp]
theorem orderOf_pruferTwoGen (k : ℕ) : orderOf (pruferTwoGen k) = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  cases k with
  | zero => simp
  | succ k =>
    refine orderOf_eq_prime_pow (fun h1 ↦ pruferTwoInvolution_ne_one ?_)
      (pruferTwoGen_pow_eq_one (k + 1))
    rw [← pruferTwoGen_one, ← pruferTwoGen_add_pow 1 k, Nat.add_comm 1 k, h1]

/-- `pruferTwoInvolution` has exact multiplicative order `2`. -/
@[simp]
theorem orderOf_pruferTwoInvolution : orderOf pruferTwoInvolution = 2 := by
  rw [← pruferTwoGen_one]; simpa only [pow_one] using orderOf_pruferTwoGen 1

/-- In `Multiplicative (Rat.PruferGroup 2)`, an element `c` satisfies `c ^ 2 = 1` if and only if
`c = 1` or `c = pruferTwoInvolution`. -/
theorem sq_eq_one_pruferTwo_iff (c : Multiplicative (Rat.PruferGroup 2)) :
    c ^ 2 = 1 ↔ c = 1 ∨ c = pruferTwoInvolution := by
  refine ⟨fun hc ↦ ?_, fun h ↦ by rcases h with rfl | rfl; exacts [one_pow 2, Fact.out]⟩
  obtain ⟨⟨q, hq⟩, hx⟩ := Rat.pruferQuotientMk_surjective 2 (Multiplicative.toAdd c)
  have h2 : (2 : ℕ) • Rat.pruferQuotientMk 2 ⟨q, hq⟩ = 0 := by
    rw [hx]; simpa using congrArg Multiplicative.toAdd hc
  rw [← map_nsmul, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
    AddSubgroup.mem_zmultiples_iff] at h2
  obtain ⟨n, hn⟩ := h2
  have hq_eq : q = (n : ℚ) / 2 := by
    have hnq : (n : ℚ) = 2 * q := by simpa [zsmul_one, nsmul_eq_mul] using hn
    linarith
  rcases Int.emod_two_eq_zero_or_one n with hn0 | hn1
  · left
    apply Multiplicative.toAdd.injective
    rw [← hx, toAdd_one, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
      AddSubgroup.mem_zmultiples_iff]
    refine ⟨n / 2, ?_⟩
    have hdiv := Int.emod_add_mul_ediv n 2
    rw [hn0, zero_add] at hdiv
    have hdiv_q : (n : ℚ) = 2 * ((n / 2 : ℤ) : ℚ) := by exact_mod_cast hdiv.symm
    rw [zsmul_one, Subtype.coe_mk, hq_eq, hdiv_q]; ring
  · right
    apply Multiplicative.toAdd.injective
    rw [← hx, pruferTwoInvolution_def, toAdd_ofAdd, Rat.pruferStdTower_def, ← sub_eq_zero,
      ← map_sub, Rat.pruferQuotientMk_eq_zero_iff, Rat.mem_intSubgroupInInvPrimes,
      AddSubgroup.mem_zmultiples_iff]
    refine ⟨n / 2, ?_⟩
    have hdiv := Int.emod_add_mul_ediv n 2
    rw [hn1] at hdiv
    have hdiv_q : (n : ℚ) = 1 + 2 * ((n / 2 : ℤ) : ℚ) := by exact_mod_cast hdiv.symm
    rw [zsmul_one, AddSubgroup.coe_sub, Subtype.coe_mk, Subtype.coe_mk, hq_eq, pow_one, hdiv_q]
    norm_num; ring

/-- `Multiplicative (Rat.PruferGroup 2)` is a `2`-group (`IsPGroup 2`). -/
theorem isPGroup_multiplicative_pruferTwo : IsPGroup 2 (Multiplicative (Rat.PruferGroup 2)) :=
  fun c ↦ by
    obtain ⟨k, hk⟩ := Rat.PruferGroup.exists_pow_smul_eq_zero Nat.prime_two (Multiplicative.toAdd c)
    exact ⟨k, Multiplicative.toAdd.injective (by rw [toAdd_pow, hk, toAdd_one])⟩

/-- An element `c : Multiplicative (Rat.PruferGroup 2)` belongs to the cyclic subgroup generated by
`pruferTwoGen k` if and only if `c ^ (2 ^ k) = 1`. -/
theorem mem_zpowers_pruferTwoGen_iff {k : ℕ} {c : Multiplicative (Rat.PruferGroup 2)} :
    c ∈ Subgroup.zpowers (pruferTwoGen k) ↔ c ^ (2 ^ k) = 1 := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, ?_⟩
  · dsimp only at hm
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast,
      pruferTwoGen_pow_eq_one, one_zpow]
  · induction k generalizing c with
    | zero => rw [pow_zero, pow_one, pruferTwoGen_zero]; intro hc; rw [hc]; exact one_mem _
    | succ k ih =>
      intro hc
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (ih (by rw [← pow_mul, ← pow_succ', hc]))
      have hsq_m : (pruferTwoGen (k + 1) ^ m) ^ 2 = pruferTwoGen k ^ m := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, pruferTwoGen_succ_sq]
      have hdiff : (c * (pruferTwoGen (k + 1) ^ m)⁻¹) ^ 2 = 1 := by
        rw [mul_pow, inv_pow, hsq_m, hm, mul_inv_cancel]
      have hgen_mem : pruferTwoGen (k + 1) ^ m ∈ Subgroup.zpowers (pruferTwoGen (k + 1)) :=
        Subgroup.zpow_mem_zpowers _ m
      rcases (sq_eq_one_pruferTwo_iff _).mp hdiff with h1 | hz
      · rw [eq_of_mul_inv_eq_one h1]; exact hgen_mem
      · rw [eq_mul_of_mul_inv_eq hz, ← pruferTwoGen_one, ← pruferTwoGen_add_pow 1 k,
          Nat.add_comm 1 k]
        exact mul_mem (pow_mem (Subgroup.mem_zpowers _) _) hgen_mem

/-- Every finite subgroup of `Multiplicative (Rat.PruferGroup 2)` equals
`Subgroup.zpowers (pruferTwoGen k)` for some `k : ℕ`. -/
theorem eq_zpowers_pruferTwoGen_of_finite
    (B : Subgroup (Multiplicative (Rat.PruferGroup 2))) [Finite B] :
    ∃ k : ℕ, B = Subgroup.zpowers (pruferTwoGen k) := by
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨b₀, _, hb₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun b : B ↦ orderOf (b : Multiplicative (Rat.PruferGroup 2))) ⟨1, Finset.mem_univ 1⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp isPGroup_multiplicative_pruferTwo) b₀.1
  refine ⟨k, ?_⟩
  have hle : B ≤ Subgroup.zpowers (pruferTwoGen k) := fun b hb ↦ by
    rw [mem_zpowers_pruferTwoGen_iff]
    obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp isPGroup_multiplicative_pruferTwo) b
    have hmax := hb₀_max ⟨b, hb⟩ (Finset.mem_univ _)
    dsimp only at hmax; rw [hj, hk] at hmax
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right (by decide)).mp hmax)
    rw [pow_add, pow_mul, ← hj, pow_orderOf_eq_one, one_pow]
  have hfin_z : Finite (Subgroup.zpowers (pruferTwoGen k)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, orderOf_pruferTwoGen]; positivity)
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [Nat.card_zpowers, orderOf_pruferTwoGen, ← hk, ← Nat.card_zpowers]
  exact Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr b₀.2)

private lemma zmultiples_zpowers_gen_eq_zero {G : Type*} [Group G] {g : G} {m : ℕ}
    (hord : orderOf g = m) :
    (zmultiplesHom (Additive (Subgroup.zpowers g))
      (Additive.ofMul ⟨g, Subgroup.mem_zpowers g⟩)) (m : ℤ) = 0 := by
  change Additive.ofMul ((⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) ^ (m : ℤ)) = 0
  rw [zpow_natCast]
  exact congrArg Additive.ofMul (Subtype.ext (hord ▸ pow_orderOf_eq_one g))

/-- Canonical surjective homomorphism `Multiplicative (ZMod m) →* Subgroup.zpowers g` sending
`ofAdd 1` to `g` when `orderOf g = m`. -/
noncomputable def zmodToZPowers {G : Type*} [Group G] {g : G} {m : ℕ} (hord : orderOf g = m) :
    Multiplicative (ZMod m) →* Subgroup.zpowers g :=
  (ZMod.lift m ⟨zmultiplesHom (Additive (Subgroup.zpowers g))
      (Additive.ofMul ⟨g, Subgroup.mem_zpowers g⟩), by
    change Additive.ofMul ((⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) ^ (m : ℤ)) = 0
    rw [zpow_natCast]
    exact congrArg Additive.ofMul (Subtype.ext (hord ▸ pow_orderOf_eq_one g))⟩).toMultiplicativeLeft

theorem zmodToZPowers_ofAdd_int {G : Type*} [Group G] {g : G} {m : ℕ}
    (hm_pos : 0 < m) (hord : orderOf g = m) (z : ℤ) :
    (zmodToZPowers hord (Multiplicative.ofAdd (z : ZMod m)) : G) = g ^ z := by
  have : NeZero m := ⟨hm_pos.ne'⟩
  have h := ZMod.lift_coe m ⟨zmultiplesHom (Additive (Subgroup.zpowers g))
    (Additive.ofMul ⟨g, Subgroup.mem_zpowers g⟩), zmultiples_zpowers_gen_eq_zero hord⟩ z
  simpa only [zmodToZPowers, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, Subgroup.coe_zpow] using
    congrArg (fun x : Additive (Subgroup.zpowers g) ↦
      ((Additive.toMul x : Subgroup.zpowers g) : G)) h

theorem zmodToZPowers_ofAdd_one {G : Type*} [Group G] {g : G} {m : ℕ}
    (hm_pos : 0 < m) (hord : orderOf g = m) :
    (zmodToZPowers hord (Multiplicative.ofAdd 1) : G) = g := by
  simpa only [Int.cast_one, zpow_one] using zmodToZPowers_ofAdd_int hm_pos hord 1

/-- Explicit group isomorphism `Subgroup.zpowers g ≃* Multiplicative (ZMod m)` for any element `g`
of positive finite order `m`. -/
noncomputable def zpowersMulEquivMultiplicativeZMod {G : Type*} [Group G] {g : G} {m : ℕ}
    (hm_pos : 0 < m) (hord : orderOf g = m) :
    Subgroup.zpowers g ≃* Multiplicative (ZMod m) :=
  have : NeZero m := ⟨hm_pos.ne'⟩
  (MulEquiv.ofBijective (zmodToZPowers hord) ⟨by
    rw [injective_iff_map_eq_one]; intro u hu
    have hval : (zmodToZPowers hord
        (Multiplicative.ofAdd ((ZMod.cast (Multiplicative.toAdd u) : ℤ) : ZMod m)) : G) = 1 := by
      rw [ZMod.intCast_zmod_cast, ofAdd_toAdd, hu, OneMemClass.coe_one]
    rw [zmodToZPowers_ofAdd_int hm_pos hord, ← zpow_zero g, zpow_eq_zpow_iff_modEq, hord,
      ← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, Int.cast_zero] at hval
    exact Multiplicative.toAdd.injective (hval.trans toAdd_one.symm),
    fun ⟨_, k, rfl⟩ ↦ ⟨Multiplicative.ofAdd (k : ZMod m),
      Subtype.ext (zmodToZPowers_ofAdd_int hm_pos hord k)⟩⟩).symm

/-- General dicyclic recognition isomorphism via `GeneralizedDicyclic`: if `c, x : G` satisfy
`orderOf c = 2 * m` (`m > 0`), `x ^ 2 = c ^ m`, `x * c * x⁻¹ = c⁻¹`, and `x ∉ Subgroup.zpowers c`,
then `Subgroup.closure {c, x}` is isomorphic to `QuaternionGroup m`. -/
noncomputable def closureMulEquivQuaternionGroup {G : Type*} [Group G] {c x : G} {m : ℕ}
    (hm : 0 < m) (hord : orderOf c = 2 * m) (hx : x ^ 2 = c ^ m) (hconj : x * c * x⁻¹ = c⁻¹)
    (hx_notMem : x ∉ Subgroup.zpowers c) :
    Subgroup.closure ({c, x} : Set G) ≃* QuaternionGroup m := by
  have hm2 : 0 < 2 * m := by positivity
  let e_cyc := (zpowersMulEquivMultiplicativeZMod hm2 hord).symm
  let f : Multiplicative (ZMod (2 * m)) →* G := (Subgroup.zpowers c).subtype.comp e_cyc.toMonoidHom
  have hf_inj : Function.Injective f := (Subgroup.subtype_injective _).comp e_cyc.injective
  have hf_range : f.range = Subgroup.zpowers c := by
    ext g; simp only [f, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e_cyc u).2, fun hg ↦ ⟨e_cyc.symm ⟨g, hg⟩, by simp⟩⟩
  have hf_one : f (Multiplicative.ofAdd 1) = c := by
    simp only [f, e_cyc, zpowersMulEquivMultiplicativeZMod, MonoidHom.comp_apply,
      Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulEquiv.symm_symm]
    exact zmodToZPowers_ofAdd_one hm2 hord
  have hf_m : x ^ 2 = f (Multiplicative.ofAdd (m : ZMod (2 * m))) := by
    have hm_pow : Multiplicative.ofAdd (m : ZMod (2 * m)) = (Multiplicative.ofAdd 1) ^ m := by
      rw [← ofAdd_nsmul, nsmul_one]
    rw [hm_pow, map_pow, hf_one, hx]
  have hcx : c * x = x * c⁻¹ := by
    have h2 : x ^ 2 * c = c * x ^ 2 := by rw [hx]; exact ((Commute.refl c).pow_left m).eq
    calc c * x = c * x ^ 2 * x⁻¹ := by rw [sq, ← mul_assoc c x x, mul_inv_cancel_right]
      _ = x ^ 2 * c * x⁻¹ := by rw [h2]
      _ = x * (x * c * x⁻¹) := by simp [sq, mul_assoc]
      _ = x * c⁻¹ := by rw [hconj]
  have hconj_c : x⁻¹ * c * x = c⁻¹ := by rw [mul_assoc, inv_mul_eq_iff_eq_mul, hcx]
  have hconj_f (u : Multiplicative (ZMod (2 * m))) : x⁻¹ * f u * x = (f u)⁻¹ := by
    have hm1 : f u ∈ f.range := ⟨u, rfl⟩
    rw [hf_range] at hm1
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm1
    rw [← hk]
    have hcz := map_zpow (MulAut.conj x⁻¹) c k
    simpa only [MulAut.conj_apply, inv_inv, hconj_c, inv_zpow, mul_assoc] using hcz
  let lift := GeneralizedDicyclic.liftHom f x hf_m hconj_f
  have hlift_inj : Function.Injective lift :=
    GeneralizedDicyclic.liftHom_injective hf_m hconj_f hf_inj (hf_range.symm ▸ hx_notMem)
  let ψ : QuaternionGroup m →* G :=
    lift.comp (GeneralizedDicyclic.mulEquivQuaternionGroup m).symm.toMonoidHom
  have hψ_inj : Function.Injective ψ :=
    hlift_inj.comp (GeneralizedDicyclic.mulEquivQuaternionGroup m).symm.injective
  have hψ_range : ψ.range = Subgroup.closure ({c, x} : Set G) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨i | i, rfl⟩
      · have hm1 : f (Multiplicative.ofAdd i) ∈ f.range := ⟨_, rfl⟩
        rw [hf_range] at hm1
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm1
        change f (Multiplicative.ofAdd i) ∈ Subgroup.closure ({c, x} : Set G)
        rw [← hk]; exact zpow_mem (Subgroup.subset_closure (by simp)) k
      · have hm1 : f (Multiplicative.ofAdd (-i)) ∈ f.range := ⟨_, rfl⟩
        rw [hf_range] at hm1
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm1
        change f (Multiplicative.ofAdd (-i)) * x ∈ Subgroup.closure ({c, x} : Set G)
        rw [← hk]
        exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) k)
          (Subgroup.subset_closure (by simp))
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact ⟨QuaternionGroup.a 1, by simp [ψ, lift, hf_one]⟩
      · exact ⟨QuaternionGroup.xa 0, by simp [ψ, lift]⟩
  exact (MulEquiv.subgroupCongr hψ_range.symm).trans
    (MulEquiv.ofBijective ψ.rangeRestrict
      ⟨fun a b hab ↦ hψ_inj (congrArg Subtype.val hab), ψ.rangeRestrict_surjective⟩).symm

end PruferTwo

section LocallyQuaternionAndDihedral

/-- The **locally quaternion group** $Q_{2^\infty} = \mathrm{Dic}(C_{2^\infty}, z)$, defined as the
generalized dicyclic group over `Multiplicative (Rat.PruferGroup 2)` at its unique involution
`pruferTwoInvolution`. -/
abbrev LocallyQuaternionGroup : Type :=
  GeneralizedDicyclic (Multiplicative (Rat.PruferGroup 2)) pruferTwoInvolution

/-- The **locally dihedral group** $D_{2^\infty} = \mathrm{Dih}(C_{2^\infty})$, defined as the
generalized dihedral group over `Multiplicative (Rat.PruferGroup 2)`. -/
abbrev LocallyDihedralGroup : Type :=
  GeneralizedDihedral (Multiplicative (Rat.PruferGroup 2))

/-- `Multiplicative (Rat.PruferGroup 2)` is infinite. -/
scoped instance instInfiniteMultiplicativePruferTwo :
    Infinite (Multiplicative (Rat.PruferGroup 2)) :=
  Infinite.of_injective pruferTwoGen fun j k hjk ↦
    Nat.pow_right_injective (by decide : 2 ≤ 2) <|
      (orderOf_pruferTwoGen j).symm.trans ((congrArg orderOf hjk).trans (orderOf_pruferTwoGen k))

/-- `Multiplicative (Rat.PruferGroup 2)` is countable. -/
scoped instance instCountableMultiplicativePruferTwo :
    Countable (Multiplicative (Rat.PruferGroup 2)) := by
  have : Countable (Rat.PruferGroup 2) := (Rat.pruferQuotientMk_surjective 2).countable
  exact Multiplicative.toAdd.injective.countable

/-- `LocallyQuaternionGroup` is infinite. -/
theorem infinite_locallyQuaternionGroup : Infinite LocallyQuaternionGroup := inferInstance

/-- `LocallyQuaternionGroup` is countable. -/
theorem countable_locallyQuaternionGroup : Countable LocallyQuaternionGroup := inferInstance

/-- `LocallyDihedralGroup` is infinite. -/
scoped instance instInfiniteLocallyDihedralGroup :
    Infinite LocallyDihedralGroup :=
  Infinite.of_injective GeneralizedDihedral.rot GeneralizedDihedral.rot_injective

/-- `LocallyDihedralGroup` is countable. -/
scoped instance instCountableLocallyDihedralGroup :
    Countable LocallyDihedralGroup := by
  let e : LocallyDihedralGroup ≃ Multiplicative (Rat.PruferGroup 2) × Multiplicative (ZMod 2) :=
    ⟨fun g ↦ (g.left, g.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact e.injective.countable

/-- `LocallyDihedralGroup` is nontrivial. -/
scoped instance instNontrivialLocallyDihedralGroup :
    Nontrivial LocallyDihedralGroup :=
  ⟨⟨GeneralizedDihedral.rot 1, GeneralizedDihedral.refl 1, GeneralizedDihedral.rot_ne_refl 1 1⟩⟩

/-- `LocallyQuaternionGroup` is a `2`-group: every element has order a power of `2`. -/
theorem isPGroup_locallyQuaternionGroup : IsPGroup 2 LocallyQuaternionGroup := by
  rintro (c | c)
  · obtain ⟨k, hk⟩ := isPGroup_multiplicative_pruferTwo c
    exact ⟨k, by rw [GeneralizedDicyclic.rot_pow, hk, GeneralizedDicyclic.rot_one]⟩
  · exact ⟨2, GeneralizedDicyclic.xa_pow_four c⟩

/-- `LocallyDihedralGroup` is a `2`-group: every element has order a power of `2`. -/
theorem isPGroup_locallyDihedralGroup : IsPGroup 2 LocallyDihedralGroup := fun g ↦ by
  rcases GeneralizedDihedral.eq_rot_or_refl g with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨k, hk⟩ := isPGroup_multiplicative_pruferTwo c
    exact ⟨k, by rw [GeneralizedDihedral.rot_pow, hk, GeneralizedDihedral.rot_one]⟩
  · exact ⟨1, by rw [pow_one, GeneralizedDihedral.refl_sq]⟩

/-- `LocallyQuaternionGroup` is a torsion group (`IsMulTorsion`). -/
theorem isTorsion_locallyQuaternionGroup : IsMulTorsion LocallyQuaternionGroup := fun g ↦ by
  obtain ⟨k, hk⟩ := isPGroup_locallyQuaternionGroup g
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ k, pow_pos (by decide) k, hk⟩

/-- `LocallyDihedralGroup` is a torsion group (`IsMulTorsion`). -/
theorem isTorsion_locallyDihedralGroup : IsMulTorsion LocallyDihedralGroup := fun g ↦ by
  obtain ⟨k, hk⟩ := isPGroup_locallyDihedralGroup g
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ k, pow_pos (by decide) k, hk⟩

/-- An element `g : LocallyQuaternionGroup` has order `2` if and only if
`g = GeneralizedDicyclic.rot pruferTwoInvolution`. -/
theorem orderOf_eq_two_locallyQuaternionGroup_iff {g : LocallyQuaternionGroup} :
    orderOf g = 2 ↔ g = GeneralizedDicyclic.rot pruferTwoInvolution :=
  GeneralizedDicyclic.orderOf_eq_two_iff orderOf_pruferTwoInvolution
    (fun c hc ↦ (sq_eq_one_pruferTwo_iff c).mp hc)

/-- `LocallyQuaternionGroup` has a unique element of order `2`. -/
theorem existsUnique_orderOf_eq_two_locallyQuaternionGroup :
    ∃! g : LocallyQuaternionGroup, orderOf g = 2 :=
  GeneralizedDicyclic.existsUnique_orderOf_eq_two orderOf_pruferTwoInvolution
    (fun c hc ↦ (sq_eq_one_pruferTwo_iff c).mp hc)

/-- `LocallyQuaternionGroup` ($Q_{2^\infty}$) and `LocallyDihedralGroup` ($D_{2^\infty}$) are not
isomorphic as groups. -/
theorem not_nonempty_mulEquiv_locallyQuaternion_locallyDihedral :
    ¬ Nonempty (LocallyQuaternionGroup ≃* LocallyDihedralGroup) :=
  GeneralizedDicyclic.not_nonempty_mulEquiv_generalizedDihedral orderOf_pruferTwoInvolution
    (fun c hc ↦ (sq_eq_one_pruferTwo_iff c).mp hc)

/-! ### 2. Ascending Chains and Finite-Subgroup Dichotomy -/

/-- The `n`-th generalized-quaternion subgroup $Q_{2^{n+3}}$ in the ascending exhaustion of
`LocallyQuaternionGroup`, generated by `rot (pruferTwoGen (n + 2))` and `xa 1`. -/
noncomputable def locallyQuaternionChain (n : ℕ) : Subgroup LocallyQuaternionGroup :=
  Subgroup.closure {GeneralizedDicyclic.rot (pruferTwoGen (n + 2)), GeneralizedDicyclic.xa 1}

/-- Unfolding equation for `locallyQuaternionChain`. -/
theorem locallyQuaternionChain_def (n : ℕ) :
    locallyQuaternionChain n = Subgroup.closure
      {GeneralizedDicyclic.rot (pruferTwoGen (n + 2)), GeneralizedDicyclic.xa 1} := rfl

/-- `locallyQuaternionChain` is monotone: $Q_8 \le Q_{16} \le Q_{32} \le \cdots$. -/
theorem monotone_locallyQuaternionChain : Monotone locallyQuaternionChain := by
  intro m n hmn
  rw [locallyQuaternionChain_def, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hpow : (GeneralizedDicyclic.rot (pruferTwoGen (m + 2 + d)) :
        LocallyQuaternionGroup) ^ (2 ^ d) = GeneralizedDicyclic.rot (pruferTwoGen (m + 2)) := by
      rw [GeneralizedDicyclic.rot_pow, pruferTwoGen_add_pow]
    change GeneralizedDicyclic.rot (pruferTwoGen (m + 2)) ∈ locallyQuaternionChain (m + d)
    rw [← hpow, show m + 2 + d = m + d + 2 by omega]
    exact pow_mem (Subgroup.subset_closure (by simp)) _
  · exact Subgroup.subset_closure (by simp)

/-- The ascending chain `locallyQuaternionChain` exhausts all of `LocallyQuaternionGroup` as a
set-theoretic union. -/
theorem iUnion_locallyQuaternionChain :
    (⋃ n : ℕ, (locallyQuaternionChain n : Set LocallyQuaternionGroup)) = Set.univ := by
  ext g; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  rcases g with c | c <;>
    obtain ⟨k, hk⟩ := isPGroup_multiplicative_pruferTwo c <;>
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_pruferTwoGen_iff.mpr (by rw [pow_add, pow_mul, hk, one_pow] :
        c ^ (2 ^ (k + 2)) = 1))
  · refine ⟨k, ?_⟩; rw [← GeneralizedDicyclic.rot_zpow]
    exact zpow_mem (Subgroup.subset_closure (by simp)) m
  · refine ⟨k, ?_⟩
    rw [show (GeneralizedDicyclic.xa (pruferTwoGen (k + 2) ^ m) : LocallyQuaternionGroup) =
      GeneralizedDicyclic.rot (pruferTwoGen (k + 2)) ^ m * GeneralizedDicyclic.xa 1 by
      rw [GeneralizedDicyclic.rot_zpow, GeneralizedDicyclic.rot_mul_xa, mul_one]]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) m)
      (Subgroup.subset_closure (by simp))

/-- The supremum of `locallyQuaternionChain n` over `n : ℕ` equals `⊤`. -/
theorem iSup_locallyQuaternionChain : ⨆ n : ℕ, locallyQuaternionChain n = ⊤ := by
  ext g
  rw [← SetLike.mem_coe, Subgroup.coe_iSup_of_directed monotone_locallyQuaternionChain.directed_le,
    iUnion_locallyQuaternionChain]
  exact iff_of_true trivial (Subgroup.mem_top g)

/-- Each subgroup `locallyQuaternionChain n` is isomorphic to `QuaternionGroup (2 ^ (n + 1))`
(of order $4 \cdot 2^{n+1} = 2^{n+3}$). -/
noncomputable def locallyQuaternionChainMulEquiv (n : ℕ) :
    locallyQuaternionChain n ≃* QuaternionGroup (2 ^ (n + 1)) :=
  closureMulEquivQuaternionGroup (pow_pos (by decide) (n + 1))
    (by rw [GeneralizedDicyclic.orderOf_rot, orderOf_pruferTwoGen, pow_succ'])
    (by rw [GeneralizedDicyclic.xa_sq, GeneralizedDicyclic.rot_pow,
      show n + 2 = 1 + (n + 1) by omega, pruferTwoGen_add_pow, pruferTwoGen_one])
    (by rw [GeneralizedDicyclic.xa_mul_rot_mul_xa_inv, GeneralizedDicyclic.inv_rot])
    (by rintro ⟨m, hm⟩; dsimp only at hm; rw [GeneralizedDicyclic.rot_zpow] at hm
        exact GeneralizedDicyclic.rot_ne_xa _ _ hm)

/-- **Finite subgroup dichotomy for `LocallyQuaternionGroup`**: every finite subgroup `A` of
`LocallyQuaternionGroup` is isomorphic either to a cyclic $2$-group `Multiplicative (ZMod (2 ^ k))`
or to a generalized quaternion group `QuaternionGroup (2 ^ (k + 1))` (of order $2^{k+3} \ge 8$). -/
theorem finite_subgroup_locallyQuaternionGroup_dichotomy (A : Subgroup LocallyQuaternionGroup)
    [Finite A] :
    (∃ k : ℕ, Nonempty (A ≃* Multiplicative (ZMod (2 ^ k)))) ∨
      (∃ k : ℕ, Nonempty (A ≃* QuaternionGroup (2 ^ (k + 1)))) := by
  let R := GeneralizedDicyclic.rotSubgroup (Multiplicative (Rat.PruferGroup 2)) pruferTwoInvolution
  let ι := GeneralizedDicyclic.rotHom (Multiplicative (Rat.PruferGroup 2)) pruferTwoInvolution
  let B : Subgroup (Multiplicative (Rat.PruferGroup 2)) := A.comap ι
  have _ : Finite B :=
    Finite.of_injective (fun b : B ↦ (⟨ι b.1, b.2⟩ : A)) fun _ _ h ↦
      Subtype.ext (GeneralizedDicyclic.rotHom_injective _ _ (congrArg Subtype.val h))
  obtain ⟨m, hB_eq⟩ := eq_zpowers_pruferTwoGen_of_finite B
  have hxa_div {d b : Multiplicative (Rat.PruferGroup 2)} :
      (GeneralizedDicyclic.xa d * (GeneralizedDicyclic.xa b)⁻¹ : LocallyQuaternionGroup) =
        GeneralizedDicyclic.rot (d * b⁻¹) := by
    rw [GeneralizedDicyclic.inv_xa, GeneralizedDicyclic.xa_mul_xa, GeneralizedDicyclic.rot_inj,
      mul_inv_rev]
    calc d * (pruferTwoInvolution⁻¹ * b⁻¹) * pruferTwoInvolution
        = d * b⁻¹ * (pruferTwoInvolution⁻¹ * pruferTwoInvolution) := by
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = d * b⁻¹ := by rw [inv_mul_cancel, mul_one]
  by_cases hAR : A ≤ R
  · left; refine ⟨m, ⟨?_⟩⟩
    let φ : B →* A := ⟨⟨fun b ↦ ⟨ι b.1, b.2⟩, Subtype.ext ι.map_one⟩,
      fun x y ↦ Subtype.ext (ι.map_mul x.1 y.1)⟩
    have hφ_bij : Function.Bijective φ :=
      ⟨fun _ _ h ↦ Subtype.ext (GeneralizedDicyclic.rotHom_injective _ _ (congrArg Subtype.val h)),
        fun ⟨g, hgA⟩ ↦ by
          obtain ⟨c, rfl⟩ := GeneralizedDicyclic.mem_rotSubgroup_iff.mp (hAR hgA)
          exact ⟨⟨c, hgA⟩, rfl⟩⟩
    exact (MulEquiv.ofBijective φ hφ_bij).symm.trans ((MulEquiv.subgroupCongr hB_eq).trans
      (zpowersMulEquivMultiplicativeZMod (pow_pos (by decide) m) (orderOf_pruferTwoGen m)))
  · obtain ⟨g₀, hg₀A, hg₀R⟩ := IsConcreteLE.not_le_iff_exists.mp hAR
    rcases g₀ with c₀ | b
    · exact False.elim (hg₀R (GeneralizedDicyclic.rot_mem_rotSubgroup c₀))
    · have hz_mem_B : pruferTwoInvolution ∈ B := by
        change GeneralizedDicyclic.rot pruferTwoInvolution ∈ A
        rw [← GeneralizedDicyclic.xa_sq b]; exact pow_mem hg₀A 2
      have hm_ne_zero : m ≠ 0 := by
        rintro rfl
        rw [hB_eq, pruferTwoGen_zero, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hz_mem_B
        exact pruferTwoInvolution_ne_one hz_mem_B
      rcases Nat.exists_eq_succ_of_ne_zero hm_ne_zero with ⟨_ | k, rfl⟩
      · left; refine ⟨2, ⟨?_⟩⟩
        have hA_eq : A = Subgroup.zpowers (GeneralizedDicyclic.xa b) := by
          refine le_antisymm (fun y hyA ↦ ?_) (Subgroup.zpowers_le.mpr hg₀A)
          rw [← SetLike.mem_coe, GeneralizedDicyclic.zpowers_xa_coe orderOf_pruferTwoInvolution b]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases y with d | d
          · have hdB : d ∈ B := hyA
            rw [hB_eq, pruferTwoGen_one, Subgroup.mem_zpowers_iff] at hdB
            obtain ⟨t, rfl⟩ := hdB
            rw [← zpow_mod_orderOf, orderOf_pruferTwoInvolution, Nat.cast_ofNat]
            rcases Int.emod_two_eq_zero_or_one t with ht0 | ht1
            · rw [ht0, zpow_zero]; exact Or.inl rfl
            · rw [ht1]; exact Or.inr (Or.inl (by rw [zpow_one]))
          · have hrot : GeneralizedDicyclic.rot (d * b⁻¹) ∈ A :=
              hxa_div ▸ mul_mem hyA (inv_mem hg₀A)
            have hdb : d * b⁻¹ ∈ B := hrot
            rw [hB_eq, pruferTwoGen_one, Subgroup.mem_zpowers_iff] at hdb
            obtain ⟨t, ht⟩ := hdb
            rw [← zpow_mod_orderOf, orderOf_pruferTwoInvolution, Nat.cast_ofNat] at ht
            rcases Int.emod_two_eq_zero_or_one t with ht0 | ht1
            · rw [ht0, zpow_zero] at ht
              exact Or.inr (Or.inr (Or.inl (by rw [eq_of_mul_inv_eq_one ht.symm])))
            · rw [ht1, zpow_one] at ht
              have hd_eq : d = b * pruferTwoInvolution := by
                calc d = d * b⁻¹ * b := by rw [inv_mul_cancel_right]
                  _ = pruferTwoInvolution * b := by rw [← ht]
                  _ = b * pruferTwoInvolution := mul_comm _ _
              exact Or.inr (Or.inr (Or.inr (by rw [hd_eq])))
        exact (MulEquiv.subgroupCongr hA_eq).trans (zpowersMulEquivMultiplicativeZMod (by decide)
          (GeneralizedDicyclic.orderOf_xa orderOf_pruferTwoInvolution b))
      · right; refine ⟨k, ⟨?_⟩⟩
        have hcA : GeneralizedDicyclic.rot (pruferTwoGen (k + 2)) ∈ A := by
          change pruferTwoGen (k + 2) ∈ B; rw [hB_eq]; exact Subgroup.mem_zpowers _
        let cA : A := ⟨GeneralizedDicyclic.rot (pruferTwoGen (k + 2)), hcA⟩
        let xA : A := ⟨GeneralizedDicyclic.xa b, hg₀A⟩
        have hgen : Subgroup.closure ({cA, xA} : Set A) = ⊤ := by
          rw [Subgroup.eq_top_iff']; rintro ⟨y, hyA⟩
          rcases y with d | d
          · have hdB : d ∈ B := hyA; rw [hB_eq] at hdB
            obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hdB
            rw [show (⟨GeneralizedDicyclic.rot (pruferTwoGen (k + 2) ^ t), hyA⟩ : A) = cA ^ t from
              Subtype.ext (by simp [cA])]
            exact zpow_mem (Subgroup.subset_closure (by simp)) t
          · have hrot : GeneralizedDicyclic.rot (d * b⁻¹) ∈ A :=
              hxa_div ▸ mul_mem hyA (inv_mem hg₀A)
            have hdbB : d * b⁻¹ ∈ B := hrot
            rw [hB_eq] at hdbB; obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hdbB
            have hy_eq : (⟨GeneralizedDicyclic.xa d, hyA⟩ : A) = cA ^ t * xA := Subtype.ext (by
              dsimp only [cA, xA]; rw [Subgroup.coe_mul, Subgroup.coe_zpow,
                GeneralizedDicyclic.rot_zpow, ht, GeneralizedDicyclic.rot_mul_xa,
                inv_mul_cancel_right])
            rw [hy_eq]
            exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) t)
              (Subgroup.subset_closure (by simp))
        exact Subgroup.topEquiv.symm.trans ((MulEquiv.subgroupCongr hgen.symm).trans
          (closureMulEquivQuaternionGroup (pow_pos (by decide) (k + 1))
            (by rw [← Subgroup.orderOf_coe, GeneralizedDicyclic.orderOf_rot, orderOf_pruferTwoGen,
                  pow_succ'])
            (Subtype.ext (by dsimp only [cA, xA]; rw [Subgroup.coe_pow, Subgroup.coe_pow,
              GeneralizedDicyclic.xa_sq, GeneralizedDicyclic.rot_pow,
              show k + 2 = 1 + (k + 1) by omega, pruferTwoGen_add_pow, pruferTwoGen_one]))
            (Subtype.ext (by dsimp only [cA, xA]; rw [Subgroup.coe_mul, Subgroup.coe_mul,
              Subgroup.coe_inv, Subgroup.coe_inv, GeneralizedDicyclic.xa_mul_rot_mul_xa_inv,
              GeneralizedDicyclic.inv_rot]))
            (fun ⟨t, ht⟩ ↦ by
              have hcoe := congrArg Subtype.val ht; dsimp only [cA, xA] at hcoe
              rw [Subgroup.coe_zpow, GeneralizedDicyclic.rot_zpow] at hcoe
              exact GeneralizedDicyclic.rot_ne_xa _ _ hcoe)))

/-- The `n`-th dihedral subgroup $D_{2 \cdot 2^{n+2}}$ in the ascending exhaustion of
`LocallyDihedralGroup`, generated by `rot (pruferTwoGen (n + 2))` and `refl 1`. -/
noncomputable def locallyDihedralChain (n : ℕ) : Subgroup LocallyDihedralGroup :=
  Subgroup.closure {GeneralizedDihedral.rot (pruferTwoGen (n + 2)), GeneralizedDihedral.refl 1}

/-- Unfolding equation for `locallyDihedralChain`. -/
theorem locallyDihedralChain_def (n : ℕ) :
    locallyDihedralChain n = Subgroup.closure
      {GeneralizedDihedral.rot (pruferTwoGen (n + 2)), GeneralizedDihedral.refl 1} := rfl

/-- `locallyDihedralChain` is monotone: $D_8 \le D_{16} \le D_{32} \le \cdots$. -/
theorem monotone_locallyDihedralChain : Monotone locallyDihedralChain := by
  intro m n hmn; rw [locallyDihedralChain_def, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hpow : (GeneralizedDihedral.rot (pruferTwoGen (m + 2 + d)) :
        LocallyDihedralGroup) ^ (2 ^ d) = GeneralizedDihedral.rot (pruferTwoGen (m + 2)) := by
      rw [GeneralizedDihedral.rot_pow, pruferTwoGen_add_pow]
    change GeneralizedDihedral.rot (pruferTwoGen (m + 2)) ∈ locallyDihedralChain (m + d)
    rw [← hpow, show m + 2 + d = m + d + 2 by omega]
    exact pow_mem (Subgroup.subset_closure (by simp)) _
  · exact Subgroup.subset_closure (by simp)

/-- The ascending chain `locallyDihedralChain` exhausts all of `LocallyDihedralGroup` as a
set-theoretic union. -/
theorem iUnion_locallyDihedralChain :
    (⋃ n : ℕ, (locallyDihedralChain n : Set LocallyDihedralGroup)) = Set.univ := by
  ext g; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  rcases GeneralizedDihedral.eq_rot_or_refl g with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    obtain ⟨k, hk⟩ := isPGroup_multiplicative_pruferTwo c <;>
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_pruferTwoGen_iff.mpr (by rw [pow_add, pow_mul, hk, one_pow] :
        c ^ (2 ^ (k + 2)) = 1))
  · refine ⟨k, ?_⟩; rw [← GeneralizedDihedral.rot_zpow]
    exact zpow_mem (Subgroup.subset_closure (by simp)) m
  · refine ⟨k, ?_⟩
    rw [show (GeneralizedDihedral.refl (pruferTwoGen (k + 2) ^ m) : LocallyDihedralGroup) =
      GeneralizedDihedral.rot (pruferTwoGen (k + 2)) ^ m * GeneralizedDihedral.refl 1 by
      rw [GeneralizedDihedral.rot_zpow, GeneralizedDihedral.rot_mul_refl, mul_one]]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) m)
      (Subgroup.subset_closure (by simp))

/-- The supremum of `locallyDihedralChain n` over `n : ℕ` equals `⊤`. -/
theorem iSup_locallyDihedralChain : ⨆ n : ℕ, locallyDihedralChain n = ⊤ := by
  ext g
  rw [← SetLike.mem_coe, Subgroup.coe_iSup_of_directed monotone_locallyDihedralChain.directed_le,
    iUnion_locallyDihedralChain]
  exact iff_of_true trivial (Subgroup.mem_top g)

/-- Each subgroup `locallyDihedralChain n` is isomorphic to `DihedralGroup (2 ^ (n + 2))`
(of order $2 \cdot 2^{n+2} = 2^{n+3}$). -/
noncomputable def locallyDihedralChainMulEquiv (n : ℕ) :
    locallyDihedralChain n ≃* DihedralGroup (2 ^ (n + 2)) := by
  let N := 2 ^ (n + 2)
  let e_cyc := (zpowersMulEquivMultiplicativeZMod (pow_pos (by decide) (n + 2))
    (orderOf_pruferTwoGen (n + 2))).symm
  let f : Multiplicative (ZMod N) →* Multiplicative (Rat.PruferGroup 2) :=
    (Subgroup.zpowers (pruferTwoGen (n + 2))).subtype.comp e_cyc.toMonoidHom
  have hf_inj : Function.Injective f := (Subgroup.subtype_injective _).comp e_cyc.injective
  have hf_range : f.range = Subgroup.zpowers (pruferTwoGen (n + 2)) := by
    ext c; simp only [f, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e_cyc u).2, fun hc ↦ ⟨e_cyc.symm ⟨c, hc⟩, by simp⟩⟩
  let ψ : DihedralGroup N →* LocallyDihedralGroup :=
    { toFun := fun g ↦ match g with
        | .r i => GeneralizedDihedral.rot (f (Multiplicative.ofAdd i))
        | .sr i => GeneralizedDihedral.refl (f (Multiplicative.ofAdd (-i)))
      map_one' := by
        change GeneralizedDihedral.rot (f (Multiplicative.ofAdd 0)) = 1
        rw [ofAdd_zero, map_one, GeneralizedDihedral.rot_one]
      map_mul' := by
        rintro (i | i) (j | j)
        · simp only [DihedralGroup.r_mul_r, ofAdd_add, map_mul, GeneralizedDihedral.rot_mul_rot]
        · simp only [DihedralGroup.r_mul_sr, GeneralizedDihedral.rot_mul_refl, ← map_mul,
            ← ofAdd_add]; congr 2; rw [neg_sub, sub_eq_add_neg, add_comm]
        · simp only [DihedralGroup.sr_mul_r, GeneralizedDihedral.refl_mul_rot, ← map_inv,
            ← map_mul, ← ofAdd_neg, ← ofAdd_add]; congr 2; rw [neg_add_rev, add_comm (-j)]
        · simp only [DihedralGroup.sr_mul_sr, GeneralizedDihedral.refl_mul_refl, ← map_inv,
            ← map_mul, ← ofAdd_neg, ← ofAdd_add]; congr 2
          rw [neg_neg, sub_eq_add_neg, add_comm] }
  have hψ_inj : Function.Injective ψ := by
    rintro (i | i) (j | j) h
    · exact congrArg DihedralGroup.r (Multiplicative.ofAdd.injective (hf_inj
        (GeneralizedDihedral.rot_inj.mp h)))
    · exact False.elim (GeneralizedDihedral.rot_ne_refl _ _ h)
    · exact False.elim (GeneralizedDihedral.refl_ne_rot _ _ h)
    · exact congrArg DihedralGroup.sr (neg_injective (Multiplicative.ofAdd.injective
        (hf_inj (GeneralizedDihedral.refl_inj.mp h))))
  have hψ_range : ψ.range = locallyDihedralChain n := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨i | i, rfl⟩
      · have hm1 : f (Multiplicative.ofAdd i) ∈ f.range := ⟨Multiplicative.ofAdd i, rfl⟩
        rw [hf_range] at hm1
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm1
        change GeneralizedDihedral.rot (f (Multiplicative.ofAdd i)) ∈ locallyDihedralChain n
        rw [← hk, ← GeneralizedDihedral.rot_zpow]
        exact zpow_mem (Subgroup.subset_closure (by simp)) k
      · have hm1 : f (Multiplicative.ofAdd (-i)) ∈ f.range := ⟨Multiplicative.ofAdd (-i), rfl⟩
        rw [hf_range] at hm1
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm1
        change GeneralizedDihedral.refl (f (Multiplicative.ofAdd (-i))) ∈ locallyDihedralChain n
        rw [← hk, show GeneralizedDihedral.refl (pruferTwoGen (n + 2) ^ k) =
          GeneralizedDihedral.rot (pruferTwoGen (n + 2)) ^ k * GeneralizedDihedral.refl 1 by
          rw [GeneralizedDihedral.rot_zpow, GeneralizedDihedral.rot_mul_refl, mul_one]]
        exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) k)
          (Subgroup.subset_closure (by simp))
    · rw [locallyDihedralChain_def, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · have hm1 : pruferTwoGen (n + 2) ∈ Subgroup.zpowers (pruferTwoGen (n + 2)) :=
          Subgroup.mem_zpowers _
        rw [← hf_range] at hm1
        obtain ⟨u, hu⟩ := hm1
        exact ⟨DihedralGroup.r (Multiplicative.toAdd u), by simp [ψ, hu]⟩
      · exact ⟨DihedralGroup.sr 0, by simp [ψ]⟩
  exact (MulEquiv.subgroupCongr hψ_range.symm).trans
    (MulEquiv.ofBijective ψ.rangeRestrict
      ⟨fun a b hab ↦ hψ_inj (congrArg Subtype.val hab), ψ.rangeRestrict_surjective⟩).symm

end LocallyQuaternionAndDihedral

end Papers.arxiv_2410_10401

end
