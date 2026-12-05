module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Sophie Hume, "New results
   on non-disjoint and classical strong external difference families", arXiv:2403.16284v1,
   https://arxiv.org/abs/2403.16284v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16284.Structural
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Index.Coprime
import PaperLib.GroupTheory.Subgroup.CongruencePartition
import PaperLib.GroupTheory.FiniteAbelian.CyclicSubgroupProduct
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Section 4 (Part 1): Group-Theoretic Constructions of Non-Disjoint GPSEDFs

This file formalizes the general group-theoretic constructions and non-abelian examples in
Section 4 (`main.tex:623-714`) of Huczynska and Hume
(`arXiv:2403.16284`):

- `lem_group_theory` / `lem_add_group_theory` (`\label{lem:GroupTheory}`, `main.tex:627-639`):
  subgroup product criterion `HK ≤ G ↔ HK = KH`, preimage cardinalities `|H ∩ K|`, product size
  `|HK| = |H||K| / |H ∩ K|`, and index characterization `G = HK ↔ [G : H ∩ K] = [G : H][G : K]`.
- `lem_coprime_index` / `lem_add_coprime_index` (`\label{cor:coprime}`, `main.tex:641-643`):
  coprime-index subgroups satisfy `G = HK`.
- `thm_groups_i`, `thm_groups_ii` (`\label{thm:groups}`, `main.tex:648-657`) and
  `cor_groups_i`, `cor_groups_ii`, `cor_groups_iii` (`\label{cor:groups}`, `main.tex:660-666`):
  group-theoretic non-disjoint GPSEDF constructions, including all `p + 1` order-`p` subgroups of
  `ZMod p × ZMod p`, `DihedralGroup n` for odd `n`, and pairwise coprime divisor subgroups of
  `ZMod n`.
- `example_dihedral_8` (`main.tex:673-691`) and `example_quaternion_8` (`main.tex:693-710`):
  non-abelian constructions in `DihedralGroup 4` and `QuaternionGroup 2`.
- Shared cyclic-subgroup helpers exported to `DivisorConstructions`: `card_zmultiples_of_dvd`,
  `mem_zmultiples_natCast_iff_dvd`, and `card_filter_subgroup`.
-/

namespace Papers.arxiv_2403_16284

open Finset
open scoped Pointwise

section PrivateHelpers

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma natCard_planarLineSpread {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (idx : Option (ZMod p)) :
    Nat.card (AddSubgroup.planarLineSpread (ZMod p) idx) = p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  cases idx with
  | none =>
    let e : AddSubgroup.planarLineSpread (ZMod p) none ≃ ZMod p :=
      ⟨fun v ↦ v.1.2, fun y ↦ ⟨(0, y), rfl⟩,
        fun ⟨⟨x, y⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl), fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_zmod]
  | some m =>
    let e : AddSubgroup.planarLineSpread (ZMod p) (some m) ≃ ZMod p :=
      ⟨fun v ↦ v.1.1, fun x ↦ ⟨(x, m * x), rfl⟩,
        fun ⟨⟨x, y⟩, hy⟩ ↦ Subtype.ext (Prod.ext rfl hy.symm), fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_zmod]

private lemma planarLineSpread_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (AddSubgroup.planarLineSpread (ZMod p)) := by
  intro i j hij
  by_contra hne
  have hpart := AddSubgroup.isCongruencePartition_planarLineSpread (ZMod p)
  have hbot : AddSubgroup.planarLineSpread (ZMod p) i = ⊥ := by
    rw [← hpart.disjoint hne, hij, inf_idem]
  exact hpart.ne_bot i hbot

private lemma card_eq_one_or_prime_of_isAddCyclic_zmod_prod {p : ℕ} (hp : p.Prime)
    {H : AddSubgroup (ZMod p × ZMod p)} (hcyc : IsAddCyclic H) :
    H = ⊥ ∨ Nat.card H = p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨v, rfl⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp hcyc
  have hpv : p • v = 0 := by ext <;> simp [nsmul_eq_mul]
  rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hpv) with h1 | hp'
  · left; have hv0 : v = 0 := by simpa [h1] using addOrderOf_nsmul_eq_zero v
    rw [hv0, AddSubgroup.zmultiples_zero_eq_bot]
  · right; rw [Nat.card_zmultiples, hp']

private lemma natCard_order_prime_subgroups_zmod_prod {p : ℕ} (hp : p.Prime) :
    Nat.card {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} = p + 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let OrderP := {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p}
  let Cyc := {H : AddSubgroup (ZMod p × ZMod p) // IsAddCyclic H}
  classical
  have hbij : Option OrderP ≃ Cyc :=
    { toFun := fun
        | none => ⟨⊥, inferInstance⟩
        | some H => ⟨H.1, isAddCyclic_of_prime_card H.2⟩
      invFun := fun H ↦
        if hbot : H.1 = ⊥ then none
        else some ⟨H.1, (card_eq_one_or_prime_of_isAddCyclic_zmod_prod hp H.2).resolve_left hbot⟩
      left_inv := fun
        | none => dite_eq_left rfl
        | some ⟨H, hH⟩ => dite_eq_right fun hbot ↦ by
            dsimp only at hbot; rw [hbot, AddSubgroup.card_bot] at hH; exact hp.ne_one hH.symm
      right_inv := fun ⟨H, _⟩ ↦ by by_cases hbot : H = ⊥ <;> simp [hbot] }
  have _ : Finite (AddSubgroup (ZMod p × ZMod p)) :=
    Finite.of_injective (fun H : AddSubgroup (ZMod p × ZMod p) ↦ (H : Set (ZMod p × ZMod p)))
      SetLike.coe_injective
  have _ : Fintype OrderP := Fintype.ofFinite OrderP
  have hcard : Nat.card (Option OrderP) = Nat.card Cyc := Nat.card_congr hbij
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hcard
  dsimp only [OrderP, Cyc] at hcard
  rw [ZMod.natCard_cyclicAddSubgroup_prod_prime hp] at hcard
  omega

private lemma range_planarLineSpread_eq_order_prime {p : ℕ} (hp : p.Prime) [Fact p.Prime] :
    Set.range (AddSubgroup.planarLineSpread (ZMod p)) =
      {H : AddSubgroup (ZMod p × ZMod p) | Nat.card H = p} := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Finite (AddSubgroup (ZMod p × ZMod p)) :=
    Finite.of_injective (fun H : AddSubgroup (ZMod p × ZMod p) ↦ (H : Set (ZMod p × ZMod p)))
      SetLike.coe_injective
  let _ : Fintype {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} := Fintype.ofFinite _
  let f : Option (ZMod p) → {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} :=
    fun idx ↦ ⟨AddSubgroup.planarLineSpread (ZMod p) idx, natCard_planarLineSpread hp idx⟩
  have hf_inj : Function.Injective f := fun i j hij ↦
    planarLineSpread_injective (congrArg Subtype.val hij)
  have hcard : Fintype.card (Option (ZMod p)) =
      Fintype.card {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} := by
    rw [Fintype.card_option, ZMod.card, ← Nat.card_eq_fintype_card,
      natCard_order_prime_subgroups_zmod_prod hp]
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2
  ext H
  exact ⟨fun ⟨idx, h⟩ ↦ h ▸ natCard_planarLineSpread hp idx,
    fun hH ↦ let ⟨idx, h⟩ := hf_surj ⟨H, hH⟩; ⟨idx, congrArg Subtype.val h⟩⟩

private lemma index_zmultiples_of_dvd {n a : ℕ} [NeZero n] (ha : a ∣ n) :
    (AddSubgroup.zmultiples (a : ZMod n)).index = a := by
  have hcard : Nat.card (AddSubgroup.zmultiples (a : ZMod n)) = n / a := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe a (NeZero.ne n), Nat.gcd_eq_right ha]
  have hmul := (AddSubgroup.zmultiples (a : ZMod n)).card_mul_index
  rw [hcard, Nat.card_eq_fintype_card (α := ZMod n), ZMod.card] at hmul
  have ha_pos := Nat.pos_of_dvd_of_pos ha (NeZero.pos n)
  exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) ha) ha_pos)
    (hmul.trans (Nat.div_mul_cancel ha).symm)

end PrivateHelpers

public section

/-- Cardinality of the subgroup `AddSubgroup.zmultiples (a : ZMod n)` when `a ∣ n`. -/
theorem card_zmultiples_of_dvd {n a : ℕ} [NeZero n] (ha : a ∣ n) :
    Nat.card (AddSubgroup.zmultiples (a : ZMod n)) = n / a := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe a (NeZero.ne n), Nat.gcd_eq_right ha]

/-- Membership in `AddSubgroup.zmultiples (a : ZMod n)` when `a ∣ n` is divisibility of `x.val`.
-/
theorem mem_zmultiples_natCast_iff_dvd {n a : ℕ} [NeZero n] (ha : a ∣ n) (x : ZMod n) :
    x ∈ AddSubgroup.zmultiples (a : ZMod n) ↔ a ∣ x.val := by
  constructor
  · rintro hx
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have h0 : (((x.val : ℤ) - k * (a : ℤ) : ℤ) : ZMod n) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ← hk, zsmul_eq_mul]; ring
    have hdvd_z : (a : ℤ) ∣ (x.val : ℤ) - k * a :=
      (Int.natCast_dvd_natCast.mpr ha).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    have hdvd_x : (a : ℤ) ∣ (x.val : ℤ) := by
      have : (x.val : ℤ) = ((x.val : ℤ) - k * a) + k * a := by ring
      rw [this]; exact dvd_add hdvd_z (dvd_mul_left _ _)
    exact Int.natCast_dvd_natCast.mp hdvd_x
  · rintro ⟨m, hm⟩
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(m : ℤ), ?_⟩
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hm, ZMod.natCast_zmod_val]

/-- Cardinality of a filtered subgroup equals `Nat.card H`. -/
@[to_additive
/-- Cardinality of a filtered additive subgroup equals `Nat.card H`. -/]
theorem card_filter_subgroup {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] :
    #(Finset.univ.filter (· ∈ H)) = Nat.card H := by
  classical
  have hto : Finset.univ.filter (· ∈ H) = (H : Set G).toFinset := by
    ext x; exact (Finset.mem_filter.trans (by simp)).trans (Set.mem_toFinset (a := x)).symm
  rw [hto, Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl

/-- Counting `(h, k)` with `h / k = g` in `H × K` equals counting `h * k = g`. -/
@[to_additive
/-- Counting `(h, k)` with `h - k = g` in `H × K` equals counting `h + k = g`. -/]
theorem card_filter_div_eq_mul_subgroup {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H K : Subgroup G) [DecidablePred (· ∈ H)] [DecidablePred (· ∈ K)] (g : G) :
    #(((H : Set G).toFinset ×ˢ (K : Set G).toFinset).filter fun p ↦ p.1 / p.2 = g) =
      #(((H : Set G).toFinset ×ˢ (K : Set G).toFinset).filter fun p ↦ p.1 * p.2 = g) := by
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2⁻¹)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, SetLike.mem_coe] at hp ⊢
    exact ⟨⟨hp.1.1, K.inv_mem hp.1.2⟩, by simpa [div_eq_mul_inv] using hp.2⟩
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; injection h with ha hb; exact Prod.ext ha (inv_injective hb)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, SetLike.mem_coe] at hp ⊢
    exact ⟨(a, b⁻¹), ⟨⟨hp.1.1, K.inv_mem hp.1.2⟩, by simpa [div_eq_mul_inv] using hp.2⟩, by simp⟩

/-! ### Group-Theoretic Preliminaries (`lem:GroupTheory`, `cor:coprime`) -/

/-- Lemma (`\label{lem:GroupTheory}`, `main.tex:627-639`): for a finite group `G` and subgroups
`H, K ≤ G`, `(i)` `HK` is a subgroup iff `HK = KH`; `(ii)` every `x ∈ HK` has exactly `|H ∩ K|`
preimages under `(h, k) ↦ h * k`; `(iii)` `|HK| = |H||K| / |H ∩ K|`; `(iv)` `G = HK ↔ |G| = |HK| ↔
[G : H ∩ K] = [G : H][G : K]`. -/
@[to_additive lem_add_group_theory
/-- Additive version of `\label{lem:GroupTheory}` (`main.tex:627-639`): for a finite additive
group `G` and `H, K ≤ G`, `(i)` `H + K` is a subgroup iff `H + K = K + H`; `(ii)` every `x ∈ H + K`
has `|H ∩ K|` preimages under `(h, k) ↦ h + k`; `(iii)` `|H + K| = |H||K| / |H ∩ K|`;
`(iv)` `G = H + K ↔ |G| = |H + K| ↔ [G : H ∩ K] = [G : H][G : K]`. -/]
theorem lem_group_theory {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H K : Subgroup G) [DecidablePred (· ∈ H)] [DecidablePred (· ∈ K)] :
    ((∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ↔
        (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
      (∀ x ∈ (H : Set G) * (K : Set G),
        Nat.card {p : H × K // (p.1 : G) * p.2 = x} = Nat.card ↥(H ⊓ K) ∧
          #(((H : Set G).toFinset ×ˢ (K : Set G).toFinset).filter fun p ↦ p.1 * p.2 = x) =
            Nat.card ↥(H ⊓ K)) ∧
      (Nat.card ↥((H : Set G) * (K : Set G)) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K ∧
        Nat.card ↥((H : Set G) * (K : Set G)) =
          (Nat.card H * Nat.card K) / Nat.card ↥(H ⊓ K)) ∧
      (((H : Set G) * (K : Set G) = Set.univ ↔
          Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card G) ∧
        (Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card G ↔
          (H ⊓ K).index = H.index * K.index)) := by
  classical
  have h_i : (∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ↔
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
    constructor
    · rintro ⟨L, hL⟩
      ext x
      constructor
      · intro hx
        have hxinv : x⁻¹ ∈ (H : Set G) * (K : Set G) :=
          hL ▸ SetLike.mem_coe.mpr (L.inv_mem (SetLike.mem_coe.mp (hL.symm ▸ hx)))
        rcases Set.mem_mul.mp hxinv with ⟨h, hh, k, hk, hhk⟩
        exact Set.mem_mul.mpr ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh,
          by rw [← mul_inv_rev, hhk, inv_inv]⟩
      · intro hx
        rcases Set.mem_mul.mp hx with ⟨k, hk, h, hh, hkh⟩
        have hxinv : x⁻¹ ∈ L := SetLike.mem_coe.mp (hL.symm ▸ Set.mem_mul.mpr
          ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, by rw [← mul_inv_rev, hkh]⟩)
        exact hL ▸ inv_inv x ▸ SetLike.mem_coe.mpr (L.inv_mem hxinv)
    · intro hcomm
      refine ⟨{
        carrier := (H : Set G) * (K : Set G)
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
        mul_mem' := ?_
        inv_mem' := ?_ }, rfl⟩
      · rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
        have hkh : k₁ * h₂ ∈ (H : Set G) * (K : Set G) := hcomm ▸ ⟨k₁, hk₁, h₂, hh₂, rfl⟩
        rcases Set.mem_mul.mp hkh with ⟨h', hh', k', hk', hkh'⟩
        exact ⟨h₁ * h', H.mul_mem hh₁ hh', k' * k₂, K.mul_mem hk' hk₂,
          by rw [mul_assoc h₁, ← mul_assoc k₁, ← hkh']; group⟩
      · rintro _ ⟨h, hh, k, hk, rfl⟩
        exact hcomm ▸ ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh, (mul_inv_rev h k).symm⟩
  have h_ii : ∀ x ∈ (H : Set G) * (K : Set G),
      Nat.card {p : H × K // (p.1 : G) * p.2 = x} = Nat.card ↥(H ⊓ K) ∧
        #(((H : Set G).toFinset ×ˢ (K : Set G).toFinset).filter fun p ↦ p.1 * p.2 = x) =
          Nat.card ↥(H ⊓ K) := by
    intro x hx
    rcases Set.mem_mul.mp hx with ⟨h, hh, k, hk, rfl⟩
    let e : ↥(H ⊓ K) ≃ {p : H × K // (p.1 : G) * p.2 = h * k} :=
      { toFun := fun y ↦
          ⟨(⟨h * y.1, H.mul_mem hh y.2.1⟩, ⟨y.1⁻¹ * k, K.mul_mem (K.inv_mem y.2.2) hk⟩),
            by dsimp; group⟩
        invFun := fun p ↦
          ⟨h⁻¹ * (p.1.1 : G), H.mul_mem (H.inv_mem hh) p.1.1.2, by
            have heq : h⁻¹ * (p.1.1 : G) = k * (p.1.2 : G)⁻¹ :=
              eq_mul_inv_of_mul_eq (by rw [mul_assoc, p.2, inv_mul_cancel_left])
            exact heq ▸ K.mul_mem hk (K.inv_mem p.1.2.2)⟩
        left_inv := fun _ ↦ Subtype.ext (by dsimp; group)
        right_inv := fun p ↦ Subtype.ext (Prod.ext (Subtype.ext (by dsimp; group)) (Subtype.ext (by
          dsimp; calc (h⁻¹ * (p.1.1 : G))⁻¹ * k = (p.1.1 : G)⁻¹ * (h * k) := by group
            _ = (p.1.1 : G)⁻¹ * ((p.1.1 : G) * p.1.2) := congrArg ((p.1.1 : G)⁻¹ * ·) p.2.symm
            _ = p.1.2 := by group))) }
    have hcard1 : Nat.card {p : H × K // (p.1 : G) * p.2 = h * k} = Nat.card ↥(H ⊓ K) :=
      (Nat.card_congr e).symm
    let e' : {p : H × K // (p.1 : G) * p.2 = h * k} ≃
        ↥(((H : Set G).toFinset ×ˢ (K : Set G).toFinset).filter fun p ↦ p.1 * p.2 = h * k) :=
      { toFun := fun p ↦ ⟨((p.1.1 : G), (p.1.2 : G)), by
          simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, SetLike.mem_coe]
          exact ⟨⟨p.1.1.2, p.1.2.2⟩, p.2⟩⟩
        invFun := fun q ↦
          have hq := Finset.mem_filter.mp q.2; have hp := Finset.mem_product.mp hq.1
          ⟨(⟨q.1.1, Set.mem_toFinset.mp hp.1⟩, ⟨q.1.2, Set.mem_toFinset.mp hp.2⟩), hq.2⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    exact ⟨hcard1, by rw [← hcard1, Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_coe]⟩
  have h_iii_mul :
      Nat.card ↥((H : Set G) * (K : Set G)) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
    let S := ↥((H : Set G) * (K : Set G)); let _ : Fintype S := Fintype.ofFinite S
    let f : H × K → S := fun p ↦ ⟨(p.1 : G) * p.2, ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩⟩
    have hsigma : (H × K) ≃ Σ x : S, {p : H × K // f p = x} :=
      ⟨fun p ↦ ⟨f p, ⟨p, rfl⟩⟩, fun ⟨_, p, _⟩ ↦ p, fun _ ↦ rfl, fun ⟨_, _, h⟩ ↦ by subst h; rfl⟩
    have hfib : ∀ x : S, Nat.card {p : H × K // f p = x} = Nat.card ↥(H ⊓ K) := fun x ↦ by
      rw [Nat.card_congr (⟨fun ⟨p, hp⟩ ↦ ⟨p, congrArg Subtype.val hp⟩,
        fun ⟨p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {p : H × K // f p = x} ≃ {p : H × K // (p.1 : G) * p.2 = x.1})]
      exact (h_ii x.1 x.2).1
    have hsum : Nat.card (H × K) = ∑ x : S, Nat.card {p : H × K // f p = x} := by
      rw [Nat.card_congr hsigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card]
    rw [Nat.card_prod] at hsum
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card] at hsum
    exact hsum.symm
  have h_iii : Nat.card ↥((H : Set G) * (K : Set G)) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K ∧
      Nat.card ↥((H : Set G) * (K : Set G)) = (Nat.card H * Nat.card K) / Nat.card ↥(H ⊓ K) :=
    ⟨h_iii_mul, by rw [← h_iii_mul, Nat.mul_div_cancel _ Nat.card_pos]⟩
  have h_iv_left : ((H : Set G) * (K : Set G) = Set.univ ↔
      Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card G) := by
    let s : Finset G := ((H : Set G) * (K : Set G)).toFinset
    have hs_card : #s = Nat.card ↥((H : Set G) * (K : Set G)) := by
      dsimp only [s]; rw [Set.toFinset_card, Nat.card_eq_fintype_card]
    rw [← hs_card, Nat.card_eq_fintype_card, Finset.card_eq_iff_eq_univ,
      Finset.eq_univ_iff_forall, Set.eq_univ_iff_forall]
    exact forall_congr' fun g ↦ (Set.mem_toFinset (a := g)).symm
  exact ⟨h_i, h_ii, h_iii, h_iv_left, by
    rw [← h_iv_left, Subgroup.index_inf_eq_mul_iff_mul_coe_eq_univ]⟩

/-- Lemma (`\label{cor:coprime}`, `main.tex:641-643`): if `[G : H]` and `[G : K]` are coprime,
then `G = HK`. -/
@[to_additive lem_add_coprime_index
/-- Additive version of `\label{cor:coprime}` (`main.tex:641-643`): if `[G : H]` and `[G : K]` are
coprime, then `G = H + K`. -/]
theorem lem_coprime_index {G : Type*} [Group G] {H K : Subgroup G}
    (hcop : H.index.Coprime K.index) :
    (H : Set G) * (K : Set G) = Set.univ :=
  Subgroup.mul_coe_eq_univ_of_coprime_index hcop

/-! ### Main Group Constructions (`thm:groups`, `cor:groups`) -/

/-- Theorem (`\label{thm:groups}` (i), `main.tex:648-653`): if `H : ι → Subgroup G` is a family of
distinct subgroups such that `(H i : Set G) * (H j : Set G) = Set.univ` for all `i ≠ j`, then
`fun i ↦ (H i : Set G).toFinset` is an injective non-disjoint `(|G|, m; |H_1|, ..., |H_m|)`-GPSEDF
with `λ_{i,j} = |H_i ∩ H_j|`. -/
@[to_additive thm_add_groups_i
/-- Additive version of `\label{thm:groups}` (i) (`main.tex:648-653`). -/]
theorem thm_groups_i {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : Fintype.card ι = m) (H : ι → Subgroup G)
    [∀ i, DecidablePred (· ∈ H i)]
    (hH_inj : Function.Injective H)
    (hmul : ∀ ⦃i j : ι⦄, i ≠ j → (H i : Set G) * (H j : Set G) = Set.univ) :
    IsMulNonDisjointGPSEDF (Fintype.card G) m (fun i ↦ Nat.card (H i))
        (fun i ↦ (H i : Set G).toFinset) ∧
      (∀ ⦃i j : ι⦄, i ≠ j →
        Finset.gpsedfLambdaMatrix (Fintype.card G) (fun i ↦ Nat.card (H i)) i j =
          Nat.card ↥(H i ⊓ H j)) ∧
      Function.Injective (fun i ↦ (H i : Set G).toFinset) := by
  have hcard : ∀ i : ι, #((H i : Set G).toFinset) = Nat.card (H i) := fun i ↦ by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl
  have hdiff : ∀ ⦃i j : ι⦄, i ≠ j →
      ∀ g : G, Finset.mulDiffCount (H i : Set G).toFinset (H j : Set G).toFinset g =
        Nat.card ↥(H i ⊓ H j) := fun i j hij g ↦ by
    rw [Finset.mulDiffCount_eq_card_filter_div, card_filter_div_eq_mul_subgroup]
    exact ((lem_group_theory (H i) (H j)).2.1 g (by rw [hmul hij]; trivial)).2
  have hgp : IsMulNonDisjointGPSEDF (Fintype.card G) m (fun i ↦ Nat.card (H i))
      (fun i ↦ (H i : Set G).toFinset) :=
    IsMulNonDisjointGPSEDF.of_const rfl hm hcard fun i j hij ↦ ⟨Nat.card ↥(H i ⊓ H j), hdiff hij⟩
  have hset_inj : Function.Injective (fun i ↦ (H i : Set G).toFinset) := fun i j hij ↦ by
    apply hH_inj
    ext x
    dsimp only at hij
    have hx : x ∈ (H i : Set G).toFinset ↔ x ∈ (H j : Set G).toFinset := by rw [hij]
    simpa only [Set.mem_toFinset, SetLike.mem_coe] using hx
  refine ⟨hgp, fun i j hij ↦ ?_, hset_inj⟩
  rw [Finset.gpsedfLambdaMatrix_offDiag _ _ hij]
  have hgt := lem_group_theory (H i) (H j)
  have hprod : Nat.card ↥((H i : Set G) * (H j : Set G)) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := G)]; exact hgt.2.2.2.1.mp (hmul hij)
  have hmul_eq : Fintype.card G * Nat.card ↥(H i ⊓ H j) = Nat.card (H i) * Nat.card (H j) :=
    hprod ▸ hgt.2.2.1.1
  rw [← hmul_eq, mul_comm (Fintype.card G), Nat.mul_div_left _ Fintype.card_pos]

/-- Theorem (`\label{thm:groups}` (ii), `main.tex:652-653`): replacing block `j` by a union of
`|ι'|` distinct left cosets `g r * H j` yields a new non-disjoint GPSEDF. -/
@[to_additive thm_add_groups_ii
/-- Additive version of `\label{thm:groups}` (ii) (`main.tex:652-653`). -/]
theorem thm_groups_ii {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    {m : ℕ} (hm : Fintype.card ι = m) (H : ι → Subgroup G)
    [∀ i, DecidablePred (· ∈ H i)]
    (hH_inj : Function.Injective H)
    (hmul : ∀ ⦃i j : ι⦄, i ≠ j → (H i : Set G) * (H j : Set G) = Set.univ)
    (j : ι) (g : ι' → G)
    (hg_inj : Function.Injective fun r ↦ (QuotientGroup.mk (g r) : G ⧸ H j)) :
    IsMulNonDisjointGPSEDF (Fintype.card G) m
      (Function.update (fun i ↦ Nat.card (H i)) j (Fintype.card ι' * Nat.card (H j)))
      (Function.update (fun i ↦ (H i : Set G).toFinset) j
        (Finset.univ.biUnion fun r : ι' ↦ ((H j : Set G).toFinset).image (g r * ·))) := by
  refine thm_mul_combinations_finset_translates (thm_groups_i hm H hH_inj hmul).1 j g
    fun r s hrs ↦ ?_
  dsimp only
  rw [Finset.disjoint_left]
  rintro x hxr hxs
  obtain ⟨hr, hhr, rfl⟩ := Finset.mem_image.mp hxr
  obtain ⟨hs, hhs, heq⟩ := Finset.mem_image.mp hxs
  rw [Set.mem_toFinset, SetLike.mem_coe] at hhr hhs
  refine hrs (hg_inj (QuotientGroup.eq.mpr ?_))
  have hmem : (g r)⁻¹ * g s = hr * hs⁻¹ := by
    calc (g r)⁻¹ * g s = (g r)⁻¹ * (g s * hs) * hs⁻¹ := by group
      _ = hr * hs⁻¹ := by rw [heq]; group
  exact hmem ▸ (H j).mul_mem hhr ((H j).inv_mem hhs)

/-- Corollary (`\label{cor:groups}` (i), `main.tex:662`): for prime `p`, there are `p + 1`
distinct subgroups of `ZMod p × ZMod p` of order `p`, and they form a non-disjoint
`(p^2, p + 1, p, 1)`-PSEDF. -/
theorem cor_groups_i {p : ℕ} (hp : p.Prime) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    Nat.card {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} = p + 1 ∧
      ∀ [Fintype {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p}]
        [∀ H : AddSubgroup (ZMod p × ZMod p), DecidablePred (· ∈ H)],
        IsNonDisjointPSEDF (p ^ 2) (p + 1) p 1
          (fun H : {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} ↦
            (H.1 : Set (ZMod p × ZMod p)).toFinset) := by
  intro _
  let _ : Fact p.Prime := ⟨hp⟩
  have hrange := range_planarLineSpread_eq_order_prime hp
  refine ⟨natCard_order_prime_subgroups_zmod_prod hp, ?_⟩
  intro _ _
  have hpart := AddSubgroup.isCongruencePartition_planarLineSpread (ZMod p)
  let H : {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} →
      AddSubgroup (ZMod p × ZMod p) := Subtype.val
  have hidx_of : ∀ i : {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p},
      ∃ idx : Option (ZMod p), AddSubgroup.planarLineSpread (ZMod p) idx = H i := fun i ↦
    Set.mem_range.mp (hrange ▸ i.2)
  have hidx_ne : ∀ {i j : {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p}},
      i ≠ j → ∀ {a b}, AddSubgroup.planarLineSpread (ZMod p) a = H i →
        AddSubgroup.planarLineSpread (ZMod p) b = H j → a ≠ b :=
    fun {i j} hij {a b} ha hb heq ↦ hij (Subtype.ext ((heq ▸ ha).symm.trans hb))
  have hmul : ∀ ⦃i j : {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p}⦄,
      i ≠ j → (H i : Set (ZMod p × ZMod p)) + (H j : Set (ZMod p × ZMod p)) = Set.univ := by
    intro i j hij
    obtain ⟨ai, hai⟩ := hidx_of i; obtain ⟨aj, haj⟩ := hidx_of j
    rw [← hai, ← haj]; exact hpart.add_eq_univ (hidx_ne hij hai haj)
  have hm : Fintype.card {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} = p + 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_order_prime_subgroups_zmod_prod hp]
  classical
  have hgp_all := thm_add_groups_i hm H Subtype.val_injective hmul
  have hgp := hgp_all.1
  rw [isNonDisjointGPSEDF_iff] at hgp
  have hv : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by rw [Fintype.card_prod, ZMod.card, sq]
  rw [isNonDisjointPSEDF_iff]
  refine ⟨hv ▸ hgp.1, hgp.2.1, fun i ↦ (hgp.2.2.1 i).trans i.2, fun i j hij g ↦ ?_⟩
  have hlam : Finset.gpsedfLambdaMatrix (Fintype.card (ZMod p × ZMod p))
      (fun i ↦ Nat.card (H i)) i j = 1 := by
    obtain ⟨ai, hai⟩ := hidx_of i; obtain ⟨aj, haj⟩ := hidx_of j
    rw [hgp_all.2.1 hij, ← hai, ← haj, hpart.disjoint (hidx_ne hij hai haj), AddSubgroup.card_bot]
  rw [Finset.gpsedfLambdaMatrix_offDiag _ _ hij] at hlam
  exact (hgp.2.2.2 hij g).trans hlam

/-- Corollary (`\label{cor:groups}` (ii), `main.tex:663`): in `DihedralGroup n` with `Odd n`,
the cyclic subgroups `⟨r 1⟩` and `⟨sr 0⟩` have orders `n` and `2`, are distinct, and form a
non-disjoint `(2 * n, 2; n, 2)`-GPSEDF (and `(2 * n, 2; 2, n)`-GPSEDF in order `⟨sr 0⟩, ⟨r 1⟩`).
-/
theorem cor_groups_ii {n : ℕ} (hn : Odd n) :
    let _ : NeZero n := ⟨hn.pos.ne'⟩
    let α : DihedralGroup n := DihedralGroup.r 1
    let β : DihedralGroup n := DihedralGroup.sr 0
    let Hα : Subgroup (DihedralGroup n) := Subgroup.zpowers α
    let Hβ : Subgroup (DihedralGroup n) := Subgroup.zpowers β
    orderOf α = n ∧ orderOf β = 2 ∧ Nat.card Hα = n ∧ Nat.card Hβ = 2 ∧ Hα ≠ Hβ ∧
      IsMulNonDisjointGPSEDF (2 * n) 2 ![n, 2]
        ![Finset.univ.filter (· ∈ Hα), Finset.univ.filter (· ∈ Hβ)] ∧
      IsMulNonDisjointGPSEDF (2 * n) 2 ![2, n]
        ![Finset.univ.filter (· ∈ Hβ), Finset.univ.filter (· ∈ Hα)] := by
  intro _ α β Hα Hβ
  have hordα : orderOf α = n := DihedralGroup.orderOf_r_one
  have hordβ : orderOf β = 2 := DihedralGroup.orderOf_sr 0
  have hcardα : Nat.card Hα = n := by rw [Nat.card_zpowers, hordα]
  have hcardβ : Nat.card Hβ = 2 := by rw [Nat.card_zpowers, hordβ]
  have hne : Hα ≠ Hβ := fun h ↦ by
    have hc : Nat.card Hα = Nat.card Hβ := congrArg (fun S : Subgroup _ ↦ Nat.card S) h
    rw [hcardα, hcardβ] at hc; obtain ⟨k, hk⟩ := hn; omega
  have hidxα : Hα.index = 2 := Nat.eq_of_mul_eq_mul_left hn.pos <| by
    have hmul := Hα.card_mul_index
    rw [hcardα, Nat.card_eq_fintype_card, DihedralGroup.card] at hmul; linarith
  have hidxβ : Hβ.index = n := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) <| by
    have hmul := Hβ.card_mul_index
    rw [hcardβ, Nat.card_eq_fintype_card, DihedralGroup.card] at hmul; linarith
  have hcop : Hα.index.Coprime Hβ.index := by rw [hidxα, hidxβ]; exact hn.coprime_two_left
  have hmul1 : (Hα : Set (DihedralGroup n)) * (Hβ : Set (DihedralGroup n)) = Set.univ :=
    lem_coprime_index hcop
  have hmul2 : (Hβ : Set (DihedralGroup n)) * (Hα : Set (DihedralGroup n)) = Set.univ :=
    lem_coprime_index hcop.symm
  classical
  have hmk : ∀ (A B : Subgroup (DihedralGroup n))
      [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (kA kB : ℕ),
      A ≠ B → Nat.card A = kA → Nat.card B = kB →
      (A : Set (DihedralGroup n)) * (B : Set (DihedralGroup n)) = Set.univ →
      (B : Set (DihedralGroup n)) * (A : Set (DihedralGroup n)) = Set.univ →
      IsMulNonDisjointGPSEDF (2 * n) 2 ![kA, kB]
        ![Finset.univ.filter (· ∈ A), Finset.univ.filter (· ∈ B)] := by
    intro A B _ _ kA kB hne' hkA hkB hAB hBA
    let H : Fin 2 → Subgroup (DihedralGroup n) := ![A, B]
    have hgp := (thm_groups_i (Fintype.card_fin 2) H
      (fun i j hij ↦ by rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
        first | rfl | exact absurd hij hne' | exact absurd hij.symm hne')
      (fun i j hij ↦ by rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
        first | exact absurd rfl hij | exact hAB | exact hBA)).1
    have hk : (fun i : Fin 2 ↦ Nat.card (H i)) = ![kA, kB] := by
      ext i; fin_cases i <;> [exact hkA; exact hkB]
    have hF : (fun i : Fin 2 ↦ (H i : Set (DihedralGroup n)).toFinset) =
        ![Finset.univ.filter (· ∈ A), Finset.univ.filter (· ∈ B)] := by
      ext i x; fin_cases i <;> exact (Set.mem_toFinset (a := x)).trans (by simp [H])
    rwa [DihedralGroup.card, hk, hF] at hgp
  exact ⟨hordα, hordβ, hcardα, hcardβ, hne,
    hmk Hα Hβ n 2 hne hcardα hcardβ hmul1 hmul2,
    hmk Hβ Hα 2 n hne.symm hcardβ hcardα hmul2 hmul1⟩

/-- Corollary (`\label{cor:groups}` (iii), `main.tex:664`): for `1 ≤ n` and distinct pairwise
coprime divisors `a : ι → ℕ` of `n`, the additive subgroups `AddSubgroup.zmultiples (a i : ZMod n)`
form a non-disjoint `(n, m; fun i ↦ n / a i)`-GPSEDF in `ZMod n`. -/
theorem cor_groups_iii {n m : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    (hm : Fintype.card ι = m) (a : ι → ℕ)
    (ha_inj : Function.Injective a) (ha_dvd : ∀ i : ι, a i ∣ n)
    (ha_cop : Pairwise fun i j ↦ Nat.Coprime (a i) (a j)) :
    let _ : NeZero n := ⟨by omega⟩
    IsNonDisjointGPSEDF n m (fun i ↦ n / a i)
      (fun i ↦ Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a i : ZMod n))) := by
  intro _
  classical
  let H : ι → AddSubgroup (ZMod n) := fun i ↦ AddSubgroup.zmultiples (a i : ZMod n)
  have hH_inj : Function.Injective H := fun i j hij ↦ ha_inj <| by
    rw [← index_zmultiples_of_dvd (ha_dvd i), ← index_zmultiples_of_dvd (ha_dvd j)]
    exact congrArg AddSubgroup.index hij
  have hadd : ∀ ⦃i j : ι⦄, i ≠ j → (H i : Set (ZMod n)) + (H j : Set (ZMod n)) = Set.univ := by
    intro i j hij
    apply lem_add_coprime_index
    rw [index_zmultiples_of_dvd (ha_dvd i), index_zmultiples_of_dvd (ha_dvd j)]
    exact ha_cop hij
  have hgp := (thm_add_groups_i hm H hH_inj hadd).1
  have hk : (fun i : ι ↦ Nat.card (H i)) = fun i ↦ n / a i :=
    funext fun i ↦ card_zmultiples_of_dvd (ha_dvd i)
  have hF : (fun i : ι ↦ (H i : Set (ZMod n)).toFinset) =
      fun i ↦ Finset.univ.filter (· ∈ AddSubgroup.zmultiples (a i : ZMod n)) := by
    ext i x; simp [H]
  rwa [ZMod.card, hk, hF] at hgp

/-! ### Non-Abelian Examples (`DihedralGroup 4`, `QuaternionGroup 2`) -/

/-- Example (`main.tex:673-691`): in `DihedralGroup 4` (`|D_8| = 8`), with `α = r 1` and
`β = sr 0`, the subgroups `H = {1, β, α^2, α^2 β}` and `K = {1, αβ, α^2, α^3 β}` satisfy
`HK = KH = D_8`, `H ∩ K = {1, α^2}`, and form a non-disjoint `(8, 2; 4, 4)`-GPSEDF with
`λ = 2`. -/
theorem example_dihedral_8 :
    let α : DihedralGroup 4 := DihedralGroup.r 1
    let β : DihedralGroup 4 := DihedralGroup.sr 0
    let HSet : Finset (DihedralGroup 4) := {1, β, α ^ 2, α ^ 2 * β}
    let KSet : Finset (DihedralGroup 4) := {1, α * β, α ^ 2, α ^ 3 * β}
    let H : Subgroup (DihedralGroup 4) :=
      { carrier := HSet, one_mem' := by decide, mul_mem' := by decide, inv_mem' := by decide }
    let K : Subgroup (DihedralGroup 4) :=
      { carrier := KSet, one_mem' := by decide, mul_mem' := by decide, inv_mem' := by decide }
    orderOf α = 4 ∧ orderOf β = 2 ∧
      (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) = Set.univ ∧
      (K : Set (DihedralGroup 4)) * (H : Set (DihedralGroup 4)) = Set.univ ∧
      (H ⊓ K : Set (DihedralGroup 4)) = {1, α ^ 2} ∧
      IsMulNonDisjointGPSEDF 8 2 ![4, 4] ![HSet, KSet] ∧
      Finset.gpsedfLambdaMatrix 8 ![4, 4] = !![0, 2; 2, 0] := by
  intro α β HSet KSet H K
  have hordα : orderOf α = 4 := DihedralGroup.orderOf_r_one
  have hordβ : orderOf β = 2 := DihedralGroup.orderOf_sr 0
  have hHK : (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun g ↦
      let ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ HSet, ∃ b ∈ KSet, a * b = g := by
        rcases g with m | m <;> fin_cases m <;> decide
      Set.mem_mul.mpr ⟨a, ha, b, hb, hab⟩
  have hKH : (K : Set (DihedralGroup 4)) * (H : Set (DihedralGroup 4)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun g ↦
      let ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ KSet, ∃ b ∈ HSet, a * b = g := by
        rcases g with m | m <;> fin_cases m <;> decide
      Set.mem_mul.mpr ⟨a, ha, b, hb, hab⟩
  have hinf : (H ⊓ K : Set (DihedralGroup 4)) = {1, α ^ 2} := by
    ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    change g ∈ HSet ∧ g ∈ KSet ↔ g = 1 ∨ g = α ^ 2
    rcases g with m | m <;> fin_cases m <;> decide
  have hne : H ≠ K := fun heq ↦ by
    have hmem : β ∈ KSet := show β ∈ (K : Set (DihedralGroup 4)) from
      heq ▸ show β ∈ (H : Set (DihedralGroup 4)) from (by decide : β ∈ HSet)
    exact absurd hmem (by decide)
  classical
  let F : Fin 2 → Subgroup (DihedralGroup 4) := ![H, K]
  have hgp := (thm_groups_i (Fintype.card_fin 2) F
    (fun i j hij ↦ by rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
      first | rfl | exact absurd hij hne | exact absurd hij.symm hne)
    (fun i j hij ↦ by rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl <;>
      first | exact absurd rfl hij | exact hHK | exact hKH)).1
  have hcardH : Nat.card H = 4 := by
    have h1 : Nat.card H = #HSet := by rw [Nat.card_eq_fintype_card]; convert Fintype.card_coe HSet
    rw [h1]; decide
  have hcardK : Nat.card K = 4 := by
    have h1 : Nat.card K = #KSet := by rw [Nat.card_eq_fintype_card]; convert Fintype.card_coe KSet
    rw [h1]; decide
  have hk : (fun i : Fin 2 ↦ Nat.card (F i)) = ![4, 4] := by
    ext i; fin_cases i <;> [exact hcardH; exact hcardK]
  have hF : (fun i : Fin 2 ↦ (F i : Set (DihedralGroup 4)).toFinset) = ![HSet, KSet] := by
    ext i x; rcases finTwo_eq i with rfl | rfl
    · simp only [F, Matrix.cons_val_zero]; exact Set.mem_toFinset (a := x)
    · simp only [F, Matrix.cons_val_one]; exact Set.mem_toFinset (a := x)
  rw [DihedralGroup.card, hk, hF] at hgp
  have hmat : Finset.gpsedfLambdaMatrix 8 ![4, 4] = !![0, 2; 2, 0] := by
    ext i j; simp only [Finset.gpsedfLambdaMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
  exact ⟨hordα, hordβ, hHK, hKH, hinf, hgp, hmat⟩

/-- Example (`main.tex:693-710`): in `QuaternionGroup 2` (`|Q_8| = 8`), `⟨i⟩` and `⟨j⟩` form a
non-disjoint `(8, 2, 4, 2)`-PSEDF, and `⟨i⟩`, `⟨j⟩`, `⟨k⟩` (`k = i * j`) form a non-disjoint
`(8, 3, 4, 2)`-PSEDF. -/
theorem example_quaternion_8 :
    let i : QuaternionGroup 2 := QuaternionGroup.a 1
    let j : QuaternionGroup 2 := QuaternionGroup.xa 0
    let k : QuaternionGroup 2 := i * j
    let Hi := Subgroup.zpowers i
    let Hj := Subgroup.zpowers j
    let Hk := Subgroup.zpowers k
    let Fi := Finset.univ.filter (· ∈ Hi)
    let Fj := Finset.univ.filter (· ∈ Hj)
    let Fk := Finset.univ.filter (· ∈ Hk)
    orderOf i = 4 ∧ orderOf j = 4 ∧ orderOf k = 4 ∧
      IsMulNonDisjointPSEDF 8 2 4 2 ![Fi, Fj] ∧
      IsMulNonDisjointPSEDF 8 3 4 2 ![Fi, Fj, Fk] := by
  intro i j k Hi Hj Hk Fi Fj Fk
  have hord_i : orderOf i = 4 := QuaternionGroup.orderOf_a_one
  have hord_j : orderOf j = 4 := QuaternionGroup.orderOf_xa 0
  have hord_k : orderOf k = 4 := by
    rw [show k = QuaternionGroup.xa 3 by decide]; exact QuaternionGroup.orderOf_xa 3
  let Si : Finset (QuaternionGroup 2) := {1, i, i ^ 2, i ^ 3}
  let Sj : Finset (QuaternionGroup 2) := {1, j, j ^ 2, j ^ 3}
  let Sk : Finset (QuaternionGroup 2) := {1, k, k ^ 2, k ^ 3}
  have hF_eq : ∀ (x : QuaternionGroup 2) (S : Finset (QuaternionGroup 2)),
      orderOf x = 4 → S = {1, x, x ^ 2, x ^ 3} → #S = 4 →
      Finset.univ.filter (· ∈ Subgroup.zpowers x) = S := fun x S hord hSeq hScard ↦ by
    refine (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
    · rw [hSeq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hy with hy1 | hyx | hy2 | hy3
      · rw [hy1]; exact (Subgroup.zpowers x).one_mem
      · rw [hyx]; exact Subgroup.mem_zpowers x
      · rw [hy2]; exact (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) 2
      · rw [hy3]; exact (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) 3
    · rw [card_filter_subgroup, Nat.card_zpowers, hord, hScard]
  have hFi_eq : Fi = Si := hF_eq i Si hord_i rfl (by decide)
  have hFj_eq : Fj = Sj := hF_eq j Sj hord_j rfl (by decide)
  have hFk_eq : Fk = Sk := hF_eq k Sk hord_k rfl (by decide)
  let Gfam : Fin 3 → Subgroup (QuaternionGroup 2) := ![Hi, Hj, Hk]
  let Ffam : Fin 3 → Finset (QuaternionGroup 2) := ![Fi, Fj, Fk]
  let Sfam : Fin 3 → Finset (QuaternionGroup 2) := ![Si, Sj, Sk]
  classical
  have hGF : ∀ r : Fin 3, Finset.univ.filter (· ∈ Gfam r) = Ffam r :=
    fun r ↦ by fin_cases r <;> rfl
  have hGS : ∀ r : Fin 3, Finset.univ.filter (· ∈ Gfam r) = Sfam r :=
    fun r ↦ by fin_cases r <;> [exact hFi_eq; exact hFj_eq; exact hFk_eq]
  have hGinj : Function.Injective Gfam := fun r s hrs ↦ by
    have hS : Sfam r = Sfam s := by rw [← hGS r, ← hGS s]; simp [hrs]
    fin_cases r <;> fin_cases s <;> first | rfl | exact absurd hS (by decide)
  have hmul : ∀ ⦃r s : Fin 3⦄, r ≠ s →
      (Gfam r : Set (QuaternionGroup 2)) * (Gfam s : Set (QuaternionGroup 2)) = Set.univ := by
    intro r s hrs
    refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    have hex : ∃ a ∈ Sfam r, ∃ b ∈ Sfam s, a * b = g := by
      fin_cases r <;> fin_cases s <;>
        first | exact absurd rfl hrs | (rcases g with m | m <;> fin_cases m <;> decide)
    obtain ⟨a, ha, b, hb, hab⟩ := hex
    rw [← hGS r, Finset.mem_filter] at ha; rw [← hGS s, Finset.mem_filter] at hb
    exact Set.mem_mul.mpr ⟨a, ha.2, b, hb.2, hab⟩
  have hgp := (thm_groups_i (Fintype.card_fin 3) Gfam hGinj hmul).1
  rw [isMulNonDisjointGPSEDF_iff] at hgp
  have hGcard : ∀ r : Fin 3, Nat.card (Gfam r) = 4 := fun r ↦ by
    fin_cases r
    · exact (Nat.card_zpowers i).trans hord_i
    · exact (Nat.card_zpowers j).trans hord_j
    · exact (Nat.card_zpowers k).trans hord_k
  have hFcard : ∀ r : Fin 3, #(Ffam r) = 4 := fun r ↦ by
    fin_cases r
    · change #Fi = 4; rw [hFi_eq]; decide
    · change #Fj = 4; rw [hFj_eq]; decide
    · change #Fk = 4; rw [hFk_eq]; decide
  have hGr : ∀ r : Fin 3, (Gfam r : Set (QuaternionGroup 2)).toFinset = Ffam r := fun r ↦ by
    rw [← hGF r]; ext x; exact (Set.mem_toFinset (a := x)).trans (by simp)
  have hv : Fintype.card (QuaternionGroup 2) = 8 := by rw [QuaternionGroup.card]
  have hp3 : IsMulNonDisjointPSEDF 8 3 4 2 ![Fi, Fj, Fk] := by
    rw [isMulNonDisjointPSEDF_iff]
    refine ⟨hv, Fintype.card_fin 3, hFcard, fun r s hrs g ↦ ?_⟩
    have hdiff := hgp.2.2.2 hrs g
    rwa [hv, hGcard r, hGcard s, hGr r, hGr s] at hdiff
  have hp2 : IsMulNonDisjointPSEDF 8 2 4 2 ![Fi, Fj] := by
    rw [isMulNonDisjointPSEDF_iff] at hp3 ⊢
    refine ⟨hp3.1, Fintype.card_fin 2, fun r ↦ by fin_cases r <;> [exact hFcard 0; exact hFcard 1],
      fun r s hrs g ↦ ?_⟩
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · exact hp3.2.2.2 (by decide : (0 : Fin 3) ≠ 1) g
    · exact hp3.2.2.2 (by decide : (1 : Fin 3) ≠ 0) g
    · exact absurd rfl hrs
  exact ⟨hord_i, hord_j, hord_k, hp2, hp3⟩

end

end Papers.arxiv_2403_16284
