module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings with $u-1$ Quasinilpotent for Each Unit $u$",
   arXiv:2402.15455v1, https://arxiv.org/abs/2402.15455, DOI:
   https://doi.org/10.1142/s0219498825502470. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2402_15455.BasicConstructions
public import Papers.arxiv_2402_15455.StructureAndSemipotent
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.GroupTheory.LocallyFinite
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Abel
import TauCeti.RingTheory.Jacobson.Basic

/-!
# UQ and UJ Group Rings

This module formalizes Section 4 of `arXiv:2402.15455v1` (*Rings with $u - 1$ quasinilpotent for
each unit $u$*, by Peter Danchev, Arash Javan, Omid Hasanzadeh, and Ahmad Moussavi),
characterizing when a group ring $R G$ is a UQ ring or a UJ ring, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2402_15455.geomPartialSum`,
  `Papers.arxiv_2402_15455.IsUQRing.isUnit_sum_pow_of_even`,
  `Papers.arxiv_2402_15455.IsUQRing.isQuasinilpotent_sum_pow_of_odd`: geometric partial sums
  $f_n(a) = \sum_{k=0}^n a^k$ of a unit $a$ in a UQ ring are units for even $n$ and quasinilpotent
  for odd $n$.
- `Papers.arxiv_2402_15455.isGoodSubring_singleOneRingHom_range`,
  `Papers.arxiv_2402_15455.isGoodSubring_subgroup_mapDomainRingHom_range`,
  `Papers.arxiv_2402_15455.isUQRing_of_monoidAlgebra`,
  `Papers.arxiv_2402_15455.isPGroup_two_of_isUQRing_monoidAlgebra`,
  `Papers.arxiv_2402_15455.isUQRing_and_isPGroup_two_of_monoidAlgebra`: if $R G$ is a UQ ring,
  then $R$ is a UQ ring and (for nontrivial $R$) $G$ is a $2$-group.
- `Papers.arxiv_2402_15455.isNilpotent_of_mem_ker_augmentation_of_two_eq_zero`,
  `Papers.arxiv_2402_15455.ker_mapRingHom_jacobson_le_jacobson`: Connell's nil-augmentation
  lemma for locally finite $2$-groups in characteristic $2$ and Chen–Nicholson's inclusion
  $J(R) G \subseteq J(R G)$ for locally finite groups.
- `Papers.arxiv_2402_15455.augmentationIdeal_le_jacobson_of_isLocallyFinite_of_isPGroup_two`:
  $\Delta(R G) \subseteq J(R G)$ when $R$ is a UQ ring and $G$ is a locally finite $2$-group.
- `Papers.arxiv_2402_15455.isUQRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup_two`,
  `Papers.arxiv_2402_15455.isUQRing_monoidAlgebra_iff_of_isLocallyFinite`: sufficiency and full
  characterization of UQ group rings over locally finite groups.
- `Papers.arxiv_2402_15455.isUJRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup_two`:
  if $R$ is a UJ ring and $G$ is a locally finite $2$-group, then $R G$ is a UJ ring.

## Source correspondence

- `main.tex` Section 4 (`arXiv:2402.15455v1`):
  - Lemma 4.3 (`\label{sequ}`, lines 803–815): `geomPartialSum`,
    `IsUQRing.isUnit_sum_pow_of_even`, `IsUQRing.isQuasinilpotent_sum_pow_of_odd`.
  - Theorem 4.4 (`\label{UQgroupring}`, lines 819–830): `isGoodSubring_singleOneRingHom_range`,
    `isGoodSubring_subgroup_mapDomainRingHom_range`, `isUQRing_of_monoidAlgebra`,
    `isPGroup_two_of_isUQRing_monoidAlgebra`, `isUQRing_and_isPGroup_two_of_monoidAlgebra`.
  - Lemma 4.5 (`\label{Delta subset Jaco}`, lines 832–841):
    `isNilpotent_of_mem_ker_augmentation_of_two_eq_zero`,
    `ker_mapRingHom_jacobson_le_jacobson`,
    `augmentationIdeal_le_jacobson_of_isLocallyFinite_of_isPGroup_two`.
  - Proposition 4.6 (`\label{locallyfinite}`, lines 845–851):
    `isUQRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup_two`,
    `isUQRing_monoidAlgebra_iff_of_isLocallyFinite`.
  - Theorem 4.7 (`\label{UJgroupring}`, lines 855–863):
    `isUJRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15455

open MonoidAlgebra PaperLib TauCeti.MonoidAlgebra

/-! ### 1. Geometric Partial Sums of Units in UQ Rings -/

section GeometricPartialSums

variable {R : Type*} [Ring R]

/-- The geometric partial sum $f_n(a) = 1 + a + a^2 + \dots + a^n = \sum_{k=0}^n a^k$. -/
def geomPartialSum (a : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), a ^ k

theorem geomPartialSum_def (a : R) (n : ℕ) :
    geomPartialSum a n = ∑ k ∈ Finset.range (n + 1), a ^ k := by
  rfl

@[simp]
theorem geomPartialSum_zero (a : R) : geomPartialSum a 0 = 1 := by
  simp [geomPartialSum_def]

theorem geomPartialSum_succ (a : R) (n : ℕ) :
    geomPartialSum a (n + 1) = geomPartialSum a n + a ^ (n + 1) := by
  rw [geomPartialSum_def, geomPartialSum_def, Finset.sum_range_succ]

theorem geomPartialSum_succ_eq_one_add_mul (a : R) (n : ℕ) :
    geomPartialSum a (n + 1) = 1 + a * geomPartialSum a n := by
  induction n with
  | zero => simp [geomPartialSum_succ]
  | succ m ih =>
    calc
      geomPartialSum a (m + 1 + 1) = geomPartialSum a (m + 1) + a ^ (m + 1 + 1) :=
        geomPartialSum_succ a (m + 1)
      _ = 1 + a * geomPartialSum a m + a ^ (m + 1 + 1) := by rw [ih]
      _ = 1 + a * (geomPartialSum a m + a ^ (m + 1)) := by rw [mul_add, ← pow_succ', add_assoc]
      _ = 1 + a * geomPartialSum a (m + 1) := by rw [geomPartialSum_succ]

private theorem geomPartialSum_two_mul (a : R) (m : ℕ) :
    geomPartialSum a (2 * m) =
      1 + (1 + a) * ∑ j ∈ Finset.range m, a ^ (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hstep, geomPartialSum_succ, geomPartialSum_succ, ih, Finset.sum_range_succ, mul_add]
    have hterm : (1 + a) * a ^ (2 * k + 1) = a ^ (2 * k + 1) + a ^ (2 * k + 1 + 1) := by
      rw [add_mul, one_mul, ← pow_succ']
    rw [hterm]
    abel

/-- If $R$ is a UQ ring, $a \in U(R)$, and $n$ is even, then $\sum_{k=0}^n a^k \in U(R)$. -/
theorem IsUQRing.isUnit_sum_pow_of_even [IsUQRing R] {a : R} (ha : IsUnit a) {n : ℕ}
    (hn : Even n) : IsUnit (∑ k ∈ Finset.range (n + 1), a ^ k) := by
  rcases hn with ⟨m, rfl⟩
  rw [← two_mul, ← geomPartialSum_def, geomPartialSum_two_mul]
  have hq : Ring.IsQuasinilpotent (1 + a) := IsUQRing.isQuasinilpotent_one_add ha
  have hcomm : Commute (∑ j ∈ Finset.range m, a ^ (2 * j + 1)) (1 + a) := by
    apply Commute.sum_left
    intro j _
    exact (Commute.one_right _).add_right ((Commute.refl a).pow_left (2 * j + 1))
  exact isQuasinilpotent_isUnit_one_add_mul hq hcomm

/-- Named-sum form of `IsUQRing.isUnit_sum_pow_of_even`. -/
theorem IsUQRing.isUnit_geomPartialSum_of_even [IsUQRing R] {a : R} (ha : IsUnit a) {n : ℕ}
    (hn : Even n) : IsUnit (geomPartialSum a n) :=
  IsUQRing.isUnit_sum_pow_of_even ha hn

/-- If $R$ is a UQ ring, $a \in U(R)$, and $n$ is odd, then $\sum_{k=0}^n a^k \in QN(R)$. -/
theorem IsUQRing.isQuasinilpotent_sum_pow_of_odd [IsUQRing R] {a : R} (ha : IsUnit a) {n : ℕ}
    (hn : Odd n) : Ring.IsQuasinilpotent (∑ k ∈ Finset.range (n + 1), a ^ k) := by
  rcases hn with ⟨m, rfl⟩
  rw [← geomPartialSum_def, geomPartialSum_succ_eq_one_add_mul]
  have hfm : IsUnit (geomPartialSum a (2 * m)) :=
    IsUQRing.isUnit_geomPartialSum_of_even ha ⟨m, two_mul m⟩
  exact IsUQRing.isQuasinilpotent_one_add (ha.mul hfm)

/-- Named-sum form of `IsUQRing.isQuasinilpotent_sum_pow_of_odd`. -/
theorem IsUQRing.isQuasinilpotent_geomPartialSum_of_odd [IsUQRing R] {a : R} (ha : IsUnit a)
    {n : ℕ} (hn : Odd n) : Ring.IsQuasinilpotent (geomPartialSum a n) :=
  IsUQRing.isQuasinilpotent_sum_pow_of_odd ha hn

end GeometricPartialSums

/-! ### 2. Necessary Conditions for UQ Group Rings -/

section NecessaryConditions

/-- The scalar subring $R \cdot 1_G \le R G$ is a good subring of the group ring $R G$. -/
theorem isGoodSubring_singleOneRingHom_range (R G : Type*) [Ring R] [Group G] :
    IsGoodSubring (MonoidAlgebra.singleOneRingHom.range : Subring (MonoidAlgebra R G)) := by
  let i : R →+* MonoidAlgebra R G := MonoidAlgebra.singleOneRingHom
  rw [isGoodSubring_iff]
  rintro ⟨_, r, rfl⟩ hs
  have hr : IsUnit r := by
    have hmap := hs.map (augmentation R G)
    simpa [i, singleOneRingHom] using hmap
  exact hr.map i.rangeRestrict

private theorem coeff_comapDomain_subtype {R G : Type*} [Semiring R] [Group G]
    (H : Subgroup G) (v : MonoidAlgebra R G) (h : H) :
    (MonoidAlgebra.comapDomain H.subtype H.subtype_injective v).coeff h = v.coeff (h : G) := by
  rw [MonoidAlgebra.coeff_comapDomain, Finsupp.comapDomain_apply]
  rfl

private theorem coeff_one_subgroup {R G : Type*} [Semiring R] [Group G]
    (H : Subgroup G) (h : H) :
    (1 : MonoidAlgebra R G).coeff (h : G) = (1 : MonoidAlgebra R H).coeff h := by
  by_cases hh : h = 1
  · subst hh
    simp [MonoidAlgebra.one_def]
  · have hhG : (h : G) ≠ 1 := fun hc ↦ hh (Subtype.ext hc)
    rw [MonoidAlgebra.one_def, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hhG, Finsupp.single_eq_of_ne hh]

/-- For every subgroup $H \le G$, the image of $R H$ in $R G$ is a good subring. -/
theorem isGoodSubring_subgroup_mapDomainRingHom_range {R G : Type*} [Ring R] [Group G]
    (H : Subgroup G) :
    IsGoodSubring ((MonoidAlgebra.mapDomainRingHom R H.subtype).range) := by
  let ι : MonoidAlgebra R H →+* MonoidAlgebra R G := MonoidAlgebra.mapDomainRingHom R H.subtype
  rw [isGoodSubring_iff]
  rintro ⟨_, u, rfl⟩ hs
  rcases hs with ⟨w, hw⟩
  let v : MonoidAlgebra R G := ↑w⁻¹
  let vH : MonoidAlgebra R H := MonoidAlgebra.comapDomain H.subtype H.subtype_injective v
  have hvu : v * ι u = 1 := by
    have hinv : (↑w⁻¹ : MonoidAlgebra R G) * (w : MonoidAlgebra R G) = 1 := w.inv_mul
    rwa [hw] at hinv
  have huv : ι u * v = 1 := by
    have hinv : (w : MonoidAlgebra R G) * (↑w⁻¹ : MonoidAlgebra R G) = 1 := w.mul_inv
    rwa [hw] at hinv
  have hvHu : vH * u = 1 := by
    ext h
    rw [coeff_mul_apply_right]
    have rhs := congr_arg (fun z : MonoidAlgebra R G ↦ z.coeff (h : G)) hvu
    rw [coeff_mul_apply_right] at rhs
    have hmap : (ι u).coeff.sum (fun g r ↦ v.coeff ((h : G) * g⁻¹) * r) =
        u.coeff.sum (fun k r ↦ v.coeff ((h : G) * (k : G)⁻¹) * r) := by
      change (Finsupp.mapDomain H.subtype u.coeff).sum (fun g r ↦ v.coeff ((h : G) * g⁻¹) * r) = _
      exact Finsupp.sum_mapDomain_index (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)
    calc
      u.coeff.sum (fun k r ↦ vH.coeff (h * k⁻¹) * r)
          = u.coeff.sum (fun k r ↦ v.coeff ((h : G) * (k : G)⁻¹) * r) := by
            refine Finsupp.sum_congr fun k _ ↦ ?_
            rw [coeff_comapDomain_subtype H v (h * k⁻¹), Subgroup.coe_mul, Subgroup.coe_inv]
      _ = (1 : MonoidAlgebra R G).coeff (h : G) := by rw [← hmap, rhs]
      _ = (1 : MonoidAlgebra R H).coeff h := coeff_one_subgroup H h
  have huvH : u * vH = 1 := by
    ext h
    rw [coeff_mul_apply_left]
    have rhs := congr_arg (fun z : MonoidAlgebra R G ↦ z.coeff (h : G)) huv
    rw [coeff_mul_apply_left] at rhs
    have hmap : (ι u).coeff.sum (fun g r ↦ r * v.coeff (g⁻¹ * (h : G))) =
        u.coeff.sum (fun k r ↦ r * v.coeff ((k : G)⁻¹ * (h : G))) := by
      change (Finsupp.mapDomain H.subtype u.coeff).sum (fun g r ↦ r * v.coeff (g⁻¹ * (h : G))) = _
      exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
    calc
      u.coeff.sum (fun k r ↦ r * vH.coeff (k⁻¹ * h))
          = u.coeff.sum (fun k r ↦ r * v.coeff ((k : G)⁻¹ * (h : G))) := by
            refine Finsupp.sum_congr fun k _ ↦ ?_
            rw [coeff_comapDomain_subtype H v (k⁻¹ * h), Subgroup.coe_mul, Subgroup.coe_inv]
      _ = (1 : MonoidAlgebra R G).coeff (h : G) := by rw [← hmap, rhs]
      _ = (1 : MonoidAlgebra R H).coeff h := coeff_one_subgroup H h
  have huUnit : IsUnit u := ⟨⟨u, vH, huvH, hvHu⟩, rfl⟩
  exact huUnit.map ι.rangeRestrict

private noncomputable def ringEquivRangeOfInjective {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (hf : Function.Injective f) : A ≃+* f.range :=
  RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congr_arg Subtype.val h), f.rangeRestrict_surjective⟩

/-- If $R G$ is a UQ ring, then for every subgroup $H \le G$, $R H$ is a UQ ring. -/
theorem isUQRing_subgroup_monoidAlgebra {R G : Type*} [Ring R] [Group G]
    [IsUQRing (MonoidAlgebra R G)] (H : Subgroup G) :
    IsUQRing (MonoidAlgebra R H) := by
  let ι : MonoidAlgebra R H →+* MonoidAlgebra R G := MonoidAlgebra.mapDomainRingHom R H.subtype
  have hinj : Function.Injective ι := fun _ _ hxy ↦
    MonoidAlgebra.coeff_injective
      (Finsupp.mapDomain_injective H.subtype_injective (congr_arg MonoidAlgebra.coeff hxy))
  have hRange : IsUQRing ι.range := (isGoodSubring_subgroup_mapDomainRingHom_range H).isUQRing
  exact (isUQRing_ringEquiv_iff (ringEquivRangeOfInjective ι hinj)).mpr hRange

/-- If $R G$ is a UQ ring, then the coefficient ring $R$ is a UQ ring. -/
theorem isUQRing_of_monoidAlgebra {R G : Type*} [Ring R] [Group G]
    [IsUQRing (MonoidAlgebra R G)] : IsUQRing R := by
  let i : R →+* MonoidAlgebra R G := MonoidAlgebra.singleOneRingHom
  have hinj : Function.Injective i := by
    intro x y hxy
    have := congr_arg (augmentation R G) hxy
    simpa [i, singleOneRingHom] using this
  have hRange : IsUQRing i.range := (isGoodSubring_singleOneRingHom_range R G).isUQRing
  exact (isUQRing_ringEquiv_iff (ringEquivRangeOfInjective i hinj)).mpr hRange

private theorem zpow_injective_of_not_isOfFinOrder {G : Type*} [Group G] {g : G}
    (hg : ¬ IsOfFinOrder g) : Function.Injective (fun k : ℤ ↦ g ^ k) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  have hlt : a < b ∨ b < a := lt_or_gt_of_ne hne
  have hex : ∃ n : ℕ, 0 < n ∧ g ^ n = 1 := by
    rcases hlt with h | h
    · refine ⟨(b - a).toNat, by omega, ?_⟩
      have hz : g ^ (b - a) = 1 := by rw [zpow_sub, hab, mul_inv_cancel]
      have hcast : ((b - a).toNat : ℤ) = b - a := by omega
      rwa [← zpow_natCast, hcast]
    · refine ⟨(a - b).toNat, by omega, ?_⟩
      have hz : g ^ (a - b) = 1 := by rw [zpow_sub, hab, mul_inv_cancel]
      have hcast : ((a - b).toNat : ℤ) = a - b := by omega
      rwa [← zpow_natCast, hcast]
  rcases hex with ⟨n, hn0, hgn⟩
  exact hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn0, hgn⟩)

private noncomputable def mulEquivZPowersOfNotIsOfFinOrder {G : Type*} [Group G] {g : G}
    (hg : ¬ IsOfFinOrder g) : Multiplicative ℤ ≃* Subgroup.zpowers g :=
  let φ : Multiplicative ℤ →* Subgroup.zpowers g :=
    { toFun := fun x ↦ ⟨g ^ Multiplicative.toAdd x, Multiplicative.toAdd x, rfl⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp [toAdd_mul, zpow_add]) }
  MulEquiv.ofBijective φ
    ⟨fun x y hxy ↦ Multiplicative.toAdd.injective
        (zpow_injective_of_not_isOfFinOrder hg (congr_arg Subtype.val hxy)),
      fun ⟨_, k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, Subtype.ext hk⟩⟩

private theorem isUnit_single_one {R G : Type*} [Ring R] [Group G] (g : G) :
    IsUnit (single g (1 : R)) :=
  ⟨⟨single g 1, single g⁻¹ 1,
    by rw [single_mul_single, mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def],
    by rw [single_mul_single, inv_mul_cancel, one_mul, ← MonoidAlgebra.one_def]⟩, rfl⟩

private theorem not_isUQRing_monoidAlgebra_multiplicative_int (R : Type*) [Ring R]
    [Nontrivial R] : ¬ IsUQRing (MonoidAlgebra R (Multiplicative ℤ)) := by
  intro hUQ
  let t : Multiplicative ℤ := Multiplicative.ofAdd 1
  have ht : IsUnit (single t (1 : R)) := isUnit_single_one t
  have hu : IsUnit (∑ k ∈ Finset.range 3, (single t (1 : R)) ^ k) :=
    IsUQRing.isUnit_sum_pow_of_even ht ⟨1, rfl⟩
  rcases hu with ⟨u0, hu0⟩
  let u : MonoidAlgebra R (Multiplicative ℤ) := ∑ k ∈ Finset.range 3, (single t (1 : R)) ^ k
  let v : MonoidAlgebra R (Multiplicative ℤ) := ↑u0⁻¹
  have hvu : v * u = 1 := by
    have hinv : (↑u0⁻¹ : MonoidAlgebra R (Multiplicative ℤ)) * u0 = 1 := u0.inv_mul
    rwa [hu0] at hinv
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, zero_mul] at hvu
    exact zero_ne_one hvu
  have hsupp : v.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hv_ne)
  classical
  let S : Finset ℤ := v.coeff.support.image Multiplicative.toAdd
  have hS : S.Nonempty := hsupp.image _
  let a : ℤ := S.min' hS
  let b : ℤ := S.max' hS
  have hab : a ≤ b := Finset.min'_le S _ (Finset.max'_mem S hS)
  have ha_mem : a ∈ S := Finset.min'_mem S hS
  have hb_mem : b ∈ S := Finset.max'_mem S hS
  have ha_nz : v.coeff (Multiplicative.ofAdd a) ≠ 0 := by
    rcases Finset.mem_image.mp ha_mem with ⟨x, hx, hxa⟩
    rw [← hxa, ofAdd_toAdd]
    exact Finsupp.mem_support_iff.mp hx
  have hb_nz : v.coeff (Multiplicative.ofAdd b) ≠ 0 := by
    rcases Finset.mem_image.mp hb_mem with ⟨x, hx, hxb⟩
    rw [← hxb, ofAdd_toAdd]
    exact Finsupp.mem_support_iff.mp hx
  have hout : ∀ k : ℤ, (k < a ∨ b < k) → v.coeff (Multiplicative.ofAdd k) = 0 := by
    intro k hk
    by_contra hknz
    have hkS : k ∈ S := Finset.mem_image.mpr
      ⟨Multiplicative.ofAdd k, Finsupp.mem_support_iff.mpr hknz, toAdd_ofAdd k⟩
    rcases hk with hlt | hgt
    · exact not_le_of_gt hlt (Finset.min'_le S k hkS)
    · exact not_le_of_gt hgt (Finset.le_max' S k hkS)
  have hu_expand : u = single (Multiplicative.ofAdd 0) 1 +
      single (Multiplicative.ofAdd 1) 1 + single (Multiplicative.ofAdd 2) 1 := by
    simp only [u, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, single_pow, one_pow]
    have ht2 : t ^ 2 = Multiplicative.ofAdd 2 := by
      rw [sq, ← ofAdd_add]
      rfl
    rw [ht2]
    rfl
  have hcoeff : ∀ k : ℤ, (v * u).coeff (Multiplicative.ofAdd k) =
      v.coeff (Multiplicative.ofAdd k) + v.coeff (Multiplicative.ofAdd (k - 1)) +
        v.coeff (Multiplicative.ofAdd (k - 2)) := by
    intro k
    rw [hu_expand, mul_add, mul_add]
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_single_apply, mul_one,
      ← ofAdd_neg, ← ofAdd_add, neg_zero, add_zero, sub_eq_add_neg]
  have ha0 : a = 0 := by
    have h1 := congr_arg (fun z : MonoidAlgebra R (Multiplicative ℤ) ↦
      z.coeff (Multiplicative.ofAdd a)) hvu
    rw [hcoeff a, hout (a - 1) (Or.inl (by omega)), hout (a - 2) (Or.inl (by omega)),
      add_zero, add_zero] at h1
    by_contra ha_ne
    have h1z : (1 : MonoidAlgebra R (Multiplicative ℤ)).coeff (Multiplicative.ofAdd a) = 0 := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      intro heq
      exact ha_ne (ofAdd_eq_one.mp heq)
    exact ha_nz (h1.trans h1z)
  have hb2 : b + 2 = 0 := by
    have h1 := congr_arg (fun z : MonoidAlgebra R (Multiplicative ℤ) ↦
      z.coeff (Multiplicative.ofAdd (b + 2))) hvu
    have hsub2 : b + 2 - 2 = b := by omega
    rw [hcoeff (b + 2), hout (b + 2) (Or.inr (by omega)), hout (b + 2 - 1) (Or.inr (by omega)),
      hsub2, zero_add, zero_add] at h1
    by_contra hb_ne
    have h1z :
        (1 : MonoidAlgebra R (Multiplicative ℤ)).coeff (Multiplicative.ofAdd (b + 2)) = 0 := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      intro heq
      exact hb_ne (ofAdd_eq_one.mp heq)
    exact hb_nz (h1.trans h1z)
  omega

private theorem exists_eq_two_pow_of_forall_prime_dvd :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ k : ℕ, n = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 hall
    by_cases hn1 : n = 1
    · exact ⟨0, hn1⟩
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin2 : n.minFac = 2 := hall n.minFac hp hdvd
      rw [hmin2] at hdvd
      rcases hdvd with ⟨m, rfl⟩
      have hm0 : 0 < m := by omega
      have hmlt : m < 2 * m := by omega
      rcases ih m hmlt hm0 (fun p hp hpm ↦ hall p hp (dvd_mul_of_dvd_right hpm 2)) with ⟨k, rfl⟩
      exact ⟨k + 1, by rw [pow_succ']⟩

private theorem one_sub_mul_sum_range_pow {R : Type*} [Ring R] (a : R) :
    ∀ n : ℕ, (1 - a) * ∑ k ∈ Finset.range n, a ^ k = 1 - a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_sum_range_pow a n]
    have hterm : (1 - a) * a ^ n = a ^ n - a ^ (n + 1) := by
      rw [sub_mul, one_mul, ← pow_succ']
    rw [hterm]
    abel

/-- If $R$ is a nontrivial ring and $R G$ is a UQ ring, then $G$ is a $2$-group. -/
theorem isPGroup_two_of_isUQRing_monoidAlgebra {R G : Type*} [Ring R] [Nontrivial R] [Group G]
    [IsUQRing (MonoidAlgebra R G)] : IsPGroup 2 G := by
  rw [isPGroup_iff_orderOf_dvd_pow]
  intro g
  have hfin : IsOfFinOrder g := by
    by_contra hinf
    have hZ : IsUQRing (MonoidAlgebra R (Subgroup.zpowers g)) :=
      isUQRing_subgroup_monoidAlgebra (Subgroup.zpowers g)
    have hMZ : IsUQRing (MonoidAlgebra R (Multiplicative ℤ)) :=
      (isUQRing_ringEquiv_iff
        (MonoidAlgebra.mapDomainRingEquiv R (mulEquivZPowersOfNotIsOfFinOrder hinf))).mpr hZ
    exact not_isUQRing_monoidAlgebra_multiplicative_int R hMZ
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  suffices hall : ∀ p : ℕ, p.Prime → p ∣ orderOf g → p = 2 by
    rcases exists_eq_two_pow_of_forall_prime_dvd (orderOf g) hpos hall with ⟨k, hk⟩
    exact ⟨k, hk ▸ dvd_rfl⟩
  intro p hp hpdvd
  by_contra hp2
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rcases hodd with ⟨m, hp_eq⟩
  let d : ℕ := orderOf g / p
  let h : G := g ^ d
  have hdp : p * d = orderOf g := Nat.mul_div_cancel' hpdvd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    rw [hd0, mul_zero] at hdp
    omega
  have hd_dvd : d ∣ orderOf g := ⟨p, by rw [mul_comm, hdp]⟩
  have hord : orderOf h = p := by
    rw [hfin.orderOf_pow, Nat.gcd_eq_right hd_dvd]
    exact Nat.div_eq_of_eq_mul_left hd_pos hdp.symm
  have hhp : h ^ p = 1 := hord ▸ pow_orderOf_eq_one h
  have hh_ne : h ≠ 1 := by
    intro hh1
    rw [hh1, orderOf_one] at hord
    exact hp.ne_one hord.symm
  let a : MonoidAlgebra R G := single h (1 : R)
  have ha : IsUnit a := isUnit_single_one h
  have heven : Even (p - 1) := ⟨m, by omega⟩
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hsUnit : IsUnit (∑ k ∈ Finset.range p, a ^ k) := by
    rw [← hp_sub]
    exact IsUQRing.isUnit_sum_pow_of_even ha heven
  have hap : a ^ p = 1 := by
    rw [single_pow, one_pow, hhp, MonoidAlgebra.one_def]
  have hzero : (1 - a) * ∑ k ∈ Finset.range p, a ^ k = 0 := by
    rw [one_sub_mul_sum_range_pow, hap, sub_self]
  rcases hsUnit with ⟨su, hsu⟩
  have h1a : (1 : MonoidAlgebra R G) - a = 0 := by
    calc
      (1 : MonoidAlgebra R G) - a = ((1 - a) * (su : MonoidAlgebra R G)) * ↑su⁻¹ := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [hsu, hzero, zero_mul]
  have ha_eq : a = 1 := (sub_eq_zero.mp h1a).symm
  have hc1 := congr_arg (fun z : MonoidAlgebra R G ↦ z.coeff 1) ha_eq
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hh_ne.symm] at hc1
  exact zero_ne_one hc1

/-- If $R$ is a nontrivial ring and $R G$ is a UQ ring, then $R$ is a UQ ring and $G$ is a
$2$-group. -/
theorem isUQRing_and_isPGroup_two_of_monoidAlgebra {R G : Type*} [Ring R] [Nontrivial R]
    [Group G] [IsUQRing (MonoidAlgebra R G)] :
    IsUQRing R ∧ IsPGroup 2 G :=
  ⟨isUQRing_of_monoidAlgebra (G := G), isPGroup_two_of_isUQRing_monoidAlgebra (R := R)⟩

end NecessaryConditions

/-! ### 3. Connell's Nil-Augmentation Lemma and Chen–Nicholson's Radical Inclusion -/

section AugmentationAndJacobsonHelpers

/-- Connell's nil-augmentation lemma in characteristic $2$: if $(2 : A) = 0$ and $G$ is a locally
finite $2$-group, every element of the augmentation ideal $\Delta(A G)$ is nilpotent. -/
theorem isNilpotent_of_mem_ker_augmentation_of_two_eq_zero {A G : Type*} [Ring A] [Group G]
    [TauCeti.Group.IsLocallyFinite G] (hG2 : IsPGroup 2 G) (hA2 : (2 : A) = 0)
    {x : MonoidAlgebra A G} (hx : x ∈ RingHom.ker (augmentation A G)) :
    IsNilpotent x := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2nil : IsNilpotent ((2 : ℕ) : A) := ⟨1, by simpa using hA2⟩
  exact PaperLib.MonoidAlgebra.isNilpotent_mem_ker_augmentation_of_isLocallyFinite_of_isPGroup
    h2nil hG2 hx

/-- If $(2 : A) = 0$ and $G$ is a locally finite $2$-group, then
$\Delta(A G) \le J(A G)$. -/
theorem ker_augmentation_le_jacobson_of_two_eq_zero {A G : Type*} [Ring A] [Group G]
    [TauCeti.Group.IsLocallyFinite G] (hG2 : IsPGroup 2 G) (hA2 : (2 : A) = 0) :
    RingHom.ker (augmentation A G) ≤ Ring.jacobson (MonoidAlgebra A G) := by
  intro x hx
  apply TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul
  intro y
  have hyx : y * x ∈ RingHom.ker (augmentation A G) := Ideal.mul_mem_left _ y hx
  exact isNilpotent_of_mem_ker_augmentation_of_two_eq_zero hG2 hA2 hyx

private theorem single_mem_jacobson_matrix {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {i j : n} {a : R} (ha : a ∈ Ring.jacobson R) :
    Matrix.single i j a ∈ Ring.jacobson (Matrix n n R) := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro B
  let C : Matrix n n R := B * Matrix.single i j a
  have hC_entry : ∀ k l, C k l = if j = l then B k i * a else 0 := by
    intro k l
    simp only [C, Matrix.mul_apply, Matrix.single_apply]
    by_cases hjl : j = l
    · subst hjl; simp
    · simp [hjl]
  have hunit : IsUnit (1 + B j i * a) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp ha (B j i)
  rcases hunit with ⟨u, hu⟩
  let E : Matrix n n R := Matrix.single j j (↑u⁻¹ : R)
  have hC_mul_single : ∀ r : R, C * Matrix.single j j r =
      Matrix.of fun k l ↦ if j = l then B k i * a * r else 0 := by
    intro r
    ext k l
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.single_apply]
    by_cases hjl : j = l
    · subst hjl; simp [hC_entry]
    · simp [hjl]
  have hCE : C * (E + Matrix.single j j (B j i * a) * E) = C := by
    have hmul : Matrix.single j j (B j i * a) * E = Matrix.single j j (B j i * a * ↑u⁻¹) := by
      ext k l
      simp only [E, Matrix.mul_apply, Matrix.single_apply]
      by_cases hjk : j = k
      · subst hjk
        by_cases hjl : j = l
        · subst hjl; simp
        · simp [hjl]
      · simp [hjk]
    have hadd : E + Matrix.single j j (B j i * a) * E = Matrix.single j j (1 : R) := by
      rw [hmul]
      ext k l
      simp only [E, Matrix.add_apply, Matrix.single_apply]
      by_cases hjk : j = k
      · subst hjk
        by_cases hjl : j = l
        · subst hjl
          simp only [and_self, ↓reduceIte]
          calc (↑u⁻¹ : R) + B j i * a * ↑u⁻¹
              = (1 + B j i * a) * ↑u⁻¹ := by rw [add_mul, one_mul]
            _ = (u : R) * ↑u⁻¹ := by rw [hu]
            _ = 1 := Units.mul_inv u
        · simp [hjl]
      · simp [hjk]
    rw [hadd, hC_mul_single]
    ext k l
    simp [hC_entry]
  have hCC : C * C = C * Matrix.single j j (B j i * a) := by
    rw [hC_mul_single]
    ext k l
    simp only [Matrix.mul_apply, Matrix.of_apply, hC_entry]
    by_cases hjl : j = l
    · subst hjl; simp
    · simp [hjl]
  have hEC : E * C = Matrix.single j j (↑u⁻¹ * (B j i * a)) := by
    ext k l
    simp only [E, Matrix.mul_apply, Matrix.single_apply, hC_entry]
    by_cases hjk : j = k
    · subst hjk
      by_cases hjl : j = l
      · subst hjl; simp
      · simp [hjl]
    · simp [hjk]
  have hEC' : C * (E + E * C) = C := by
    have hadd : E + E * C = Matrix.single j j (1 : R) := by
      rw [hEC]
      ext k l
      simp only [E, Matrix.add_apply, Matrix.single_apply]
      by_cases hjk : j = k
      · subst hjk
        by_cases hjl : j = l
        · subst hjl
          simp only [and_self, ↓reduceIte]
          calc (↑u⁻¹ : R) + ↑u⁻¹ * (B j i * a)
              = ↑u⁻¹ * (1 + B j i * a) := by rw [mul_add, mul_one]
            _ = ↑u⁻¹ * (u : R) := by rw [hu]
            _ = 1 := Units.inv_mul u
        · simp [hjl]
      · simp [hjk]
    rw [hadd, hC_mul_single]
    ext k l
    simp [hC_entry]
  refine ⟨⟨1 + C, 1 - C * E, ?_, ?_⟩, rfl⟩
  · calc (1 + C) * (1 - C * E)
        = 1 + C - (C * E + (C * C) * E) := by
          rw [add_mul, one_mul, mul_sub, mul_one, ← mul_assoc C C E]
          abel
      _ = 1 + C - C * (E + Matrix.single j j (B j i * a) * E) := by
          rw [hCC, mul_add, mul_assoc C (Matrix.single j j (B j i * a)) E]
      _ = 1 + C - C := by rw [hCE]
      _ = 1 := add_sub_cancel_right 1 C
  · calc (1 - C * E) * (1 + C)
        = 1 + C - (C * E + C * (E * C)) := by
          simp only [sub_mul, mul_add, one_mul, mul_one, mul_assoc]
          abel
      _ = 1 + C - C * (E + E * C) := by rw [mul_add]
      _ = 1 + C - C := by rw [hEC']
      _ = 1 := add_sub_cancel_right 1 C

private theorem mem_jacobson_matrix_of_entries {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {M : Matrix n n R} (hM : ∀ i j : n, M i j ∈ Ring.jacobson R) :
    M ∈ Ring.jacobson (Matrix n n R) := by
  have hsum : M = ∑ i : n, ∑ j : n, Matrix.single i j (M i j) := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    single_mem_jacobson_matrix (hM i j)

/-- Chen–Nicholson's radical inclusion: for any ring $R$ and any locally finite group $G$,
$J(R) G \subseteq J(R G)$, i.e., the kernel of the coefficient-wise quotient map
$R G \to (R / J(R)) G$ is contained in $J(R G)$. -/
theorem ker_mapRingHom_jacobson_le_jacobson {R G : Type*} [Ring R] [Group G]
    [TauCeti.Group.IsLocallyFinite G] :
    RingHom.ker
        (MonoidAlgebra.mapRingHom (M := G) (Ideal.Quotient.mk (Ring.jacobson R))) ≤
      Ring.jacobson (MonoidAlgebra R G) := by
  intro x hx
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  let πR : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
  let π : MonoidAlgebra R G →+* MonoidAlgebra (R ⧸ Ring.jacobson R) G :=
    MonoidAlgebra.mapRingHom (M := G) πR
  let z : MonoidAlgebra R G := y * x
  have hz_ker : z ∈ RingHom.ker π := Ideal.mul_mem_left _ y hx
  have hz_coeff : ∀ g : G, z.coeff g ∈ Ring.jacobson R := by
    intro g
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h0 : π z = 0 := RingHom.mem_ker.mp hz_ker
    have hc := congr_arg (fun f : MonoidAlgebra (R ⧸ Ring.jacobson R) G ↦ f.coeff g) h0
    simpa [π, πR, MonoidAlgebra.coeff_mapRingHom] using hc
  let H : Subgroup G := Subgroup.closure (z.coeff.support : Set G)
  classical
  have _ : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset z.coeff.support
  let _ : Fintype H := Fintype.ofFinite H
  let ι : MonoidAlgebra R H →+* MonoidAlgebra R G := MonoidAlgebra.mapDomainRingHom R H.subtype
  let z₀ : MonoidAlgebra R H := MonoidAlgebra.comapDomain H.subtype H.subtype_injective z
  have hz_supp : (z.coeff.support : Set G) ⊆ Set.range H.subtype := fun g hg ↦
    ⟨⟨g, Subgroup.subset_closure hg⟩, rfl⟩
  have hιz₀ : ι z₀ = z := MonoidAlgebra.mapDomain_comapDomain hz_supp H.subtype_injective
  have hz₀_coeff : ∀ h : H, z₀.coeff h ∈ Ring.jacobson R := by
    intro h
    rw [coeff_comapDomain_subtype H z h]
    exact hz_coeff (h : G)
  let L : MonoidAlgebra R H →+* Matrix H H R :=
    { toFun := fun a ↦ Matrix.of fun g h ↦ a.coeff (g * h⁻¹)
      map_zero' := by ext g h; simp
      map_add' := fun a b ↦ by ext g h; simp
      map_one' := by
        ext g h
        rw [Matrix.of_apply, Matrix.one_apply, MonoidAlgebra.one_def,
          MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hgh : g = h
        · subst hgh; simp
        · have hne : (1 : H) ≠ g * h⁻¹ := fun hc ↦ hgh (mul_inv_eq_one.mp hc.symm)
          simp [hgh, hne]
      map_mul' := fun a b ↦ by
        ext g h
        rw [Matrix.of_apply, Matrix.mul_apply, coeff_mul_apply_left]
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        let e : H ≃ H := (Equiv.inv H).trans (Equiv.mulRight g)
        refine Fintype.sum_equiv e _ _ fun k ↦ ?_
        have hgk : g * (e k)⁻¹ = k := by
          simp [e, mul_inv_rev, ← mul_assoc]
        have hkh : (e k) * h⁻¹ = k⁻¹ * (g * h⁻¹) := by
          simp [e, mul_assoc]
        simp [hgk, hkh] }
  have hLz₀_jac : L z₀ ∈ Ring.jacobson (Matrix H H R) := by
    refine mem_jacobson_matrix_of_entries fun g h ↦ ?_
    exact hz₀_coeff (g * h⁻¹)
  have hL_unit : IsUnit (L (1 + z₀)) := by
    rw [map_add, map_one]
    have h := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hLz₀_jac) 1
    rwa [one_mul] at h
  obtain ⟨M, hAM, hMA⟩ := isUnit_iff_exists.mp hL_unit
  let v : MonoidAlgebra R H := ∑ h : H, single h (M h 1)
  let w : MonoidAlgebra R H := ∑ h : H, single h (M 1 h⁻¹)
  have hv : (1 + z₀) * v = 1 := by
    ext g
    rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hsum : (∑ h : H, ((1 + z₀) * single h (M h 1)).coeff g) =
        ∑ h : H, L (1 + z₀) g h * M h 1 :=
      Finset.sum_congr rfl fun h _ ↦ by
        rw [coeff_mul_single_apply]
        rfl
    rw [hsum, ← Matrix.mul_apply, hAM, Matrix.one_apply, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hg : g = 1
    · subst hg; simp
    · simp [hg, Ne.symm hg]
  have hw : w * (1 + z₀) = 1 := by
    ext g
    rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hsum : (∑ h : H, (single h (M 1 h⁻¹) * (1 + z₀)).coeff g) =
        ∑ h : H, M 1 h⁻¹ * L (1 + z₀) h⁻¹ g⁻¹ :=
      Finset.sum_congr rfl fun h _ ↦ by
        rw [coeff_single_mul_apply]
        change M 1 h⁻¹ * (1 + z₀).coeff (h⁻¹ * g) =
          M 1 h⁻¹ * (1 + z₀).coeff (h⁻¹ * (g⁻¹)⁻¹)
        rw [inv_inv]
    have hinv_sum : (∑ h : H, M 1 h⁻¹ * L (1 + z₀) h⁻¹ g⁻¹) =
        ∑ k : H, M 1 k * L (1 + z₀) k g⁻¹ :=
      Fintype.sum_equiv (Equiv.inv H) _ (fun k ↦ M 1 k * L (1 + z₀) k g⁻¹) (fun _ ↦ rfl)
    rw [hsum, hinv_sum, ← Matrix.mul_apply, hMA, Matrix.one_apply, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hg : g = 1
    · subst hg; simp
    · have h1g : (1 : H) ≠ g⁻¹ := fun hc ↦ hg (inv_eq_one.mp hc.symm)
      simp [h1g, Ne.symm hg]
  have hwv : w = v := by
    calc
      w = w * ((1 + z₀) * v) := by rw [hv, mul_one]
      _ = (w * (1 + z₀)) * v := (mul_assoc w (1 + z₀) v).symm
      _ = v := by rw [hw, one_mul]
  have hz₀_unit : IsUnit (1 + z₀) := ⟨⟨1 + z₀, v, hv, hwv ▸ hw⟩, rfl⟩
  have hι_one_add : ι (1 + z₀) = 1 + z := by
    rw [map_add, map_one, hιz₀]
  exact hι_one_add ▸ hz₀_unit.map ι

end AugmentationAndJacobsonHelpers

/-! ### 4. Sufficient Conditions and Characterizations for UQ and UJ Group Rings -/

section SufficientConditions

/-- If $R$ is a UQ ring and $G$ is a locally finite $2$-group, then the augmentation ideal
$\Delta(R G)$ is contained in $J(R G)$. -/
theorem augmentationIdeal_le_jacobson_of_isLocallyFinite_of_isPGroup_two
    {R G : Type*} [Ring R] [IsUQRing R] [Group G] [TauCeti.Group.IsLocallyFinite G]
    (hG2 : IsPGroup 2 G) :
    RingHom.ker (augmentation R G) ≤ Ring.jacobson (MonoidAlgebra R G) := by
  let J : Ideal R := Ring.jacobson R
  let πR : R →+* R ⧸ J := Ideal.Quotient.mk J
  let π : MonoidAlgebra R G →+* MonoidAlgebra (R ⧸ J) G :=
    MonoidAlgebra.mapRingHom (M := G) πR
  have h2bar : (2 : R ⧸ J) = 0 := by
    rw [← map_ofNat πR 2, Ideal.Quotient.eq_zero_iff_mem]
    exact IsUQRing.two_mem_jacobson
  have hker_bar :
      RingHom.ker (augmentation (R ⧸ J) G) ≤ Ring.jacobson (MonoidAlgebra (R ⧸ J) G) :=
    ker_augmentation_le_jacobson_of_two_eq_zero hG2 h2bar
  have haug_π : ∀ f : MonoidAlgebra R G,
      augmentation (R ⧸ J) G (π f) = πR (augmentation R G f) := by
    intro f
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g r => simp [π]
  have hπ_surj : Function.Surjective π := by
    rw [MonoidAlgebra.coe_mapRingHom]
    exact MonoidAlgebra.map_surjective (πR : R →+ R ⧸ J) Ideal.Quotient.mk_surjective
  let e : MonoidAlgebra R G ⧸ RingHom.ker π ≃+* MonoidAlgebra (R ⧸ J) G :=
    RingHom.quotientKerEquivOfSurjective hπ_surj
  have hker_π : RingHom.ker π ≤ Ring.jacobson (MonoidAlgebra R G) :=
    ker_mapRingHom_jacobson_le_jacobson
  intro f hf
  have hπf_ker : π f ∈ RingHom.ker (augmentation (R ⧸ J) G) := by
    rw [RingHom.mem_ker, haug_π f, RingHom.mem_ker.mp hf, map_zero]
  have hπf_jac : π f ∈ Ring.jacobson (MonoidAlgebra (R ⧸ J) G) := hker_bar hπf_ker
  have hmk_jac :
      Ideal.Quotient.mk (RingHom.ker π) f ∈
        Ring.jacobson (MonoidAlgebra R G ⧸ RingHom.ker π) := by
    rw [← RingHom.quotientKerEquivOfSurjective_apply_mk hπ_surj f] at hπf_jac
    exact (e.mem_jacobson_iff).mp hπf_jac
  exact (mem_jacobson_quotient_mk_iff hker_π).mp hmk_jac

/-- If $R$ is a UQ ring and $G$ is a locally finite $2$-group, then the group ring $R G$ is a
UQ ring. -/
theorem isUQRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup_two
    {R G : Type*} [Ring R] [IsUQRing R] [Group G] [TauCeti.Group.IsLocallyFinite G]
    (hG2 : IsPGroup 2 G) : IsUQRing (MonoidAlgebra R G) := by
  let ε : MonoidAlgebra R G →+* R := augmentation R G
  have hε_surj : Function.Surjective ε := fun r ↦ ⟨single 1 r, augmentation_single R (1 : G) r⟩
  let e : MonoidAlgebra R G ⧸ RingHom.ker ε ≃+* R :=
    RingHom.quotientKerEquivOfSurjective hε_surj
  let _ : IsUQRing (MonoidAlgebra R G ⧸ RingHom.ker ε) :=
    (isUQRing_ringEquiv_iff e).mpr inferInstance
  have hker : RingHom.ker ε ≤ Ring.jacobson (MonoidAlgebra R G) :=
    augmentationIdeal_le_jacobson_of_isLocallyFinite_of_isPGroup_two hG2
  exact isUQRing_of_quotient hker

/-- Over a nontrivial ring $R$ and a locally finite group $G$, the group ring $R G$ is a UQ
ring if and only if $R$ is a UQ ring and $G$ is a $2$-group. -/
theorem isUQRing_monoidAlgebra_iff_of_isLocallyFinite
    {R G : Type*} [Ring R] [Nontrivial R] [Group G] [TauCeti.Group.IsLocallyFinite G] :
    IsUQRing (MonoidAlgebra R G) ↔ IsUQRing R ∧ IsPGroup 2 G :=
  ⟨fun _ ↦ isUQRing_and_isPGroup_two_of_monoidAlgebra,
   fun ⟨_, hG2⟩ ↦ isUQRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup_two hG2⟩

/-- If $R$ is a UJ ring and $G$ is a locally finite $2$-group, then the group ring $R G$ is a
UJ ring. -/
theorem isUJRing_monoidAlgebra_of_isLocallyFinite_of_isPGroup_two
    {R G : Type*} [Ring R] [IsUJRing R] [Group G] [TauCeti.Group.IsLocallyFinite G]
    (hG2 : IsPGroup 2 G) : IsUJRing (MonoidAlgebra R G) := by
  let J : Ideal R := Ring.jacobson R
  let πR : R →+* R ⧸ J := Ideal.Quotient.mk J
  let π : MonoidAlgebra R G →+* MonoidAlgebra (R ⧸ J) G :=
    MonoidAlgebra.mapRingHom (M := G) πR
  have hUQ : IsUQRing R := IsUJRing.toIsUQRing
  have h2J : (2 : R) ∈ J := @IsUQRing.two_mem_jacobson R _ hUQ
  have h2bar : (2 : R ⧸ J) = 0 := by
    rw [← map_ofNat πR 2, Ideal.Quotient.eq_zero_iff_mem]
    exact h2J
  have hker_bar :
      RingHom.ker (augmentation (R ⧸ J) G) ≤ Ring.jacobson (MonoidAlgebra (R ⧸ J) G) :=
    ker_augmentation_le_jacobson_of_two_eq_zero hG2 h2bar
  have hUJ_bar : IsUJRing (R ⧸ J) := isUJRing_iff_quotient_jacobson.mp inferInstance
  have hε_surj : Function.Surjective (augmentation (R ⧸ J) G) :=
    fun r ↦ ⟨single 1 r, augmentation_single (R ⧸ J) (1 : G) r⟩
  let e₁ :
      MonoidAlgebra (R ⧸ J) G ⧸ RingHom.ker (augmentation (R ⧸ J) G) ≃+* R ⧸ J :=
    RingHom.quotientKerEquivOfSurjective hε_surj
  have hUJ_quot_bar :
      IsUJRing (MonoidAlgebra (R ⧸ J) G ⧸ RingHom.ker (augmentation (R ⧸ J) G)) :=
    (isUJRing_ringEquiv_iff e₁).mpr hUJ_bar
  have hUJ_group_bar : IsUJRing (MonoidAlgebra (R ⧸ J) G) :=
    (isUJRing_iff_quotient hker_bar).mpr hUJ_quot_bar
  have hπ_surj : Function.Surjective π := by
    rw [MonoidAlgebra.coe_mapRingHom]
    exact MonoidAlgebra.map_surjective (πR : R →+ R ⧸ J) Ideal.Quotient.mk_surjective
  let e₂ : MonoidAlgebra R G ⧸ RingHom.ker π ≃+* MonoidAlgebra (R ⧸ J) G :=
    RingHom.quotientKerEquivOfSurjective hπ_surj
  have hUJ_quot : IsUJRing (MonoidAlgebra R G ⧸ RingHom.ker π) :=
    (isUJRing_ringEquiv_iff e₂).mpr hUJ_group_bar
  exact (isUJRing_iff_quotient ker_mapRingHom_jacobson_le_jacobson).mpr hUJ_quot

end SufficientConditions

end Papers.arxiv_2402_15455

end
