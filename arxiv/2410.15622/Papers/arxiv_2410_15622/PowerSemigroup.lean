module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro García-Sánchez, Salvatore Tringali,
   "Semigroups of ideals and isomorphism problems", arXiv:2410.15622,
   https://arxiv.org/abs/2410.15622, DOI: https://doi.org/10.1090/proc/17122. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15622.IdealIsom
public import Papers.arxiv_2410_15622.Examples

/-!
# Section 4: Global Isomorphism and the Tamura--Shafer Problem

This module formalizes Section 4 (`\label{lem:iso-image-contains-one-old}` through
`\label{thm:glob-iso-sp}` and the accompanying non-commutative reduced witness) of García-Sánchez
and Tringali, *Semigroups of ideals and isomorphism problems* (`arXiv:2410.15622`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Ideal-semigroup restriction of power-semigroup isomorphisms:
  `idealSemigroup_map_subset_of_one_mem_symm`, `idealSemigroupEquiv_of_powerSemigroupEquiv`.
- Idempotent subsets and periodic unit groups:
  `one_mem_of_mul_self_eq_of_isPeriodic_units`,
  `one_mem_powerSemigroup_of_mul_self_eq_of_isPeriodic_units`,
  `isPeriodic_units_of_isReducedMonoid`.
- Unit-group invariance under global isomorphism:
  `isUnit_powerSemigroup_iff`, `unitsPowerSemigroupEquiv`, `unitsEquiv_of_powerSemigroupEquiv`,
  `units_nonempty_mulEquiv_of_globallyIsomorphic`, `isReducedMonoid_iff_of_globallyIsomorphic`,
  `both_isReducedMonoid_of_globallyIsomorphic`.
- Global isomorphism theorem for strongly Archimedean, cancellative, reduced, duo monoids:
  `idealSemigroupEquivOfPowerSemigroupEquivOfReduced`,
  `idealSemigroupEquiv_of_powerSemigroupEquiv_of_reduced`,
  `nonempty_idealSemigroupEquiv_of_globallyIsomorphic_of_reduced`,
  `mulEquiv_of_globallyIsomorphic_of_stronglyArchimedean_cancel_duo_reduced`.
- Non-commutative reduced witness and joint non-vacuity:
  `exists_noncomm_stronglyArchimedean_cancel_reduced_duo_monoid`,
  `powerSemigroup_isom_nonvacuous`.

## Source correspondence

- `main.tex` (arXiv:2410.15622), Section 4:
  - Lemma 26:
    `idealSemigroup_map_subset_of_one_mem_symm`, `idealSemigroupEquiv_of_powerSemigroupEquiv`.
  - Lemma 27:
    `one_mem_of_mul_self_eq_of_isPeriodic_units`,
    `one_mem_powerSemigroup_of_mul_self_eq_of_isPeriodic_units`,
    `isPeriodic_units_of_isReducedMonoid`.
  - Lemma 28:
    `isUnit_powerSemigroup_iff`, `unitsPowerSemigroupEquiv`, `unitsEquiv_of_powerSemigroupEquiv`,
    `units_nonempty_mulEquiv_of_globallyIsomorphic`, `isReducedMonoid_iff_of_globallyIsomorphic`,
    `both_isReducedMonoid_of_globallyIsomorphic`.
  - Theorem 29:
    `idealSemigroupEquivOfPowerSemigroupEquivOfReduced`,
    `idealSemigroupEquiv_of_powerSemigroupEquiv_of_reduced`,
    `nonempty_idealSemigroupEquiv_of_globallyIsomorphic_of_reduced`,
    `mulEquiv_of_globallyIsomorphic_of_stronglyArchimedean_cancel_duo_reduced`.
  - Non-commutative reduced witness (`main.tex` following `\label{thm:glob-iso-sp}`):
    `exists_noncomm_stronglyArchimedean_cancel_reduced_duo_monoid`,
    `powerSemigroup_isom_nonvacuous`.

## Formalization Notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2410_15622

open scoped Pointwise

/-! ### Ideal-Semigroup Restrictions of Power-Semigroup Isomorphisms -/

section IdealImageContainsOne

/-- If an isomorphism `f : PowerSemigroup H ≃* PowerSemigroup K` between power semigroups of
monoids satisfies `(1 : H) ∈ f.symm (1 : IdealSemigroup K).val`, then `f` sends every two-sided
ideal of `H` to a two-sided ideal of `K`. -/
theorem idealSemigroup_map_subset_of_one_mem_symm {H K : Type*} [Monoid H] [Monoid K]
    (f : PowerSemigroup H ≃* PowerSemigroup K)
    (h1 : (1 : H) ∈ f.symm (1 : IdealSemigroup K).val) :
    ∀ I : IdealSemigroup H, Semigroup.IsTwoSidedIdeal (f I.val : Set K) := by
  intro I
  let M : PowerSemigroup H := f.symm (1 : IdealSemigroup K).val
  have hIM : I.val * M = I.val := PowerSemigroup.ext fun z ↦ by
    rw [PowerSemigroup.mem_mul]
    refine ⟨?_, fun hz ↦ ⟨z, hz, 1, h1, mul_one z⟩⟩
    rintro ⟨x, hx, m, -, rfl⟩
    exact IdealSemigroup.mem_val.mpr (I.mul_mem_right (IdealSemigroup.mem_val.mp hx) m)
  have hMI : M * I.val = I.val := PowerSemigroup.ext fun z ↦ by
    rw [PowerSemigroup.mem_mul]
    refine ⟨?_, fun hz ↦ ⟨1, h1, z, hz, one_mul z⟩⟩
    rintro ⟨m, -, x, hx, rfl⟩
    exact IdealSemigroup.mem_val.mpr (I.mul_mem_left m (IdealSemigroup.mem_val.mp hx))
  have hfM : f M = (1 : IdealSemigroup K).val := f.apply_symm_apply _
  have hR : (f I.val : Set K) * Set.univ = (f I.val : Set K) := by
    calc (f I.val : Set K) * Set.univ
        = (f I.val : Set K) * ((1 : IdealSemigroup K).val : Set K) := by
            rw [IdealSemigroup.coe_val, IdealSemigroup.coe_one]
      _ = ((f I.val * (1 : IdealSemigroup K).val : PowerSemigroup K) : Set K) :=
            (PowerSemigroup.coe_mul _ _).symm
      _ = ((f (I.val * M) : PowerSemigroup K) : Set K) := by
            rw [← hfM, map_mul]
      _ = (f I.val : Set K) := by rw [hIM]
  have hL : Set.univ * (f I.val : Set K) = (f I.val : Set K) := by
    calc Set.univ * (f I.val : Set K)
        = ((1 : IdealSemigroup K).val : Set K) * (f I.val : Set K) := by
            rw [IdealSemigroup.coe_val, IdealSemigroup.coe_one]
      _ = (((1 : IdealSemigroup K).val * f I.val : PowerSemigroup K) : Set K) :=
            (PowerSemigroup.coe_mul _ _).symm
      _ = ((f (M * I.val) : PowerSemigroup K) : Set K) := by
            rw [← hfM, map_mul]
      _ = (f I.val : Set K) := by rw [hMI]
  exact (isTwoSidedIdeal_monoid_iff_mul_univ (f I.val : Set K)).mpr ⟨hR, hL⟩

/-- If an isomorphism `f : PowerSemigroup H ≃* PowerSemigroup K` satisfies both
`(1 : H) ∈ f.symm (1 : IdealSemigroup K).val` and `(1 : K) ∈ f (1 : IdealSemigroup H).val`,
then `f` restricts to a semigroup isomorphism `IdealSemigroup H ≃* IdealSemigroup K`. -/
def idealSemigroupEquiv_of_powerSemigroupEquiv {H K : Type*} [Monoid H] [Monoid K]
    (f : PowerSemigroup H ≃* PowerSemigroup K)
    (h1 : (1 : H) ∈ f.symm (1 : IdealSemigroup K).val)
    (h2 : (1 : K) ∈ f (1 : IdealSemigroup H).val) :
    IdealSemigroup H ≃* IdealSemigroup K where
  toFun I := IdealSemigroup.mk (f I.val) (idealSemigroup_map_subset_of_one_mem_symm f h1 I)
  invFun J := IdealSemigroup.mk (f.symm J.val)
    (idealSemigroup_map_subset_of_one_mem_symm f.symm
      (by simpa only [MulEquiv.symm_symm] using h2) J)
  left_inv I := IdealSemigroup.toPowerSemigroup_injective (by
    simp only [IdealSemigroup.toPowerSemigroup_apply, IdealSemigroup.val_mk,
      f.symm_apply_apply])
  right_inv J := IdealSemigroup.toPowerSemigroup_injective (by
    simp only [IdealSemigroup.toPowerSemigroup_apply, IdealSemigroup.val_mk,
      f.apply_symm_apply])
  map_mul' I₁ I₂ := IdealSemigroup.toPowerSemigroup_injective (by
    simp only [IdealSemigroup.toPowerSemigroup_apply, IdealSemigroup.val_mk,
      IdealSemigroup.val_mul, map_mul])

@[simp, grind =] theorem val_idealSemigroupEquiv_of_powerSemigroupEquiv
    {H K : Type*} [Monoid H] [Monoid K] (f : PowerSemigroup H ≃* PowerSemigroup K)
    (h1 : (1 : H) ∈ f.symm (1 : IdealSemigroup K).val)
    (h2 : (1 : K) ∈ f (1 : IdealSemigroup H).val) (I : IdealSemigroup H) :
    (idealSemigroupEquiv_of_powerSemigroupEquiv f h1 h2 I).val = f I.val :=
  IdealSemigroup.val_mk _ _

@[simp, grind =] theorem val_idealSemigroupEquiv_of_powerSemigroupEquiv_symm
    {H K : Type*} [Monoid H] [Monoid K] (f : PowerSemigroup H ≃* PowerSemigroup K)
    (h1 : (1 : H) ∈ f.symm (1 : IdealSemigroup K).val)
    (h2 : (1 : K) ∈ f (1 : IdealSemigroup H).val) (J : IdealSemigroup K) :
    ((idealSemigroupEquiv_of_powerSemigroupEquiv f h1 h2).symm J).val = f.symm J.val :=
  IdealSemigroup.val_mk _ _

@[simp, grind =] theorem coe_idealSemigroupEquiv_of_powerSemigroupEquiv
    {H K : Type*} [Monoid H] [Monoid K] (f : PowerSemigroup H ≃* PowerSemigroup K)
    (h1 : (1 : H) ∈ f.symm (1 : IdealSemigroup K).val)
    (h2 : (1 : K) ∈ f (1 : IdealSemigroup H).val) (I : IdealSemigroup H) :
    ((idealSemigroupEquiv_of_powerSemigroupEquiv f h1 h2 I : IdealSemigroup K) : Set K) =
      (f I.val : Set K) := by
  rw [← IdealSemigroup.coe_val, val_idealSemigroupEquiv_of_powerSemigroupEquiv]

@[simp, grind =] theorem coe_idealSemigroupEquiv_of_powerSemigroupEquiv_symm
    {H K : Type*} [Monoid H] [Monoid K] (f : PowerSemigroup H ≃* PowerSemigroup K)
    (h1 : (1 : H) ∈ f.symm (1 : IdealSemigroup K).val)
    (h2 : (1 : K) ∈ f (1 : IdealSemigroup H).val) (J : IdealSemigroup K) :
    (((idealSemigroupEquiv_of_powerSemigroupEquiv f h1 h2).symm J : IdealSemigroup H) : Set H) =
      (f.symm J.val : Set H) := by
  rw [← IdealSemigroup.coe_val, val_idealSemigroupEquiv_of_powerSemigroupEquiv_symm]

end IdealImageContainsOne

/-! ### Idempotent Subsets and Periodic Unit Groups -/

section IdempotentMonoid

private lemma set_pow_eq_self_of_mul_self_eq {H : Type*} [Monoid H] {M : Set H}
    (hM2 : M = M * M) (n : ℕ+) : M ^ (n : ℕ) = M := by
  induction n using PNat.recOn with
  | one => rw [PNat.one_coe, pow_one]
  | succ k ih => rw [PNat.add_coe, PNat.one_coe, pow_succ, ih, ← hM2]

private lemma exists_list_of_mem_set_pow {H : Type*} [Monoid H] {M : Set H} {n : ℕ} {z : H}
    (hz : z ∈ M ^ n) :
    ∃ l : List H, l.length = n ∧ (∀ b ∈ l, b ∈ M) ∧ l.prod = z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hz
    exact ⟨[], rfl, (fun _ h ↦ by cases h), hz.symm⟩
  | succ k ih =>
    rw [pow_succ, Set.mem_mul] at hz
    obtain ⟨w, hw, a, ha, rfl⟩ := hz
    obtain ⟨l, hl, hmem, rfl⟩ := ih hw
    refine ⟨l ++ [a], by simp [hl], fun b hb ↦ ?_, by simp⟩
    rw [List.mem_append, List.mem_singleton] at hb
    exact hb.elim (hmem b) (fun h ↦ h ▸ ha)

/-- In a strongly Archimedean, cancellative, duo monoid `H` whose group of units `Hˣ` is
periodic, every non-empty idempotent subset `M = M * M` contains `1 : H`. -/
theorem one_mem_of_mul_self_eq_of_isPeriodic_units {H : Type*} [Monoid H]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hper : Semigroup.IsPeriodic Hˣ) {M : Set H} (hMne : M.Nonempty) (hM2 : M = M * M) :
    (1 : H) ∈ M := by
  have hpow : ∀ n : ℕ+, M ^ (n : ℕ) = M := set_pow_eq_self_of_mul_self_eq hM2
  have hunit_inter : (M ∩ {x : H | IsUnit x}).Nonempty := by
    by_contra hdisj
    have hnu : ∀ b ∈ M, ¬ IsUnit b := fun b hb hbu ↦ hdisj ⟨b, hb, hbu⟩
    obtain ⟨x, hx⟩ := hMne
    obtain ⟨n, hn⟩ := isStronglyArchimedean_monoid_iff.mp hHSA (x * x)
    have hxpow : x ∈ M ^ (n : ℕ) := (hpow n).symm ▸ hx
    obtain ⟨l, hl, hmem, hlprod⟩ := exists_list_of_mem_set_pow hxpow
    obtain ⟨u, v, huv⟩ := hn l hl fun b hb ↦ hnu b (hmem b hb)
    have hdvd : SemigroupDvd (x * x) x :=
      semigroupDvd_monoid_iff.mpr ⟨u, v, hlprod.symm.trans huv⟩
    obtain ⟨y, hy⟩ := (semigroupDvd_duo_monoid_iff hHD).mp hdvd
    have hxy : x * y = 1 := mul_left_cancel (a := x) (by
      rw [mul_one, ← mul_assoc]; exact hy.symm)
    have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hHD
    exact hnu x hx (IsUnit.mul_iff.mp (hxy ▸ isUnit_one)).1
  obtain ⟨_, hxM, ⟨u, rfl⟩⟩ := hunit_inter
  obtain ⟨k, hk⟩ := hper.exists_isIdempotentElem_ppow u
  have huk : u ^ (k : ℕ) = 1 := by
    rw [Semigroup.ppow_eq_pow] at hk
    exact mul_left_cancel (a := u ^ (k : ℕ)) (by rw [mul_one]; exact hk)
  have hpow_mem : ((u ^ (k : ℕ) : Hˣ) : H) ∈ M ^ (k : ℕ) := by
    rw [Units.val_pow_eq_pow_val]
    exact Set.pow_mem_pow hxM
  rw [huk, Units.val_one, hpow k] at hpow_mem
  exact hpow_mem

/-- Convenience form for `PowerSemigroup H`: in a strongly Archimedean, cancellative, duo monoid
`H` with periodic unit group, every idempotent element `M = M * M` of `PowerSemigroup H` contains
`1 : H`. -/
theorem one_mem_powerSemigroup_of_mul_self_eq_of_isPeriodic_units {H : Type*} [Monoid H]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hper : Semigroup.IsPeriodic Hˣ) {M : PowerSemigroup H} (hM2 : M = M * M) :
    (1 : H) ∈ M :=
  one_mem_of_mul_self_eq_of_isPeriodic_units hHSA hHD hper M.coe_nonempty
    (by simpa only [PowerSemigroup.coe_mul] using congrArg SetLike.coe hM2)

/-- The unit group `Hˣ` of any reduced monoid `H` is periodic. -/
theorem isPeriodic_units_of_isReducedMonoid {H : Type*} [Monoid H]
    (hred : IsReducedMonoid H) : Semigroup.IsPeriodic Hˣ :=
  Semigroup.IsPeriodic.of_forall_isIdempotentElem fun u ↦ by
    have hu : u = 1 := Units.ext (hred.eq_one_of_isUnit u.isUnit)
    rw [hu]
    exact mul_one (1 : Hˣ)

end IdempotentMonoid

/-! ### Unit Groups Under Global Isomorphisms -/

section UnitGroupsGlobalIso

/-- In `PowerSemigroup M` for a monoid `M`, an element `X` is a unit if and only if `X` is a
singleton `{u}` for some unit `u : Mˣ`. -/
theorem isUnit_powerSemigroup_iff {M : Type*} [Monoid M] {X : PowerSemigroup M} :
    IsUnit X ↔ ∃ u : Mˣ, X = PowerSemigroup.singleton (u : M) := by
  constructor
  · rintro ⟨U, rfl⟩
    let Y : PowerSemigroup M := (U⁻¹ : (PowerSemigroup M)ˣ)
    have hXY : (U : PowerSemigroup M) * Y = 1 := Units.mul_inv U
    have hYX : Y * (U : PowerSemigroup M) = 1 := Units.inv_mul U
    obtain ⟨x₀, hx₀⟩ := (U : PowerSemigroup M).coe_nonempty
    obtain ⟨y, hy⟩ := Y.coe_nonempty
    have hx₀y : x₀ * y = 1 := PowerSemigroup.mem_one_iff.mp
      (hXY ▸ PowerSemigroup.mem_mul.mpr ⟨x₀, hx₀, y, hy, rfl⟩)
    have hyx₀ : y * x₀ = 1 := PowerSemigroup.mem_one_iff.mp
      (hYX ▸ PowerSemigroup.mem_mul.mpr ⟨y, hy, x₀, hx₀, rfl⟩)
    refine ⟨⟨x₀, y, hx₀y, hyx₀⟩, PowerSemigroup.ext fun x ↦ ?_⟩
    rw [PowerSemigroup.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hx₀⟩
    have hxy : x * y = 1 := PowerSemigroup.mem_one_iff.mp
      (hXY ▸ PowerSemigroup.mem_mul.mpr ⟨x, hx, y, hy, rfl⟩)
    calc x = x * (y * x₀) := by rw [hyx₀, mul_one]
      _ = (x * y) * x₀ := (mul_assoc x y x₀).symm
      _ = x₀ := by rw [hxy, one_mul]
  · rintro ⟨u, rfl⟩
    refine ⟨⟨PowerSemigroup.singleton (u : M), PowerSemigroup.singleton ((u⁻¹ : Mˣ) : M),
      ?_, ?_⟩, rfl⟩
    · rw [PowerSemigroup.singleton_mul_singleton, Units.mul_inv, PowerSemigroup.singleton_one]
    · rw [PowerSemigroup.singleton_mul_singleton, Units.inv_mul, PowerSemigroup.singleton_one]

private def singletonMonoidHom (M : Type*) [Monoid M] : M →* PowerSemigroup M where
  toFun := PowerSemigroup.singleton
  map_one' := PowerSemigroup.singleton_one
  map_mul' a b := (PowerSemigroup.singleton_mul_singleton a b).symm

private lemma singletonMonoidHom_apply (M : Type*) [Monoid M] (a : M) :
    singletonMonoidHom M a = PowerSemigroup.singleton a := rfl

private lemma unitsPowerSemigroupEquiv_bijective (M : Type*) [Monoid M] :
    Function.Bijective (Units.map (singletonMonoidHom M)) :=
  ⟨fun _ _ huv ↦ Units.ext (PowerSemigroup.singleton_injective
    (by simpa only [Units.coe_map, singletonMonoidHom_apply] using congrArg Units.val huv)),
   fun U ↦ let ⟨u, hu⟩ := isUnit_powerSemigroup_iff.mp U.isUnit
     ⟨u, Units.ext (by simpa only [Units.coe_map, singletonMonoidHom_apply] using hu.symm)⟩⟩

/-- Canonical isomorphism `Mˣ ≃* (PowerSemigroup M)ˣ` sending `u` to the singleton `{u}`. -/
noncomputable def unitsPowerSemigroupEquiv (M : Type*) [Monoid M] :
    Mˣ ≃* (PowerSemigroup M)ˣ :=
  MulEquiv.ofBijective (Units.map (singletonMonoidHom M))
    (unitsPowerSemigroupEquiv_bijective M)

@[simp, grind =] theorem coe_unitsPowerSemigroupEquiv {M : Type*} [Monoid M] (u : Mˣ) :
    ((unitsPowerSemigroupEquiv M u : (PowerSemigroup M)ˣ) : PowerSemigroup M) =
      PowerSemigroup.singleton (u : M) := by
  rw [unitsPowerSemigroupEquiv, MulEquiv.ofBijective_apply, Units.coe_map,
    singletonMonoidHom_apply]

@[simp, grind =] theorem coe_unitsPowerSemigroupEquiv_symm_eq {M : Type*} [Monoid M]
    (U : (PowerSemigroup M)ˣ) :
    PowerSemigroup.singleton (((unitsPowerSemigroupEquiv M).symm U : Mˣ) : M) =
      (U : PowerSemigroup M) := by
  simpa only [coe_unitsPowerSemigroupEquiv] using
    congrArg Units.val ((unitsPowerSemigroupEquiv M).apply_symm_apply U)

/-- Any isomorphism `PowerSemigroup H ≃* PowerSemigroup K` between power semigroups of monoids
induces a group isomorphism `Hˣ ≃* Kˣ` between their unit groups. -/
noncomputable def unitsEquiv_of_powerSemigroupEquiv {H K : Type*} [Monoid H] [Monoid K]
    (f : PowerSemigroup H ≃* PowerSemigroup K) : Hˣ ≃* Kˣ :=
  (unitsPowerSemigroupEquiv H).trans ((Units.mapEquiv f).trans (unitsPowerSemigroupEquiv K).symm)

/-- Globally isomorphic monoids have isomorphic unit groups. -/
theorem units_nonempty_mulEquiv_of_globallyIsomorphic {H K : Type*} [Monoid H] [Monoid K]
    (h : GloballyIsomorphic H K) : Nonempty (Hˣ ≃* Kˣ) :=
  let ⟨f⟩ := globallyIsomorphic_iff.mp h; ⟨unitsEquiv_of_powerSemigroupEquiv f⟩

private lemma isReducedMonoid_of_unitsMulEquiv {H K : Type*} [Monoid H] [Monoid K]
    (e : Hˣ ≃* Kˣ) (hH : IsReducedMonoid H) : IsReducedMonoid K := by
  rw [isReducedMonoid_iff]
  rintro u ⟨u', rfl⟩
  have he : e.symm u' = 1 := Units.ext (hH.eq_one_of_isUnit (e.symm u').isUnit)
  have hu : u' = 1 := e.symm.injective (he.trans (map_one e.symm).symm)
  exact congrArg Units.val hu

/-- Being a reduced monoid is invariant under global isomorphism. -/
theorem isReducedMonoid_iff_of_globallyIsomorphic {H K : Type*} [Monoid H] [Monoid K]
    (h : GloballyIsomorphic H K) : IsReducedMonoid H ↔ IsReducedMonoid K := by
  obtain ⟨e⟩ := units_nonempty_mulEquiv_of_globallyIsomorphic h
  exact ⟨isReducedMonoid_of_unitsMulEquiv e, isReducedMonoid_of_unitsMulEquiv e.symm⟩

/-- If two monoids are globally isomorphic and at least one of them is reduced, then both are
reduced. -/
theorem both_isReducedMonoid_of_globallyIsomorphic {H K : Type*} [Monoid H] [Monoid K]
    (h : GloballyIsomorphic H K) (hred : IsReducedMonoid H ∨ IsReducedMonoid K) :
    IsReducedMonoid H ∧ IsReducedMonoid K := by
  rw [isReducedMonoid_iff_of_globallyIsomorphic h] at hred ⊢
  exact ⟨hred.elim id id, hred.elim id id⟩

end UnitGroupsGlobalIso

/-! ### Global Isomorphism Theorem for Strongly Archimedean Reduced Duo Monoids -/

section GlobalIsoTheorem

private lemma one_mem_symm_one_of_reduced {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (hred : IsReducedMonoid H ∨ IsReducedMonoid K)
    (f : PowerSemigroup H ≃* PowerSemigroup K) :
    (1 : H) ∈ f.symm (1 : IdealSemigroup K).val ∧ (1 : K) ∈ f (1 : IdealSemigroup H).val := by
  obtain ⟨hredH, hredK⟩ :=
    both_isReducedMonoid_of_globallyIsomorphic (globallyIsomorphic_iff.mpr ⟨f⟩) hred
  have hperH : Semigroup.IsPeriodic Hˣ := isPeriodic_units_of_isReducedMonoid hredH
  have hperK : Semigroup.IsPeriodic Kˣ := isPeriodic_units_of_isReducedMonoid hredK
  have hM1 : f.symm (1 : IdealSemigroup K).val =
      f.symm (1 : IdealSemigroup K).val * f.symm (1 : IdealSemigroup K).val := by
    rw [← map_mul, ← IdealSemigroup.val_mul, mul_one]
  have hM2 : f (1 : IdealSemigroup H).val =
      f (1 : IdealSemigroup H).val * f (1 : IdealSemigroup H).val := by
    rw [← map_mul, ← IdealSemigroup.val_mul, mul_one]
  exact ⟨one_mem_powerSemigroup_of_mul_self_eq_of_isPeriodic_units hHSA hHD hperH hM1,
    one_mem_powerSemigroup_of_mul_self_eq_of_isPeriodic_units hKSA hKD hperK hM2⟩

/-- Explicit restriction of a power-semigroup isomorphism `PowerSemigroup H ≃* PowerSemigroup K`
to `IdealSemigroup H ≃* IdealSemigroup K` when `H` and `K` are strongly Archimedean, cancellative,
duo monoids and at least one of them is reduced. -/
def idealSemigroupEquivOfPowerSemigroupEquivOfReduced {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (hred : IsReducedMonoid H ∨ IsReducedMonoid K)
    (f : PowerSemigroup H ≃* PowerSemigroup K) :
    IdealSemigroup H ≃* IdealSemigroup K :=
  let h12 := one_mem_symm_one_of_reduced hHSA hHD hKSA hKD hred f
  idealSemigroupEquiv_of_powerSemigroupEquiv f h12.1 h12.2

@[simp, grind =] theorem val_idealSemigroupEquivOfPowerSemigroupEquivOfReduced
    {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (hred : IsReducedMonoid H ∨ IsReducedMonoid K)
    (f : PowerSemigroup H ≃* PowerSemigroup K) (I : IdealSemigroup H) :
    (idealSemigroupEquivOfPowerSemigroupEquivOfReduced hHSA hHD hKSA hKD hred f I).val =
      f I.val :=
  val_idealSemigroupEquiv_of_powerSemigroupEquiv f
    (one_mem_symm_one_of_reduced hHSA hHD hKSA hKD hred f).1
    (one_mem_symm_one_of_reduced hHSA hHD hKSA hKD hred f).2 I

@[simp, grind =] theorem val_idealSemigroupEquivOfPowerSemigroupEquivOfReduced_symm
    {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (hred : IsReducedMonoid H ∨ IsReducedMonoid K)
    (f : PowerSemigroup H ≃* PowerSemigroup K) (J : IdealSemigroup K) :
    ((idealSemigroupEquivOfPowerSemigroupEquivOfReduced hHSA hHD hKSA hKD hred f).symm J).val =
      f.symm J.val :=
  val_idealSemigroupEquiv_of_powerSemigroupEquiv_symm f
    (one_mem_symm_one_of_reduced hHSA hHD hKSA hKD hred f).1
    (one_mem_symm_one_of_reduced hHSA hHD hKSA hKD hred f).2 J

/-- Every isomorphism `f : PowerSemigroup H ≃* PowerSemigroup K` between strongly Archimedean,
cancellative, duo monoids with at least one reduced restricts to an isomorphism
`IdealSemigroup H ≃* IdealSemigroup K`. -/
theorem idealSemigroupEquiv_of_powerSemigroupEquiv_of_reduced {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (hred : IsReducedMonoid H ∨ IsReducedMonoid K)
    (f : PowerSemigroup H ≃* PowerSemigroup K) :
    ∃ Φ : IdealSemigroup H ≃* IdealSemigroup K, ∀ I : IdealSemigroup H, (Φ I).val = f I.val :=
  ⟨idealSemigroupEquivOfPowerSemigroupEquivOfReduced hHSA hHD hKSA hKD hred f,
    val_idealSemigroupEquivOfPowerSemigroupEquivOfReduced hHSA hHD hKSA hKD hred f⟩

/-- Global isomorphism implies ideal-semigroup isomorphism for strongly Archimedean, cancellative,
duo monoids when at least one of them is reduced. -/
theorem nonempty_idealSemigroupEquiv_of_globallyIsomorphic_of_reduced {H K : Type*}
    [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (hred : IsReducedMonoid H ∨ IsReducedMonoid K)
    (hglob : GloballyIsomorphic H K) :
    Nonempty (IdealSemigroup H ≃* IdealSemigroup K) :=
  let ⟨f⟩ := globallyIsomorphic_iff.mp hglob
  ⟨idealSemigroupEquivOfPowerSemigroupEquivOfReduced hHSA hHD hKSA hKD hred f⟩

/-- If `H` and `K` are globally isomorphic, strongly Archimedean, cancellative, duo monoids and
at least one of them is reduced, then `H` and `K` are isomorphic. -/
theorem mulEquiv_of_globallyIsomorphic_of_stronglyArchimedean_cancel_duo_reduced
    {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (hred : IsReducedMonoid H ∨ IsReducedMonoid K)
    (hglob : GloballyIsomorphic H K) :
    Nonempty (H ≃* K) := by
  obtain ⟨f⟩ := globallyIsomorphic_iff.mp hglob
  obtain ⟨hredH, hredK⟩ :=
    both_isReducedMonoid_of_globallyIsomorphic (globallyIsomorphic_iff.mpr ⟨f⟩) hred
  let Φ := idealSemigroupEquivOfPowerSemigroupEquivOfReduced hHSA hHD hKSA hKD hred f
  let ψ := reducedQuotientMulEquiv_of_idealSemigroupEquiv hHSA hHD hKSA hKD Φ
  have _ : IsCancelMul (Unitization H) := Unitization.isCancelMul
  have _ : IsCancelMul (Unitization K) := Unitization.isCancelMul
  have hredUH : IsReducedMonoid (Unitization H) :=
    isReducedMonoid_of_unitsMulEquiv (Units.mapEquiv (Unitization.monoidMulEquiv H)) hredH
  have hredUK : IsReducedMonoid (Unitization K) :=
    isReducedMonoid_of_unitsMulEquiv (Units.mapEquiv (Unitization.monoidMulEquiv K)) hredK
  let eH := reducedQuotientMulEquivOfReduced hHD hredUH (IsCancelMul.toIsUnitCancellativeMonoid _)
  let eK := reducedQuotientMulEquivOfReduced hKD hredUK (IsCancelMul.toIsUnitCancellativeMonoid _)
  exact ⟨eH.trans (ψ.trans eK.symm)⟩

end GlobalIsoTheorem

/-! ### Non-Commutative Reduced Witness and Joint Non-Vacuity -/

section NonCommReducedWitness

/-- There exists a non-commutative, strongly Archimedean, cancellative, reduced, duo monoid,
constructed as the unitization of the non-units subsemigroup of the nonzero skew formal power
series over `GaloisField 2 2` twisted by the inverse Frobenius automorphism. -/
theorem exists_noncomm_stronglyArchimedean_cancel_reduced_duo_monoid :
    ∃ (M : Type) (_ : Monoid M),
      IsStronglyArchimedean M ∧ IsCancelMul M ∧ IsDuo M ∧ IsReducedMonoid M ∧
        ∃ x y : M, x * y ≠ y * x := by
  let σ := frobeniusEquiv (GaloisField 2 2) 2
  let τ : GaloisField 2 2 →+* GaloisField 2 2 := σ.symm
  let R := UnivariateSkewPowerSeries τ
  let H := nonZeroDivisors R
  have _ : IsDomain R := isDomain_univariateSkewPowerSeries σ.symm.injective
  have hHSA : IsStronglyArchimedean H := isStronglyArchimedean_nonZeroDivisors_skewSeries σ
  have _ : IsCancelMul H := isCancelMul_nonZeroDivisors_skewSeries σ
  have hHD : IsDuo H := isDuo_nonZeroDivisors_skewSeries σ
  have hHuc : Monoid.IsUnitCancellativeMonoid H := IsCancelMul.toIsUnitCancellativeMonoid _
  have hX_mem : (UnivariateSkewPowerSeries.X : R) ∈ H :=
    mem_nonZeroDivisors_of_ne_zero UnivariateSkewPowerSeries.X_ne_zero
  have hX_nu : ¬ IsUnit (⟨UnivariateSkewPowerSeries.X, hX_mem⟩ : H) := by
    rw [isUnit_nonZeroDivisors_iff, isUnit_skewSeries_iff_coeff_zero_ne_zero,
      UnivariateSkewPowerSeries.coeff_X_zero]
    exact not_not.mpr rfl
  have hne : ∃ x : H, ¬ IsUnit x := ⟨⟨_, hX_mem⟩, hX_nu⟩
  let K := nonUnitsSubsemigroup H hHD hne
  let M := Unitization K
  refine ⟨M, inferInstance,
    isStronglyArchimedean_unitization_nonUnits hHD hne hHSA,
    isCancelMul_unitization_nonUnits hHD hne,
    isDuo_unitization_nonUnits hHD hHuc hne,
    isReducedMonoid_unitization_nonUnits hHD hHuc hne, ?_⟩
  obtain ⟨a, ha⟩ := exists_sq_ne_self_galoisField22
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (by simp)
  have hCa_ne : (UnivariateSkewPowerSeries.C a : R) ≠ 0 := by
    simpa only [ne_eq, UnivariateSkewPowerSeries.C_eq_zero_iff] using ha0
  have hCaX_mem : (UnivariateSkewPowerSeries.C a * UnivariateSkewPowerSeries.X : R) ∈ H :=
    mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hCa_ne UnivariateSkewPowerSeries.X_ne_zero)
  have hCaX_nu : ¬ IsUnit
      (⟨UnivariateSkewPowerSeries.C a * UnivariateSkewPowerSeries.X, hCaX_mem⟩ : H) := by
    rw [isUnit_nonZeroDivisors_iff, isUnit_skewSeries_iff_coeff_zero_ne_zero,
      UnivariateSkewPowerSeries.coeff_mul_X_zero]
    exact not_not.mpr rfl
  let xK : K := ⟨⟨UnivariateSkewPowerSeries.X, hX_mem⟩, mem_nonUnitsSubsemigroup_iff.mpr hX_nu⟩
  let yK : K := ⟨⟨UnivariateSkewPowerSeries.C a * UnivariateSkewPowerSeries.X, hCaX_mem⟩,
    mem_nonUnitsSubsemigroup_iff.mpr hCaX_nu⟩
  refine ⟨Unitization.coe xK, Unitization.coe yK, fun hcomm ↦ ?_⟩
  rw [← Unitization.coe_mul, ← Unitization.coe_mul, Unitization.coe_inj] at hcomm
  have hR := congrArg (fun z : K ↦ UnivariateSkewPowerSeries.coeff ((z : H) : R) 2) hcomm
  change UnivariateSkewPowerSeries.coeff
      (UnivariateSkewPowerSeries.X *
        (UnivariateSkewPowerSeries.C a * UnivariateSkewPowerSeries.X : R)) (1 + 1) =
    UnivariateSkewPowerSeries.coeff
      ((UnivariateSkewPowerSeries.C a * UnivariateSkewPowerSeries.X : R) *
        UnivariateSkewPowerSeries.X) (1 + 1) at hR
  rw [UnivariateSkewPowerSeries.coeff_X_mul_succ,
    UnivariateSkewPowerSeries.coeff_mul_X_succ,
    UnivariateSkewPowerSeries.coeff_mul_X_succ,
    UnivariateSkewPowerSeries.coeff_mul_X_succ,
    UnivariateSkewPowerSeries.coeff_C_zero] at hR
  have hfix : σ a = a := calc
    σ a = σ (τ a) := by rw [hR]
    _ = a := σ.apply_symm_apply a
  apply ha
  rw [← frobeniusEquiv_def (GaloisField 2 2) 2 a]
  exact hfix

/-- Joint non-vacuity witness for the global isomorphism theorem on a nontrivial, non-group,
non-commutative, strongly Archimedean, cancellative, reduced, duo monoid `H` and its isomorphic
unitization `K = Unitization H`. -/
theorem powerSemigroup_isom_nonvacuous :
    ∃ (H K : Type) (_ : Monoid H) (_ : Monoid K)
      (_ : IsCancelMul H) (_ : IsCancelMul K),
      Nontrivial H ∧ (¬ ∀ x : H, IsUnit x) ∧
      IsStronglyArchimedean H ∧ IsDuo H ∧ IsReducedMonoid H ∧
      IsStronglyArchimedean K ∧ IsDuo K ∧ IsReducedMonoid K ∧
      (∃ x y : H, x * y ≠ y * x) ∧
      Nontrivial (PowerSemigroup H) ∧ Nontrivial (IdealSemigroup H) ∧
      GloballyIsomorphic H K ∧
      Nonempty (IdealSemigroup H ≃* IdealSemigroup K) ∧
      Nonempty (H ≃* K) := by
  obtain ⟨H, mH, hHSA, hHC, hHD, hHred, x, y, hxy⟩ :=
    exists_noncomm_stronglyArchimedean_cancel_reduced_duo_monoid
  let K := Unitization H
  have hntH : Nontrivial H := ⟨⟨x, y, fun h ↦ hxy (by rw [h])⟩⟩
  have hnot_grp : ¬ ∀ z : H, IsUnit z := fun hall ↦
    hxy (by rw [hHred.eq_one_of_isUnit (hall x), hHred.eq_one_of_isUnit (hall y)])
  have hntI : Nontrivial (IdealSemigroup H) :=
    (nontrivial_principalIdealSubsemigroup_iff hHD).mp
      (nontrivial_principalIdealSubsemigroup_of_not_forall_isUnit hHD hnot_grp)
  have hKSA : IsStronglyArchimedean K := isStronglyArchimedean_unitization hHSA
  have hKC : IsCancelMul K := Unitization.isCancelMul
  have hKD : IsDuo K := hHD.unitization
  have hKred : IsReducedMonoid K :=
    isReducedMonoid_of_unitsMulEquiv (Units.mapEquiv (Unitization.monoidMulEquiv H)) hHred
  have hglob : GloballyIsomorphic H K :=
    globallyIsomorphic_iff.mpr ⟨PowerSemigroup.congr (Unitization.monoidMulEquiv H)⟩
  exact ⟨H, K, mH, inferInstance, hHC, hKC, hntH, hnot_grp, hHSA, hHD, hHred, hKSA, hKD, hKred,
    ⟨x, y, hxy⟩, inferInstance, hntI, hglob,
    nonempty_idealSemigroupEquiv_of_globallyIsomorphic_of_reduced
      hHSA hHD hKSA hKD (Or.inl hHred) hglob,
    mulEquiv_of_globallyIsomorphic_of_stronglyArchimedean_cancel_duo_reduced
      hHSA hHD hKSA hKD (Or.inl hHred) hglob⟩

end NonCommReducedWitness

end Papers.arxiv_2410_15622
