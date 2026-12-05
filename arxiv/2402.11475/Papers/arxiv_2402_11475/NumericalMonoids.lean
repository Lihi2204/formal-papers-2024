module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali,
   "On the isomorphism problem for power semigroups", arXiv:2402.11475 (2024-02-18),
   https://arxiv.org/abs/2402.11475.
   Original paper copyright (c) 2024 Salvatore Tringali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2402_11475.IsomorphismTheorem
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

/-!
# Monoids, Surjective Semigroup Homomorphisms, and Numerical Monoids

This module formalizes the concluding monoid and numerical-monoid remarks of Tringali's paper on
the isomorphism problem for power semigroups:
1. Scoped `One`/`Monoid`/`CommMonoid` (and additive) structures on `PowerSemigroup` and
   `FinPowerSemigroup` with identity $\{1\}$ (resp. $\{0\}$).
2. Upgrading surjective semigroup homomorphisms between `MulOneClass` (resp. `AddZeroClass`)
   structures to `MonoidHom` (resp. `AddMonoidHom`), yielding the equivalence between semigroup
   isomorphisms and bijective monoid homomorphisms.
3. Higgins' rigidity theorem for numerical semigroups $H, K \le \mathbb{N}$ (every additive
   isomorphism acts as the identity, so $H \simeq^+ K \iff H = K$) and the resulting recovery of
   the Bienvenu–Geroldinger theorem for finitary and large additive power semigroups of numerical
   monoids (for both semigroup and monoid isomorphisms), together with concrete witnesses on
   $\langle 3, 5 \rangle$, $\langle 4, 5 \rangle$, and $\langle 3, 5, 8 \rangle$.

## Main declarations

- `instPowerSemigroupOne`, `instPowerSemigroupMonoid`, `instPowerSemigroupCommMonoid`,
  `instFinPowerSemigroupOne`, `instFinPowerSemigroupMonoid`, `instFinPowerSemigroupCommMonoid`
  (and additive counterparts): scoped monoid and commutative monoid instances on large and
  finitary power semigroups, together with `_one_def`, `_coe_one`, `_mem_one_iff`, and
  `_one_eq_singleton` API lemmas.
- `mulHom_map_one_of_surjective`, `mulHom_toMonoidHomOfSurjective`,
  `mulHom_toMonoidHomOfSurjective_def`, `coe_mulHom_toMonoidHomOfSurjective`,
  `nonempty_mulEquiv_iff_exists_bijective_monoidHom` (and additive counterparts): surjective
  semigroup homomorphisms preserve identity, and two monoids are semigroup-isomorphic if and
  only if they are monoid-isomorphic.
- `addEquiv_apply_eq_of_isNumericalSemigroup`, `eq_of_addEquiv_of_isNumericalSemigroup`,
  `nonempty_addEquiv_iff_eq_of_isNumericalSemigroup`: Higgins' rigidity theorem for numerical
  semigroups.
- `finAddPowerSemigroup_nonempty_addEquiv_iff_eq`, `addPowerSemigroup_nonempty_addEquiv_iff_eq`,
  `finAddPowerSemigroup_exists_bijective_addMonoidHom_iff_eq`,
  `addPowerSemigroup_exists_bijective_addMonoidHom_iff_eq`: Bienvenu–Geroldinger global
  isomorphism theorems for numerical monoids.
- `numericalSemigroup_closure_three_five_four_five_witnesses`,
  `numericalSemigroup_closure_three_five_eight_witnesses`: concrete non-vacuity, separation,
  and positive isomorphism witnesses on numerical semigroups.

## Source correspondence

- Specification file: `tringali.tex` (`arXiv:2402.11475`):
  - Section 2, concluding numerical-monoid remarks (lines 267–273) and Acknowledgements
    (line 276): `instPowerSemigroupMonoid`, `instFinPowerSemigroupMonoid`,
    `mulHom_map_one_of_surjective`, `mulHom_toMonoidHomOfSurjective`,
    `nonempty_mulEquiv_iff_exists_bijective_monoidHom`,
    `addEquiv_apply_eq_of_isNumericalSemigroup`,
    `nonempty_addEquiv_iff_eq_of_isNumericalSemigroup`,
    `finAddPowerSemigroup_nonempty_addEquiv_iff_eq`,
    `addPowerSemigroup_nonempty_addEquiv_iff_eq`,
    `finAddPowerSemigroup_exists_bijective_addMonoidHom_iff_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_11475

section MonoidInstances

open scoped Pointwise

/-- Scoped identity element $\{1\}$ in `PowerSemigroup S` when $S$ has a `1`. -/
@[to_additive instAddPowerSemigroupZero
/-- Scoped zero element $\{0\}$ in `AddPowerSemigroup S` when $S$ has a `0`. -/]
scoped instance instPowerSemigroupOne {S : Type*} [One S] : One (PowerSemigroup S) :=
  ⟨⟨{1}, Set.singleton_nonempty 1⟩⟩

/-- Definitional unfolding of `1` in `PowerSemigroup S`. -/
@[to_additive addPowerSemigroup_zero_def
/-- Definitional unfolding of `0` in `AddPowerSemigroup S`. -/]
lemma powerSemigroup_one_def {S : Type*} [One S] :
    (1 : PowerSemigroup S) = ⟨({1} : Set S), Set.singleton_nonempty 1⟩ :=
  rfl

/-- The underlying set of `1 : PowerSemigroup S` is `{1}`. -/
@[to_additive addPowerSemigroup_coe_zero
/-- The underlying set of `0 : AddPowerSemigroup S` is `{0}`. -/]
lemma powerSemigroup_coe_one {S : Type*} [One S] : ((1 : PowerSemigroup S) : Set S) = {1} :=
  rfl

/-- Membership in `1 : PowerSemigroup S` holds if and only if the element equals `1`. -/
@[to_additive addPowerSemigroup_mem_zero_iff
/-- Membership in `0 : AddPowerSemigroup S` holds if and only if the element equals `0`. -/]
lemma powerSemigroup_mem_one_iff {S : Type*} [One S] {x : S} :
    x ∈ (1 : PowerSemigroup S) ↔ x = 1 :=
  Set.mem_singleton_iff

/-- The identity `1 : PowerSemigroup S` coincides with `PowerSemigroup.singleton 1`. -/
@[to_additive addPowerSemigroup_zero_eq_singleton
/-- The zero `0 : AddPowerSemigroup S` coincides with `AddPowerSemigroup.singleton 0`. -/]
lemma powerSemigroup_one_eq_singleton {S : Type*} [One S] :
    (1 : PowerSemigroup S) = PowerSemigroup.singleton 1 :=
  rfl

/-- `PowerSemigroup S` is a monoid whenever $S$ is a monoid. -/
@[to_additive instAddPowerSemigroupAddMonoid
/-- `AddPowerSemigroup S` is an additive monoid whenever $S$ is an additive monoid. -/]
scoped instance instPowerSemigroupMonoid {S : Type*} [Monoid S] : Monoid (PowerSemigroup S) where
  one_mul X := SetLike.coe_injective
    (by rw [PowerSemigroup.coe_mul, powerSemigroup_coe_one, Set.singleton_one, one_mul])
  mul_one X := SetLike.coe_injective
    (by rw [PowerSemigroup.coe_mul, powerSemigroup_coe_one, Set.singleton_one, mul_one])

/-- `PowerSemigroup S` is a commutative monoid whenever $S$ is a commutative monoid. -/
@[to_additive instAddPowerSemigroupAddCommMonoid
/-- `AddPowerSemigroup S` is a commutative additive monoid whenever $S$ is a commutative additive
monoid. -/]
scoped instance instPowerSemigroupCommMonoid {S : Type*} [CommMonoid S] :
    CommMonoid (PowerSemigroup S) where
  mul_comm X Y := SetLike.coe_injective (mul_comm (X : Set S) Y)

/-- Scoped identity element $\{1\}$ in `FinPowerSemigroup S` when $S$ has a `1`. -/
@[to_additive instFinAddPowerSemigroupZero
/-- Scoped zero element $\{0\}$ in `FinAddPowerSemigroup S` when $S$ has a `0`. -/]
scoped instance instFinPowerSemigroupOne {S : Type*} [One S] : One (FinPowerSemigroup S) :=
  ⟨⟨{1}, Set.finite_singleton 1, Set.singleton_nonempty 1⟩⟩

/-- Definitional unfolding of `1` in `FinPowerSemigroup S`. -/
@[to_additive finAddPowerSemigroup_zero_def
/-- Definitional unfolding of `0` in `FinAddPowerSemigroup S`. -/]
lemma finPowerSemigroup_one_def {S : Type*} [One S] :
    (1 : FinPowerSemigroup S) =
      ⟨({1} : Set S), Set.finite_singleton 1, Set.singleton_nonempty 1⟩ :=
  rfl

/-- The underlying set of `1 : FinPowerSemigroup S` is `{1}`. -/
@[to_additive finAddPowerSemigroup_coe_zero
/-- The underlying set of `0 : FinAddPowerSemigroup S` is `{0}`. -/]
lemma finPowerSemigroup_coe_one {S : Type*} [One S] :
    ((1 : FinPowerSemigroup S) : Set S) = {1} :=
  rfl

/-- Membership in `1 : FinPowerSemigroup S` holds if and only if the element equals `1`. -/
@[to_additive finAddPowerSemigroup_mem_zero_iff
/-- Membership in `0 : FinAddPowerSemigroup S` holds if and only if the element equals `0`. -/]
lemma finPowerSemigroup_mem_one_iff {S : Type*} [One S] {x : S} :
    x ∈ (1 : FinPowerSemigroup S) ↔ x = 1 :=
  Set.mem_singleton_iff

/-- The identity `1 : FinPowerSemigroup S` coincides with `FinPowerSemigroup.singleton 1`. -/
@[to_additive finAddPowerSemigroup_zero_eq_singleton
/-- The zero `0 : FinAddPowerSemigroup S` coincides with `FinAddPowerSemigroup.singleton 0`. -/]
lemma finPowerSemigroup_one_eq_singleton {S : Type*} [One S] :
    (1 : FinPowerSemigroup S) = FinPowerSemigroup.singleton 1 :=
  rfl

/-- `FinPowerSemigroup S` is a monoid whenever $S$ is a monoid. -/
@[to_additive instFinAddPowerSemigroupAddMonoid
/-- `FinAddPowerSemigroup S` is an additive monoid whenever $S$ is an additive monoid. -/]
scoped instance instFinPowerSemigroupMonoid {S : Type*} [Monoid S] :
    Monoid (FinPowerSemigroup S) where
  one_mul X := SetLike.coe_injective
    (by rw [FinPowerSemigroup.coe_mul, finPowerSemigroup_coe_one, Set.singleton_one, one_mul])
  mul_one X := SetLike.coe_injective
    (by rw [FinPowerSemigroup.coe_mul, finPowerSemigroup_coe_one, Set.singleton_one, mul_one])

/-- `FinPowerSemigroup S` is a commutative monoid whenever $S$ is a commutative monoid. -/
@[to_additive instFinAddPowerSemigroupAddCommMonoid
/-- `FinAddPowerSemigroup S` is a commutative additive monoid whenever $S$ is a commutative
additive monoid. -/]
scoped instance instFinPowerSemigroupCommMonoid {S : Type*} [CommMonoid S] :
    CommMonoid (FinPowerSemigroup S) where
  mul_comm X Y := SetLike.coe_injective (mul_comm (X : Set S) Y)

end MonoidInstances

section SurjectiveSemigroupHoms

/-- Any surjective multiplicative semigroup homomorphism between `MulOneClass` structures maps `1`
to `1`. -/
@[to_additive
/-- Any surjective additive semigroup homomorphism between `AddZeroClass` structures maps `0` to
`0`. -/]
theorem mulHom_map_one_of_surjective {H K : Type*} [MulOneClass H] [MulOneClass K]
    (f : H →ₙ* K) (hf : Function.Surjective f) : f 1 = 1 := by
  obtain ⟨x, hx⟩ := hf 1
  calc
    f 1 = 1 * f 1 := (one_mul _).symm
    _ = f x * f 1 := by rw [hx]
    _ = f (x * 1) := (map_mul f x 1).symm
    _ = f x := by rw [mul_one]
    _ = 1 := hx

/-- Upgrading a surjective multiplicative semigroup homomorphism between `MulOneClass` structures
to a `MonoidHom`. -/
@[to_additive
/-- Upgrading a surjective additive semigroup homomorphism between `AddZeroClass` structures to
an `AddMonoidHom`. -/]
def mulHom_toMonoidHomOfSurjective {H K : Type*} [MulOneClass H] [MulOneClass K]
    (f : H →ₙ* K) (hf : Function.Surjective f) : H →* K where
  toFun := f
  map_one' := mulHom_map_one_of_surjective f hf
  map_mul' := map_mul f

/-- Definitional unfolding of `mulHom_toMonoidHomOfSurjective`. -/
@[to_additive
/-- Definitional unfolding of `addHom_toAddMonoidHomOfSurjective`. -/]
lemma mulHom_toMonoidHomOfSurjective_def {H K : Type*} [MulOneClass H] [MulOneClass K]
    (f : H →ₙ* K) (hf : Function.Surjective f) :
    mulHom_toMonoidHomOfSurjective f hf =
      { toFun := f, map_one' := mulHom_map_one_of_surjective f hf, map_mul' := map_mul f } := by
  rfl

/-- Coercing `mulHom_toMonoidHomOfSurjective f hf` to a function agrees with `f`. -/
@[to_additive (attr := simp, grind =)
/-- Coercing `addHom_toAddMonoidHomOfSurjective f hf` to a function agrees with `f`. -/]
lemma coe_mulHom_toMonoidHomOfSurjective {H K : Type*} [MulOneClass H] [MulOneClass K]
    (f : H →ₙ* K) (hf : Function.Surjective f) :
    ⇑(mulHom_toMonoidHomOfSurjective f hf) = f := by
  rfl

/-- Two `MulOneClass` structures are semigroup-isomorphic (`H ≃* K`) if and only if they admit a
bijective `MonoidHom` (`H →* K`). -/
@[to_additive
/-- Two `AddZeroClass` structures are additive-semigroup-isomorphic (`H ≃+ K`) if and only if
they admit a bijective `AddMonoidHom` (`H →+ K`). -/]
theorem nonempty_mulEquiv_iff_exists_bijective_monoidHom {H K : Type*}
    [MulOneClass H] [MulOneClass K] :
    Nonempty (H ≃* K) ↔ ∃ f : H →* K, Function.Bijective f := by
  constructor
  · rintro ⟨e⟩
    exact ⟨mulHom_toMonoidHomOfSurjective e.toMulHom e.surjective, e.bijective⟩
  · rintro ⟨f, hf⟩
    exact ⟨MulEquiv.ofBijective (f : H →ₙ* K) hf⟩

end SurjectiveSemigroupHoms

section HigginsAndBienvenuGeroldinger

/-- Every additive isomorphism between two numerical semigroups $H, K \le \mathbb{N}$ acts as the
identity on $\mathbb{N}$. -/
theorem addEquiv_apply_eq_of_isNumericalSemigroup {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup) (f : H ≃+ K) (x : H) :
    (f x : ℕ) = x := by
  have hcross : ∀ a b : H, (b : ℕ) * (f a : ℕ) = (a : ℕ) * (f b : ℕ) := by
    intro a b
    have hnsmul : (b : ℕ) • a = (a : ℕ) • b := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_nsmul, smul_eq_mul]
      exact mul_comm (b : ℕ) (a : ℕ)
    have hmap := congrArg (fun z : K ↦ (z : ℕ)) (congrArg f hnsmul)
    simpa only [map_nsmul, AddSubmonoidClass.coe_nsmul, smul_eq_mul] using hmap
  set n : ℕ := H.numericalConductor + 1
  have hnH : n ∈ H := AddSubmonoid.mem_of_numericalConductor_le hH (Nat.le_succ _)
  have hn1H : n + 1 ∈ H := AddSubmonoid.mem_of_numericalConductor_le hH (Nat.le_add_right _ 2)
  let u : H := ⟨n, hnH⟩
  let v : H := ⟨n + 1, hn1H⟩
  have huv : n * (f v : ℕ) = (n + 1) * (f u : ℕ) := by
    have h := hcross v u
    simpa [u, v] using h
  have hdvd1 : n ∣ (f u : ℕ) := by
    have hcop : Nat.Coprime n (n + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
    refine hcop.dvd_of_dvd_mul_left ⟨(f v : ℕ), ?_⟩
    exact (mul_comm (n + 1) (f u : ℕ)).symm ▸ huv.symm
  set m : ℕ := K.numericalConductor + 1
  have hmK : m ∈ K := AddSubmonoid.mem_of_numericalConductor_le hK (Nat.le_succ _)
  have hm1K : m + 1 ∈ K := AddSubmonoid.mem_of_numericalConductor_le hK (Nat.le_add_right _ 2)
  let x₀ : H := f.symm ⟨m, hmK⟩
  let y₀ : H := f.symm ⟨m + 1, hm1K⟩
  have hfx₀ : (f x₀ : ℕ) = m := congrArg Subtype.val (f.apply_symm_apply ⟨m, hmK⟩)
  have hfy₀ : (f y₀ : ℕ) = m + 1 := congrArg Subtype.val (f.apply_symm_apply ⟨m + 1, hm1K⟩)
  have hdiv_m : (f u : ℕ) ∣ m * n := by
    refine ⟨(x₀ : ℕ), ?_⟩
    have h := hcross u x₀
    rw [hfx₀] at h
    calc
      m * n = n * m := mul_comm m n
      _ = (x₀ : ℕ) * (f u : ℕ) := by simpa [u] using h.symm
      _ = (f u : ℕ) * (x₀ : ℕ) := mul_comm _ _
  have hdiv_m1 : (f u : ℕ) ∣ m * n + n := by
    refine ⟨(y₀ : ℕ), ?_⟩
    have h := hcross u y₀
    rw [hfy₀] at h
    calc
      m * n + n = (m + 1) * n := (Nat.succ_mul m n).symm
      _ = n * (m + 1) := mul_comm (m + 1) n
      _ = (y₀ : ℕ) * (f u : ℕ) := by simpa [u] using h.symm
      _ = (f u : ℕ) * (y₀ : ℕ) := mul_comm _ _
  have hdvd2 : (f u : ℕ) ∣ n := (Nat.dvd_add_right hdiv_m).mp hdiv_m1
  have hfu : (f u : ℕ) = n := Nat.dvd_antisymm hdvd2 hdvd1
  have hzx : n * (f x : ℕ) = n * (x : ℕ) := by
    have h := hcross x u
    rw [hfu] at h
    simpa [u, mul_comm] using h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) hzx

/-- If two numerical semigroups $H, K \le \mathbb{N}$ are additively isomorphic, then $H = K$. -/
theorem eq_of_addEquiv_of_isNumericalSemigroup {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup) (h : Nonempty (H ≃+ K)) :
    H = K := by
  obtain ⟨f⟩ := h
  ext n
  constructor
  · intro hn
    have hfn : (f ⟨n, hn⟩ : ℕ) = n := addEquiv_apply_eq_of_isNumericalSemigroup hH hK f ⟨n, hn⟩
    exact hfn ▸ (f ⟨n, hn⟩).2
  · intro hn
    have hfn : (f.symm ⟨n, hn⟩ : ℕ) = n :=
      addEquiv_apply_eq_of_isNumericalSemigroup hK hH f.symm ⟨n, hn⟩
    exact hfn ▸ (f.symm ⟨n, hn⟩).2

/-- Two numerical semigroups $H, K \le \mathbb{N}$ are additively isomorphic if and only if
$H = K$. -/
theorem nonempty_addEquiv_iff_eq_of_isNumericalSemigroup {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup) :
    Nonempty (H ≃+ K) ↔ H = K :=
  ⟨eq_of_addEquiv_of_isNumericalSemigroup hH hK, fun h ↦ h ▸ ⟨AddEquiv.refl H⟩⟩

/-- Two numerical semigroups $H, K \le \mathbb{N}$ have isomorphic finitary additive power
semigroups $\mathcal{P}_{\mathrm{fin}}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}}(K)$ if and only
if $H = K$. -/
theorem finAddPowerSemigroup_nonempty_addEquiv_iff_eq {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup) :
    Nonempty (FinAddPowerSemigroup H ≃+ FinAddPowerSemigroup K) ↔ H = K :=
  (nonempty_finAddPowerSemigroup_addEquiv_iff (H := H) (K := K) (Or.inl inferInstance)).trans
    (nonempty_addEquiv_iff_eq_of_isNumericalSemigroup hH hK)

/-- Two numerical semigroups $H, K \le \mathbb{N}$ have isomorphic large additive power
semigroups $\mathcal{P}(H) \simeq^+ \mathcal{P}(K)$ if and only if $H = K$. -/
theorem addPowerSemigroup_nonempty_addEquiv_iff_eq {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup) :
    Nonempty (AddPowerSemigroup H ≃+ AddPowerSemigroup K) ↔ H = K :=
  (nonempty_addPowerSemigroup_addEquiv_iff (H := H) (K := K) (Or.inl inferInstance)).trans
    (nonempty_addEquiv_iff_eq_of_isNumericalSemigroup hH hK)

/-- Bienvenu–Geroldinger theorem in monoid-isomorphism form: two numerical semigroups
$H, K \le \mathbb{N}$ admit a bijective `AddMonoidHom` between their finitary additive power
monoids $\mathcal{P}_{\mathrm{fin}}(H) \to^+ \mathcal{P}_{\mathrm{fin}}(K)$ if and only if
$H = K$. -/
theorem finAddPowerSemigroup_exists_bijective_addMonoidHom_iff_eq {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup) :
    (∃ f : FinAddPowerSemigroup H →+ FinAddPowerSemigroup K, Function.Bijective f) ↔ H = K :=
  nonempty_addEquiv_iff_exists_bijective_addMonoidHom.symm.trans
    (finAddPowerSemigroup_nonempty_addEquiv_iff_eq hH hK)

/-- Monoid-isomorphism form for large power monoids of numerical semigroups: two numerical
semigroups $H, K \le \mathbb{N}$ admit a bijective `AddMonoidHom` between
$\mathcal{P}(H)$ and $\mathcal{P}(K)$ if and only if $H = K$. -/
theorem addPowerSemigroup_exists_bijective_addMonoidHom_iff_eq {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup) :
    (∃ f : AddPowerSemigroup H →+ AddPowerSemigroup K, Function.Bijective f) ↔ H = K :=
  nonempty_addEquiv_iff_exists_bijective_addMonoidHom.symm.trans
    (addPowerSemigroup_nonempty_addEquiv_iff_eq hH hK)

end HigginsAndBienvenuGeroldinger

section ConcreteWitnesses

/-- Concrete non-vacuity and separation witnesses on the numerical semigroups
$\langle 3, 5 \rangle$ and $\langle 4, 5 \rangle$: both are cancellative commutative numerical
semigroups, $\langle 3, 5 \rangle \ne \langle 4, 5 \rangle$, and neither their finitary nor
their large additive power semigroups (as semigroups or as monoids) are isomorphic. -/
theorem numericalSemigroup_closure_three_five_four_five_witnesses :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).IsNumericalSemigroup ∧
      (AddSubmonoid.closure ({4, 5} : Set ℕ)).IsNumericalSemigroup ∧
      IsCancelAdd (AddSubmonoid.closure ({3, 5} : Set ℕ)) ∧
      IsCancelAdd (AddSubmonoid.closure ({4, 5} : Set ℕ)) ∧
      IsAddCommutative (AddSubmonoid.closure ({3, 5} : Set ℕ)) ∧
      IsAddCommutative (AddSubmonoid.closure ({4, 5} : Set ℕ)) ∧
      AddSubmonoid.closure ({3, 5} : Set ℕ) ≠ AddSubmonoid.closure ({4, 5} : Set ℕ) ∧
      IsEmpty (FinAddPowerSemigroup (AddSubmonoid.closure ({3, 5} : Set ℕ)) ≃+
        FinAddPowerSemigroup (AddSubmonoid.closure ({4, 5} : Set ℕ))) ∧
      IsEmpty (AddPowerSemigroup (AddSubmonoid.closure ({3, 5} : Set ℕ)) ≃+
        AddPowerSemigroup (AddSubmonoid.closure ({4, 5} : Set ℕ))) ∧
      ¬ (∃ f : FinAddPowerSemigroup (AddSubmonoid.closure ({3, 5} : Set ℕ)) →+
          FinAddPowerSemigroup (AddSubmonoid.closure ({4, 5} : Set ℕ)),
          Function.Bijective f) := by
  have h35 : (AddSubmonoid.closure ({3, 5} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  have h45 : (AddSubmonoid.closure ({4, 5} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 4 5).mpr (by decide)
  have hne : AddSubmonoid.closure ({3, 5} : Set ℕ) ≠ AddSubmonoid.closure ({4, 5} : Set ℕ) := by
    intro heq
    have hmem : (3 : ℕ) ∈ AddSubmonoid.closure ({4, 5} : Set ℕ) :=
      heq ▸ AddSubmonoid.subset_closure (by simp)
    rw [AddSubmonoid.mem_closure_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    simp only [smul_eq_mul] at hab
    omega
  refine ⟨h35, h45, inferInstance, inferInstance, inferInstance, inferInstance, hne, ?_, ?_, ?_⟩
  · exact not_nonempty_iff.mp fun h ↦
      hne ((finAddPowerSemigroup_nonempty_addEquiv_iff_eq h35 h45).mp h)
  · exact not_nonempty_iff.mp fun h ↦
      hne ((addPowerSemigroup_nonempty_addEquiv_iff_eq h35 h45).mp h)
  · exact fun h ↦ hne ((finAddPowerSemigroup_exists_bijective_addMonoidHom_iff_eq h35 h45).mp h)

/-- Concrete positive isomorphism witness on $\langle 3, 5 \rangle = \langle 3, 5, 8 \rangle$:
both closures define the same numerical semigroup and yield isomorphic finitary and large
additive power semigroups (and monoids). -/
theorem numericalSemigroup_closure_three_five_eight_witnesses :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).IsNumericalSemigroup ∧
      (AddSubmonoid.closure ({3, 5, 8} : Set ℕ)).IsNumericalSemigroup ∧
      AddSubmonoid.closure ({3, 5} : Set ℕ) = AddSubmonoid.closure ({3, 5, 8} : Set ℕ) ∧
      Nonempty (FinAddPowerSemigroup (AddSubmonoid.closure ({3, 5} : Set ℕ)) ≃+
        FinAddPowerSemigroup (AddSubmonoid.closure ({3, 5, 8} : Set ℕ))) ∧
      Nonempty (AddPowerSemigroup (AddSubmonoid.closure ({3, 5} : Set ℕ)) ≃+
        AddPowerSemigroup (AddSubmonoid.closure ({3, 5, 8} : Set ℕ))) ∧
      (∃ f : FinAddPowerSemigroup (AddSubmonoid.closure ({3, 5} : Set ℕ)) →+
          FinAddPowerSemigroup (AddSubmonoid.closure ({3, 5, 8} : Set ℕ)),
          Function.Bijective f) := by
  have h35 : (AddSubmonoid.closure ({3, 5} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  have heq :
      AddSubmonoid.closure ({3, 5} : Set ℕ) = AddSubmonoid.closure ({3, 5, 8} : Set ℕ) := by
    refine le_antisymm (AddSubmonoid.closure_mono ?_) (AddSubmonoid.closure_le.mpr ?_)
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact AddSubmonoid.subset_closure (Set.mem_insert 3 _)
      · exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem 3 (Set.mem_singleton 5))
      · exact add_mem (AddSubmonoid.subset_closure (Set.mem_insert 3 _))
          (AddSubmonoid.subset_closure (Set.mem_insert_of_mem 3 (Set.mem_singleton 5)))
  have h358 : (AddSubmonoid.closure ({3, 5, 8} : Set ℕ)).IsNumericalSemigroup := heq ▸ h35
  refine ⟨h35, h358, heq, ?_, ?_, ?_⟩
  · exact (finAddPowerSemigroup_nonempty_addEquiv_iff_eq h35 h358).mpr heq
  · exact (addPowerSemigroup_nonempty_addEquiv_iff_eq h35 h358).mpr heq
  · exact (finAddPowerSemigroup_exists_bijective_addMonoidHom_iff_eq h35 h358).mpr heq

end ConcreteWitnesses

end Papers.arxiv_2402_11475
