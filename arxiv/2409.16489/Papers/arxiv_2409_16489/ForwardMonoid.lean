module

/-
Source paper attribution (adapted work):
This file is an AI-generated Lean 4 formalization adapted from "Forward Operator Monoids"
by Christopher Felder, arXiv:2409.16489 (v1), https://arxiv.org/abs/2409.16489.
Copyright (c) 2024 Christopher Felder. Source paper licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/; legal code:
https://creativecommons.org/licenses/by/4.0/legalcode, including the Section 5 disclaimer of
warranties). Modifications: translated and adapted into Lean 4 definitions and machine-checked
proofs; no endorsement by the author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import Mathlib.Data.PNat.Basic

/-!
# Forward Operator Monoids and Aleph Vectors

Theory of strict commutative monoids, forward operator monoids of bounded linear operators on
complex normed and Hilbert spaces, and cyclic, inner, and aleph vectors, formalizing Sections 2
and 3 of C. Felder, *Forward Operator Monoids* (`arXiv:2409.16489v1`).

A *forward operator monoid* on a complex normed space $H$ is a subset $\mathcal{F}$ of
$H \to_L H$ that is the range of an injective monoid homomorphism $\rho : \Lambda \to H \to_L H$
from a countable strict commutative monoid $\Lambda$ (a commutative monoid in which $j k = 1$
and $j k = k$ each force $j = 1$). On a complex inner product space $H$, a nonzero vector
$h \in H$ is:
- *cyclic* for $\mathcal{F}$ if the closed span $[h]_{\mathcal{F}}$ of $\{T h : T \in \mathcal{F}\}$
  is all of $H$;
- *inner* for $\mathcal{F}$ if $\langle T h, h \rangle = 0$ for every
  $T \in \mathcal{F} \setminus \{I\}$;
- *aleph* for $\mathcal{F}$ if it is both cyclic and inner for $\mathcal{F}$.

## Main declarations

All declarations live in the namespace `Papers.arxiv_2409_16489`:

- `IsStrictCommMonoid`: strict commutative monoid mixin (`j * k = 1 → j = 1` and
  `j * k = k → j = 1`), with scoped instances for `Multiplicative ℕ`, `ℕ+`, `PUnit`, and
  cancellative commutative monoids with trivial units
  (`IsStrictCommMonoid.of_cancelCommMonoid_subsingleton_units`).
- `IsForwardOperatorMonoid`: forward operator monoids in `Set (H →L[ℂ] H)`, with intrinsic
  characterization `isForwardOperatorMonoid_iff`, forward cancellation properties, non-periodicity
  of non-identity elements, and canonical constructors `iterateSet` and
  `isForwardOperatorMonoid_range_pnat`.
- `invariantSubspace`, `nonIdOrbitSubspace`, `IsCyclicFor`, `IsInnerFor`, `IsAlephFor`:
  $\mathcal{F}$-invariant subspaces and cyclic, inner, and aleph predicates.
- `IsForwardOperatorMonoid.mem_orthogonal_nonIdOrbitSubspace_of_isAlephFor`: every aleph vector is
  orthogonal to the closed non-identity orbit subspace of any vector.
- `IsForwardOperatorMonoid.eq_smul_of_isAlephFor`,
  `IsForwardOperatorMonoid.exists_ne_zero_smul_eq_of_isAlephFor`: uniqueness of aleph vectors up
  to a nonzero scalar multiple.
- `IsForwardOperatorMonoid.sub_starProjection_nonIdOrbitSubspace`,
  `IsForwardOperatorMonoid.isInnerFor_iff_exists_sub_starProjection`: orthogonal-projection
  characterization of inner vectors on a Hilbert space.
- `isForwardOperatorMonoid_iterateSet_smul_id`, `not_isInnerFor_iterateSet_smul_id`,
  `not_isCyclicFor_iterateSet_smul_id`: scalar multiples $\alpha I$ ($\alpha$ nonzero and not a
  root of unity) generate a forward operator monoid without inner or cyclic vectors on
  infinite-dimensional spaces.
- `not_finiteDimensional_hardySpace`, `hardyShiftMonoid`,
  `isForwardOperatorMonoid_hardyShiftMonoid`, `isAlephFor_hardyShiftMonoid_hardyBasis_zero`,
  `isCyclicFor_hardyShiftMonoid_sub_hardyBasis_zero_one`: concrete Hardy space instantiation for
  the unilateral forward shift on $H^2(\mathbb{T})$.

## Source correspondence

- `arXiv:2409.16489v1`, Section 2 (`\label{n-and-d}`):
  - Definition 2.1 (`\label{FOM}`) and properties (i)–(v): `IsStrictCommMonoid`,
    `IsForwardOperatorMonoid`, `isForwardOperatorMonoid_iff`, `IsForwardOperatorMonoid.one_mem`,
    `IsForwardOperatorMonoid.mul_mem`, `IsForwardOperatorMonoid.mul_comm`,
    `IsForwardOperatorMonoid.mul_eq_one_iff`, `IsForwardOperatorMonoid.mul_eq_right_iff`,
    `IsForwardOperatorMonoid.eq_singleton_one_of_finite_mulClosed`, `iterateSet`,
    `isForwardOperatorMonoid_iterateSet_iff`, `isForwardOperatorMonoid_range_pnat`.
  - Definition 2.2 (`\label{main-def}`): `invariantSubspace`, `nonIdOrbitSubspace`, `IsCyclicFor`,
    `IsInnerFor`, `IsAlephFor`, `IsForwardOperatorMonoid.map_mem_invariantSubspace`,
    `invariantSubspace_minimal`.
  - Remark 2.3: `hardyShiftMonoid`, `isForwardOperatorMonoid_hardyShiftMonoid`,
    `isAlephFor_hardyShiftMonoid_hardyBasis_zero`,
    `exists_ne_zero_smul_eq_of_isAlephFor_hardyShiftMonoid`,
    `isCyclicFor_hardyShiftMonoid_sub_hardyBasis_zero_one`.
- `arXiv:2409.16489v1`, Section 3 (`\label{aleph}`):
  - Example 3.1: `isForwardOperatorMonoid_iterateSet_smul_id`,
    `invariantSubspace_iterateSet_smul_id`, `not_isInnerFor_iterateSet_smul_id`,
    `not_isCyclicFor_iterateSet_smul_id`, `not_isAlephFor_iterateSet_smul_id`.
  - Lemma 3.2 (`\label{unit_ortho}`):
    `IsForwardOperatorMonoid.mem_orthogonal_nonIdOrbitSubspace_of_isAlephFor`,
    `IsForwardOperatorMonoid.inner_apply_eq_zero_of_isAlephFor`.
  - Theorem 3.3 (`\label{uniqueness}`): `IsForwardOperatorMonoid.eq_smul_of_isAlephFor`,
    `IsForwardOperatorMonoid.exists_ne_zero_smul_eq_of_isAlephFor`.
  - Proposition 3.4 (`\label{cheng-inner}`):
    `IsForwardOperatorMonoid.sub_starProjection_nonIdOrbitSubspace`,
    `IsInnerFor.sub_starProjection_nonIdOrbitSubspace_eq_self`,
    `IsForwardOperatorMonoid.isInnerFor_iff_exists_sub_starProjection`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Set Submodule Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2409_16489

/-! ### Strict commutative monoids -/

/-- A commutative monoid `Λ` is *strict* if the identity `1` is the only left factor of `1` and
left multiplication by any non-identity element has no fixed points. -/
class IsStrictCommMonoid (Λ : Type*) [CommMonoid Λ] : Prop where
  /-- If a product in `Λ` equals `1`, then the left factor is `1`. -/
  eq_one_of_mul_eq_one : ∀ {j k : Λ}, j * k = 1 → j = 1
  /-- If left multiplication by `j` fixes `k`, then `j = 1`. -/
  eq_one_of_mul_eq_right : ∀ {j k : Λ}, j * k = k → j = 1

section StrictCommMonoid

variable {Λ : Type*} [CommMonoid Λ] [IsStrictCommMonoid Λ]

@[simp]
theorem mul_eq_one_iff_of_isStrictCommMonoid {j k : Λ} :
    j * k = 1 ↔ j = 1 ∧ k = 1 :=
  ⟨fun h ↦ ⟨IsStrictCommMonoid.eq_one_of_mul_eq_one h,
    IsStrictCommMonoid.eq_one_of_mul_eq_one (mul_comm j k ▸ h)⟩,
   by rintro ⟨rfl, rfl⟩; exact mul_one 1⟩

@[simp]
theorem mul_eq_right_iff_of_isStrictCommMonoid {j k : Λ} :
    j * k = k ↔ j = 1 :=
  ⟨IsStrictCommMonoid.eq_one_of_mul_eq_right, fun h ↦ h ▸ one_mul k⟩

@[simp]
theorem mul_eq_left_iff_of_isStrictCommMonoid {j k : Λ} :
    j * k = j ↔ k = 1 := by
  rw [mul_comm, mul_eq_right_iff_of_isStrictCommMonoid]

end StrictCommMonoid

/-- Every cancellative commutative monoid with trivial unit group is a strict commutative monoid. -/
scoped instance (priority := 100) IsStrictCommMonoid.of_cancelCommMonoid_subsingleton_units
    {Λ : Type*} [CancelCommMonoid Λ] [Subsingleton Λˣ] : IsStrictCommMonoid Λ where
  eq_one_of_mul_eq_one {j k} h := by
    let u : Λˣ := ⟨j, k, h, mul_comm j k ▸ h⟩
    exact congrArg Units.val (Subsingleton.elim u 1)
  eq_one_of_mul_eq_right {_ k} h := mul_right_cancel (h.trans (one_mul k).symm)

/-- The additive monoid of natural numbers, viewed multiplicatively, is a strict commutative
monoid. -/
scoped instance instIsStrictCommMonoidMultiplicativeNat :
    IsStrictCommMonoid (Multiplicative ℕ) where
  eq_one_of_mul_eq_one {j k} h := Multiplicative.toAdd.injective <| by
    have h' : j.toAdd + k.toAdd = 0 := by simpa using congrArg Multiplicative.toAdd h
    exact (Nat.add_eq_zero_iff.mp h').1
  eq_one_of_mul_eq_right {j k} h := Multiplicative.toAdd.injective <| by
    have h' : j.toAdd + k.toAdd = k.toAdd := by simpa using congrArg Multiplicative.toAdd h
    simpa using h'

/-- The multiplicative monoid `ℕ+` of positive natural numbers is a strict commutative monoid. -/
scoped instance instIsStrictCommMonoidPNat : IsStrictCommMonoid ℕ+ where
  eq_one_of_mul_eq_one {_ _} h :=
    Subtype.ext (Nat.eq_one_of_mul_eq_one_right (congrArg Subtype.val h))
  eq_one_of_mul_eq_right {_ k} h := mul_right_cancel (h.trans (one_mul k).symm)

/-- The trivial one-element monoid `PUnit` is a strict commutative monoid. -/
scoped instance instIsStrictCommMonoidPUnit : IsStrictCommMonoid PUnit where
  eq_one_of_mul_eq_one _ := Subsingleton.elim _ _
  eq_one_of_mul_eq_right _ := Subsingleton.elim _ _

/-! ### Forward operator monoids -/

section NormedSpace

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]

/-- A collection `F` of bounded linear operators on `H` is a *forward operator monoid* if it is
the range of an injective monoid homomorphism from a countable strict commutative monoid into
`H →L[ℂ] H`. -/
def IsForwardOperatorMonoid (F : Set (H →L[ℂ] H)) : Prop :=
  ∃ (Λ : Type) (_ : CommMonoid Λ) (_ : Countable Λ) (_ : IsStrictCommMonoid Λ)
    (ρ : Λ →* (H →L[ℂ] H)), Function.Injective ρ ∧ Set.range ρ = F

/-- Explicit existential definition of `ContinuousLinearMap.IsForwardOperatorMonoid`. -/
theorem isForwardOperatorMonoid_def (F : Set (H →L[ℂ] H)) :
    IsForwardOperatorMonoid F =
      ∃ (Λ : Type) (_ : CommMonoid Λ) (_ : Countable Λ) (_ : IsStrictCommMonoid Λ)
        (ρ : Λ →* (H →L[ℂ] H)), Function.Injective ρ ∧ Set.range ρ = F :=
  (rfl)

/-- Intrinsic algebraic and countability characterization of forward operator monoids. -/
theorem isForwardOperatorMonoid_iff {F : Set (H →L[ℂ] H)} :
    IsForwardOperatorMonoid F ↔
      F.Countable ∧
      (1 : H →L[ℂ] H) ∈ F ∧
      (∀ {S T : H →L[ℂ] H}, S ∈ F → T ∈ F → S * T ∈ F) ∧
      (∀ {S T : H →L[ℂ] H}, S ∈ F → T ∈ F → S * T = T * S) ∧
      (∀ {S T : H →L[ℂ] H}, S ∈ F → T ∈ F → S * T = 1 → S = 1) ∧
      (∀ {S T : H →L[ℂ] H}, S ∈ F → T ∈ F → S * T = T → S = 1) := by
  constructor
  · rintro ⟨Λ, _, _, _, ρ, hρ, rfl⟩
    refine ⟨Set.countable_range ρ, ⟨1, map_one ρ⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ ⟨j, rfl⟩ ⟨k, rfl⟩
      exact ⟨j * k, map_mul ρ j k⟩
    · rintro _ _ ⟨j, rfl⟩ ⟨k, rfl⟩
      rw [← map_mul, mul_comm, map_mul]
    · rintro _ _ ⟨j, rfl⟩ ⟨k, rfl⟩ h1
      have hjk : j * k = 1 := hρ (by rw [map_mul, h1, map_one])
      rw [IsStrictCommMonoid.eq_one_of_mul_eq_one hjk, map_one]
    · rintro _ _ ⟨j, rfl⟩ ⟨k, rfl⟩ h1
      have hjk : j * k = k := hρ (by rw [map_mul, h1])
      rw [IsStrictCommMonoid.eq_one_of_mul_eq_right hjk, map_one]
  · rintro ⟨hcnt, h1, hmul, hcomm, heq1, heqr⟩
    have hcnt_sub : Countable ↥F := hcnt.to_subtype
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat ↥F
    let e : ↥F ≃ ↥(Set.range f) := Equiv.ofInjective f hf
    let val : ↥(Set.range f) → H →L[ℂ] H := fun a ↦ (e.symm a).1
    have hval_inj : Function.Injective val := Subtype.val_injective.comp e.symm.injective
    let oneΛ : ↥(Set.range f) := e ⟨1, h1⟩
    let mulΛ : ↥(Set.range f) → ↥(Set.range f) → ↥(Set.range f) :=
      fun a b ↦ e ⟨val a * val b, hmul (e.symm a).2 (e.symm b).2⟩
    have hval_one : val oneΛ = 1 := by simp [val, oneΛ]
    have hval_mul (a b : ↥(Set.range f)) : val (mulΛ a b) = val a * val b := by simp [val, mulΛ]
    let instComm : CommMonoid ↥(Set.range f) :=
      { one := oneΛ
        mul := mulΛ
        one_mul := fun a ↦ hval_inj (by
          change val (mulΛ oneΛ a) = val a
          rw [hval_mul, hval_one, one_mul])
        mul_one := fun a ↦ hval_inj (by
          change val (mulΛ a oneΛ) = val a
          rw [hval_mul, hval_one, mul_one])
        mul_assoc := fun a b c ↦ hval_inj (by
          change val (mulΛ (mulΛ a b) c) = val (mulΛ a (mulΛ b c))
          rw [hval_mul, hval_mul, hval_mul, hval_mul, mul_assoc])
        mul_comm := fun a b ↦ hval_inj (by
          change val (mulΛ a b) = val (mulΛ b a)
          rw [hval_mul, hval_mul]
          exact hcomm (e.symm a).2 (e.symm b).2) }
    let instStrict : @IsStrictCommMonoid ↥(Set.range f) instComm :=
      @IsStrictCommMonoid.mk ↥(Set.range f) instComm
        (fun {j k} hjk ↦ hval_inj <| by
          change val j = val oneΛ
          rw [hval_one]
          exact heq1 (e.symm j).2 (e.symm k).2 (by
            have h' : val (mulΛ j k) = val oneΛ := congrArg val hjk
            rwa [hval_mul, hval_one] at h'))
        (fun {j k} hjk ↦ hval_inj <| by
          change val j = val oneΛ
          rw [hval_one]
          exact heqr (e.symm j).2 (e.symm k).2 (by
            have h' : val (mulΛ j k) = val k := congrArg val hjk
            rwa [hval_mul] at h'))
    let ρ : @MonoidHom ↥(Set.range f) (H →L[ℂ] H) instComm.toMulOne _ :=
      @MonoidHom.mk ↥(Set.range f) (H →L[ℂ] H) instComm.toMulOne _
        (@OneHom.mk ↥(Set.range f) (H →L[ℂ] H) instComm.toOne _ val hval_one) hval_mul
    refine ⟨↥(Set.range f), instComm, inferInstance, instStrict, ρ, hval_inj, ?_⟩
    ext T
    constructor
    · rintro ⟨a, rfl⟩
      exact (e.symm a).2
    · intro hT
      exact ⟨e ⟨T, hT⟩, by change val (e ⟨T, hT⟩) = T; simp [val]⟩

/-- Every forward operator monoid is countable. -/
theorem IsForwardOperatorMonoid.countable {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) : F.Countable :=
  (isForwardOperatorMonoid_iff.mp hF).1

/-- Every forward operator monoid contains the identity operator `1`. -/
theorem IsForwardOperatorMonoid.one_mem {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) : (1 : H →L[ℂ] H) ∈ F :=
  (isForwardOperatorMonoid_iff.mp hF).2.1

/-- Forward operator monoids are closed under operator composition. -/
theorem IsForwardOperatorMonoid.mul_mem {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {S T : H →L[ℂ] H} (hS : S ∈ F) (hT : T ∈ F) :
    S * T ∈ F :=
  (isForwardOperatorMonoid_iff.mp hF).2.2.1 hS hT

/-- Forward operator monoids are closed under natural-number powers. -/
theorem IsForwardOperatorMonoid.pow_mem {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {T : H →L[ℂ] H} (hT : T ∈ F) :
    ∀ n : ℕ, T ^ n ∈ F
  | 0 => by simpa using hF.one_mem
  | n + 1 => by rw [pow_succ]; exact hF.mul_mem (hF.pow_mem hT n) hT

/-- Elements of a forward operator monoid commute with one another. -/
theorem IsForwardOperatorMonoid.mul_comm {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {S T : H →L[ℂ] H} (hS : S ∈ F) (hT : T ∈ F) :
    S * T = T * S :=
  (isForwardOperatorMonoid_iff.mp hF).2.2.2.1 hS hT

/-- First forward property: a product of two operators in a forward operator monoid equals `1` if
and only if both operators equal `1`. -/
theorem IsForwardOperatorMonoid.mul_eq_one_iff {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {S T : H →L[ℂ] H} (hS : S ∈ F) (hT : T ∈ F) :
    S * T = 1 ↔ S = 1 ∧ T = 1 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; exact mul_one 1⟩
  have hS1 : S = 1 := (isForwardOperatorMonoid_iff.mp hF).2.2.2.2.1 hS hT h
  refine ⟨hS1, ?_⟩
  rwa [hS1, one_mul] at h

/-- Second forward property: left multiplication by `S ∈ F` fixes `T ∈ F` if and only if `S = 1`. -/
theorem IsForwardOperatorMonoid.mul_eq_right_iff {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {S T : H →L[ℂ] H} (hS : S ∈ F) (hT : T ∈ F) :
    S * T = T ↔ S = 1 :=
  ⟨(isForwardOperatorMonoid_iff.mp hF).2.2.2.2.2 hS hT, fun h ↦ h ▸ one_mul T⟩

/-- Right multiplication by `T ∈ F` fixes `S ∈ F` if and only if `T = 1`. -/
theorem IsForwardOperatorMonoid.mul_eq_left_iff {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {S T : H →L[ℂ] H} (hS : S ∈ F) (hT : T ∈ F) :
    S * T = S ↔ T = 1 := by
  rw [hF.mul_comm hS hT, hF.mul_eq_right_iff hT hS]

/-- Every non-identity element `T` of a forward operator monoid has pairwise distinct powers
`T ^ n` (`n : ℕ`), i.e. is neither nilpotent nor periodic. -/
theorem IsForwardOperatorMonoid.pow_injective_of_ne_one {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {T : H →L[ℂ] H} (hT : T ∈ F) (hne : T ≠ 1) :
    Function.Injective (fun n : ℕ ↦ T ^ n) := by
  have key : ∀ {m n : ℕ}, m ≤ n → T ^ m = T ^ n → m = n := by
    intro m n hmn hpow
    have hmul : T ^ (n - m) * T ^ m = T ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn, hpow]
    have h1 : T ^ (n - m) = 1 :=
      (hF.mul_eq_right_iff (hF.pow_mem hT (n - m)) (hF.pow_mem hT m)).mp hmul
    rcases Nat.eq_zero_or_pos (n - m) with h0 | hpos
    · omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk, pow_succ'] at h1
      exact absurd ((hF.mul_eq_one_iff hT (hF.pow_mem hT k)).mp h1).1 hne
  intro m n hpow
  rcases le_total m n with hmn | hnm
  · exact key hmn hpow
  · exact (key hnm hpow.symm).symm

/-- Every forward operator monoid containing a non-identity operator is countably infinite. -/
theorem IsForwardOperatorMonoid.infinite_of_exists_ne_one {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) (hnt : ∃ T ∈ F, T ≠ 1) : F.Infinite := by
  obtain ⟨T, hT, hne⟩ := hnt
  exact (Set.infinite_range_of_injective (hF.pow_injective_of_ne_one hT hne)).mono <| by
    rintro _ ⟨n, rfl⟩
    exact hF.pow_mem hT n

/-- No finite nonempty subset of a forward operator monoid is closed under composition except the
trivial singleton `{1}`. -/
theorem IsForwardOperatorMonoid.eq_singleton_one_of_finite_mulClosed {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {S : Set (H →L[ℂ] H)} (hSF : S ⊆ F) (hfin : S.Finite)
    (hne : S.Nonempty) (hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) : S = {1} := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun A hA ↦ ?_⟩
  by_contra hAne
  have hpow : ∀ n : ℕ, A ^ (n + 1) ∈ S :=
    Nat.rec (by simpa using hA) fun n ih ↦ by
      rw [pow_succ']
      exact hmul A hA (A ^ (n + 1)) ih
  have hinj : Function.Injective (fun n : ℕ ↦ A ^ (n + 1)) :=
    (hF.pow_injective_of_ne_one (hSF hA) hAne).comp Nat.succ_injective
  exact (Set.infinite_range_of_injective hinj)
    (hfin.subset <| by rintro _ ⟨n, rfl⟩; exact hpow n)

/-- The monoid of natural-number iterates `{T ^ j : j ∈ ℕ}` of a bounded linear operator `T`. -/
def iterateSet (T : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  Set.range (fun j : ℕ ↦ T ^ j)

/-- Explicit range formula for `ContinuousLinearMap.iterateSet`. -/
theorem iterateSet_def (T : H →L[ℂ] H) :
    iterateSet T = Set.range (fun j : ℕ ↦ T ^ j) :=
  (rfl)

@[simp, grind =]
theorem mem_iterateSet_iff {T S : H →L[ℂ] H} :
    S ∈ iterateSet T ↔ ∃ j : ℕ, T ^ j = S :=
  Iff.rfl

/-- If the powers `j ↦ T ^ j` of `T` are pairwise distinct, then `iterateSet T` is a forward
operator monoid indexed by `Multiplicative ℕ`. -/
theorem isForwardOperatorMonoid_iterateSet_of_injective {T : H →L[ℂ] H}
    (hinj : Function.Injective (fun j : ℕ ↦ T ^ j)) :
    IsForwardOperatorMonoid (iterateSet T) := by
  let ρ : Multiplicative ℕ →* (H →L[ℂ] H) :=
    { toFun := fun j ↦ T ^ j.toAdd
      map_one' := pow_zero T
      map_mul' := fun j k ↦ pow_add T j.toAdd k.toAdd }
  refine ⟨Multiplicative ℕ, inferInstance, Multiplicative.toAdd.injective.countable,
    inferInstance, ρ, hinj.comp Multiplicative.toAdd.injective, ?_⟩
  ext S
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.toAdd, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨Multiplicative.ofAdd n, rfl⟩

/-- The iterate set `{T ^ j : j ∈ ℕ}` of `T` is a forward operator monoid if and only if either
`T = 1` (yielding the trivial singleton monoid `{1}`) or all powers `T ^ j` are distinct. -/
theorem isForwardOperatorMonoid_iterateSet_iff {T : H →L[ℂ] H} :
    IsForwardOperatorMonoid (iterateSet T) ↔
      T = 1 ∨ Function.Injective (fun j : ℕ ↦ T ^ j) := by
  constructor
  · intro hF
    by_cases hT : T = 1
    · exact Or.inl hT
    · exact Or.inr (hF.pow_injective_of_ne_one ⟨1, pow_one T⟩ hT)
  · rintro (rfl | hinj)
    · let ρ : PUnit →* (H →L[ℂ] H) := 1
      refine ⟨PUnit, inferInstance, inferInstance, inferInstance, ρ,
        fun _ _ _ ↦ Subsingleton.elim _ _, ?_⟩
      ext S
      constructor
      · rintro ⟨_, rfl⟩
        exact ⟨0, pow_zero 1⟩
      · rintro ⟨n, rfl⟩
        exact ⟨PUnit.unit, (one_pow n).symm⟩
    · exact isForwardOperatorMonoid_iterateSet_of_injective hinj

/-- For a non-identity operator `T ≠ 1`, `iterateSet T` is a forward operator monoid if and only if
the power map `j ↦ T ^ j` is injective. -/
theorem isForwardOperatorMonoid_iterateSet_of_ne_one_iff {T : H →L[ℂ] H} (hT : T ≠ 1) :
    IsForwardOperatorMonoid (iterateSet T) ↔ Function.Injective (fun j : ℕ ↦ T ^ j) := by
  rw [isForwardOperatorMonoid_iterateSet_iff, or_iff_right hT]

/-- Any injective multiplicative family `T : ℕ+ → (H →L[ℂ] H)` with `T 1 = 1` has range a forward
operator monoid. -/
theorem isForwardOperatorMonoid_range_pnat {T : ℕ+ → H →L[ℂ] H}
    (h1 : T 1 = 1) (hmul : ∀ j k, T (j * k) = T j * T k) (hinj : Function.Injective T) :
    IsForwardOperatorMonoid (Set.range T) :=
  ⟨ℕ+, inferInstance, inferInstance, inferInstance, ⟨⟨T, h1⟩, hmul⟩, hinj, rfl⟩

end NormedSpace

/-! ### Invariant subspaces and cyclic, inner, and aleph vectors -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed subspace $[h]_F = \mathrm{cl}(\mathrm{span}\{T h : T \in F\})$ generated by the
`F`-orbit of `h`. -/
def invariantSubspace (F : Set (H →L[ℂ] H)) (h : H) : Submodule ℂ H :=
  (Submodule.span ℂ ((fun T : H →L[ℂ] H ↦ T h) '' F)).topologicalClosure

/-- Explicit formula for `invariantSubspace`. -/
theorem invariantSubspace_def (F : Set (H →L[ℂ] H)) (h : H) :
    invariantSubspace F h =
      (Submodule.span ℂ ((fun T : H →L[ℂ] H ↦ T h) '' F)).topologicalClosure :=
  (rfl)

/-- The closed subspace $\mathrm{cl}(\mathrm{span}\{T h : T \in F \setminus \{1\}\})$ generated by
the non-identity `F`-orbit of `h`. -/
def nonIdOrbitSubspace (F : Set (H →L[ℂ] H)) (h : H) : Submodule ℂ H :=
  (Submodule.span ℂ ((fun T : H →L[ℂ] H ↦ T h) '' (F \ {1}))).topologicalClosure

/-- Explicit formula for `nonIdOrbitSubspace`. -/
theorem nonIdOrbitSubspace_def (F : Set (H →L[ℂ] H)) (h : H) :
    nonIdOrbitSubspace F h =
      (Submodule.span ℂ ((fun T : H →L[ℂ] H ↦ T h) '' (F \ {1}))).topologicalClosure :=
  (rfl)

/-- A vector `h` is *cyclic* for `F` if `h ≠ 0` and its closed `F`-orbit span equals `⊤`. -/
def IsCyclicFor (F : Set (H →L[ℂ] H)) (h : H) : Prop := h ≠ 0 ∧ invariantSubspace F h = ⊤

/-- Explicit propositional formula for `IsCyclicFor`. -/
theorem isCyclicFor_def (F : Set (H →L[ℂ] H)) (h : H) :
    IsCyclicFor F h = (h ≠ 0 ∧ invariantSubspace F h = ⊤) := (rfl)

@[simp, grind =] theorem isCyclicFor_iff {F : Set (H →L[ℂ] H)} {h : H} :
    IsCyclicFor F h ↔ h ≠ 0 ∧ invariantSubspace F h = ⊤ := Iff.rfl

/-- Every cyclic vector for `F` is nonzero. -/
theorem IsCyclicFor.ne_zero {F : Set (H →L[ℂ] H)} {h : H} (hh : IsCyclicFor F h) : h ≠ 0 := hh.1

/-- The `F`-invariant subspace generated by a cyclic vector is the whole space. -/
theorem IsCyclicFor.invariantSubspace_eq_top {F : Set (H →L[ℂ] H)} {h : H}
    (hh : IsCyclicFor F h) : invariantSubspace F h = ⊤ := hh.2

/-- A vector `h` is *inner* for `F` if `h ≠ 0` and `⟪T h, h⟫_ℂ = 0` for every non-identity
operator `T ∈ F`. -/
def IsInnerFor (F : Set (H →L[ℂ] H)) (h : H) : Prop :=
  h ≠ 0 ∧ ∀ T ∈ F, T ≠ 1 → ⟪T h, h⟫_ℂ = 0

/-- Explicit propositional formula for `IsInnerFor`. -/
theorem isInnerFor_def (F : Set (H →L[ℂ] H)) (h : H) :
    IsInnerFor F h = (h ≠ 0 ∧ ∀ T ∈ F, T ≠ 1 → ⟪T h, h⟫_ℂ = 0) := (rfl)

@[simp, grind =] theorem isInnerFor_iff {F : Set (H →L[ℂ] H)} {h : H} :
    IsInnerFor F h ↔ h ≠ 0 ∧ ∀ T ∈ F, T ≠ 1 → ⟪T h, h⟫_ℂ = 0 := Iff.rfl

/-- Every inner vector for `F` is nonzero. -/
theorem IsInnerFor.ne_zero {F : Set (H →L[ℂ] H)} {h : H} (hh : IsInnerFor F h) : h ≠ 0 := hh.1

/-- Left-slot orthogonality of an inner vector against its non-identity `F`-translates. -/
theorem IsInnerFor.inner_left_eq_zero {F : Set (H →L[ℂ] H)} {h : H} (hh : IsInnerFor F h)
    {T : H →L[ℂ] H} (hT : T ∈ F) (hT1 : T ≠ 1) : ⟪T h, h⟫_ℂ = 0 := hh.2 T hT hT1

/-- Right-slot orthogonality of an inner vector against its non-identity `F`-translates. -/
theorem IsInnerFor.inner_right_eq_zero {F : Set (H →L[ℂ] H)} {h : H} (hh : IsInnerFor F h)
    {T : H →L[ℂ] H} (hT : T ∈ F) (hT1 : T ≠ 1) : ⟪h, T h⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp (hh.2 T hT hT1)

/-- Reformulation of `IsInnerFor` with the inner product in the right slot. -/
theorem isInnerFor_iff_inner_right {F : Set (H →L[ℂ] H)} {h : H} :
    IsInnerFor F h ↔ h ≠ 0 ∧ ∀ T ∈ F, T ≠ 1 → ⟪h, T h⟫_ℂ = 0 := by
  simp_rw [isInnerFor_iff, inner_eq_zero_symm]

/-- A vector `h` is an *aleph vector* for `F` if it is both cyclic and inner for `F`. -/
def IsAlephFor (F : Set (H →L[ℂ] H)) (h : H) : Prop := IsCyclicFor F h ∧ IsInnerFor F h

/-- Explicit propositional formula for `IsAlephFor`. -/
theorem isAlephFor_def (F : Set (H →L[ℂ] H)) (h : H) :
    IsAlephFor F h = (IsCyclicFor F h ∧ IsInnerFor F h) := (rfl)

@[simp, grind =] theorem isAlephFor_iff {F : Set (H →L[ℂ] H)} {h : H} :
    IsAlephFor F h ↔ IsCyclicFor F h ∧ IsInnerFor F h := Iff.rfl

/-- Every aleph vector for `F` is cyclic for `F`. -/
theorem IsAlephFor.isCyclicFor {F : Set (H →L[ℂ] H)} {h : H} (hh : IsAlephFor F h) :
    IsCyclicFor F h := hh.1

/-- Every aleph vector for `F` is inner for `F`. -/
theorem IsAlephFor.isInnerFor {F : Set (H →L[ℂ] H)} {h : H} (hh : IsAlephFor F h) :
    IsInnerFor F h := hh.2

/-- Every aleph vector for `F` is nonzero. -/
theorem IsAlephFor.ne_zero {F : Set (H →L[ℂ] H)} {h : H} (hh : IsAlephFor F h) : h ≠ 0 := hh.1.1

/-- `invariantSubspace F h` is always a closed subspace of `H`. -/
theorem isClosed_invariantSubspace (F : Set (H →L[ℂ] H)) (h : H) :
    IsClosed (invariantSubspace F h : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- `nonIdOrbitSubspace F h` is always a closed subspace of `H`. -/
theorem isClosed_nonIdOrbitSubspace (F : Set (H →L[ℂ] H)) (h : H) :
    IsClosed (nonIdOrbitSubspace F h : Set H) :=
  Submodule.isClosed_topologicalClosure _

@[simp]
theorem invariantSubspace_zero (F : Set (H →L[ℂ] H)) :
    invariantSubspace F (0 : H) = ⊥ := by
  have hbot : IsClosed ((⊥ : Submodule ℂ H) : Set H) := by simp
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ hbot) bot_le
  rw [Submodule.span_le]
  rintro _ ⟨T, -, rfl⟩
  simp

@[simp]
theorem nonIdOrbitSubspace_zero (F : Set (H →L[ℂ] H)) :
    nonIdOrbitSubspace F (0 : H) = ⊥ := by
  have hbot : IsClosed ((⊥ : Submodule ℂ H) : Set H) := by simp
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ hbot) bot_le
  rw [Submodule.span_le]
  rintro _ ⟨T, -, rfl⟩
  simp

/-- On a nontrivial space, `h` is cyclic for `F` if and only if `invariantSubspace F h = ⊤`. -/
theorem isCyclicFor_iff_invariantSubspace_eq_top [Nontrivial H]
    {F : Set (H →L[ℂ] H)} {h : H} :
    IsCyclicFor F h ↔ invariantSubspace F h = ⊤ := by
  refine ⟨And.right, fun htop ↦ ⟨?_, htop⟩⟩
  rintro rfl
  rw [invariantSubspace_zero] at htop
  exact bot_ne_top htop

/-- Every orbit vector `T h` (`T ∈ F`) lies in `invariantSubspace F h`. -/
theorem mem_invariantSubspace_apply {F : Set (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hT : T ∈ F) (h : H) : T h ∈ invariantSubspace F h :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨T, hT, rfl⟩)

/-- If `1 ∈ F`, then `h` belongs to `invariantSubspace F h`. -/
theorem mem_invariantSubspace_self {F : Set (H →L[ℂ] H)}
    (h1 : (1 : H →L[ℂ] H) ∈ F) (h : H) : h ∈ invariantSubspace F h := by
  simpa using mem_invariantSubspace_apply h1 h

/-- Every non-identity orbit vector `T h` (`T ∈ F`, `T ≠ 1`) lies in `nonIdOrbitSubspace F h`. -/
theorem mem_nonIdOrbitSubspace_apply {F : Set (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hT : T ∈ F) (hT1 : T ≠ 1) (h : H) : T h ∈ nonIdOrbitSubspace F h :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨T, ⟨hT, hT1⟩, rfl⟩)

/-- For a forward operator monoid `F`, `invariantSubspace F h` is invariant under every `T ∈ F`. -/
theorem IsForwardOperatorMonoid.map_mem_invariantSubspace {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {T : H →L[ℂ] H} (hT : T ∈ F) {h u : H}
    (hu : u ∈ invariantSubspace F h) : T u ∈ invariantSubspace F h := by
  have hle : invariantSubspace F h ≤ (invariantSubspace F h).comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_
      ((isClosed_invariantSubspace F h).preimage T.continuous)
    rw [Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    change (T * S) h ∈ invariantSubspace F h
    exact mem_invariantSubspace_apply (hF.mul_mem hT hS) h
  exact hle hu

/-- For a forward operator monoid `F`, `nonIdOrbitSubspace F h` is invariant under every `T ∈ F`. -/
theorem IsForwardOperatorMonoid.map_mem_nonIdOrbitSubspace {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {T : H →L[ℂ] H} (hT : T ∈ F) {h u : H}
    (hu : u ∈ nonIdOrbitSubspace F h) : T u ∈ nonIdOrbitSubspace F h := by
  have hle : nonIdOrbitSubspace F h ≤ (nonIdOrbitSubspace F h).comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_
      ((isClosed_nonIdOrbitSubspace F h).preimage T.continuous)
    rw [Submodule.span_le]
    rintro _ ⟨S, ⟨hS, hS1⟩, rfl⟩
    change (T * S) h ∈ nonIdOrbitSubspace F h
    refine mem_nonIdOrbitSubspace_apply (hF.mul_mem hT hS) (fun h1 ↦ ?_) h
    exact hS1 ((hF.mul_eq_one_iff hT hS).mp h1).2
  exact hle hu

/-- `invariantSubspace F h` is contained in every closed `F`-invariant subspace containing `h`. -/
theorem invariantSubspace_minimal {F : Set (H →L[ℂ] H)} {h : H} {M : Submodule ℂ H}
    (hh : h ∈ M) (hclosed : IsClosed (M : Set H))
    (hinv : ∀ T ∈ F, ∀ u ∈ M, T u ∈ M) : invariantSubspace F h ≤ M := by
  refine Submodule.topologicalClosure_minimal _ ?_ hclosed
  rw [Submodule.span_le]
  rintro _ ⟨T, hT, rfl⟩
  exact hinv T hT h hh

/-- Monotonicity of invariant subspaces: for a forward operator monoid `F`, if
`σ ∈ invariantSubspace F h`, then `invariantSubspace F σ ≤ invariantSubspace F h`. -/
theorem invariantSubspace_le_of_mem {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {h σ : H} (hσ : σ ∈ invariantSubspace F h) :
    invariantSubspace F σ ≤ invariantSubspace F h :=
  invariantSubspace_minimal hσ (isClosed_invariantSubspace F h)
    fun _ hT _ hu ↦ hF.map_mem_invariantSubspace hT hu

/-! ### Aleph orthogonality and uniqueness -/

/-- An aleph vector `u` for a forward operator monoid `F` is orthogonal to `T h` for every
`h : H` and every non-identity `T ∈ F`. -/
theorem IsForwardOperatorMonoid.inner_apply_eq_zero_of_isAlephFor {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {u : H} (hu : IsAlephFor F u) (h : H)
    {T : H →L[ℂ] H} (hT : T ∈ F) (hT1 : T ≠ 1) : ⟪u, T h⟫_ℂ = 0 := by
  let φ : H →L[ℂ] ℂ := (innerSL ℂ u).comp T
  have hle : invariantSubspace F u ≤ φ.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ φ.isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    change ⟪u, (T * S) u⟫_ℂ = 0
    refine hu.2.inner_right_eq_zero (hF.mul_mem hT hS) fun h1 ↦ ?_
    exact hT1 ((hF.mul_eq_one_iff hT hS).mp h1).1
  have hh : h ∈ φ.ker := by
    rw [hu.1.2] at hle
    exact hle trivial
  exact hh

/-- Left-slot form of orthogonality of an aleph vector `u` against `T h` for `T ∈ F \ {1}`. -/
theorem IsForwardOperatorMonoid.inner_apply_left_eq_zero_of_isAlephFor {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {u : H} (hu : IsAlephFor F u) (h : H)
    {T : H →L[ℂ] H} (hT : T ∈ F) (hT1 : T ≠ 1) : ⟪T h, u⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp (hF.inner_apply_eq_zero_of_isAlephFor hu h hT hT1)

/-- Every aleph vector `u` for a forward operator monoid `F` is orthogonal to the closed
non-identity orbit subspace `nonIdOrbitSubspace F h` of every vector `h : H`. -/
theorem IsForwardOperatorMonoid.mem_orthogonal_nonIdOrbitSubspace_of_isAlephFor
    {F : Set (H →L[ℂ] H)} (hF : IsForwardOperatorMonoid F) {u : H} (hu : IsAlephFor F u)
    (h : H) : u ∈ (nonIdOrbitSubspace F h)ᗮ := by
  let ψ : H →L[ℂ] ℂ := innerSL ℂ u
  have hle : nonIdOrbitSubspace F h ≤ ψ.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ ψ.isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨T, ⟨hT, hT1⟩, rfl⟩
    exact hF.inner_apply_eq_zero_of_isAlephFor hu h hT hT1
  exact (Submodule.mem_orthogonal _ u).mpr fun w hw ↦ inner_eq_zero_symm.mp (hle hw)

/-- Explicit projection formula showing that any two aleph vectors `u` and `μ` for a forward
operator monoid `F` satisfy `u = (⟪μ, u⟫_ℂ / ‖μ‖ ^ 2) • μ`. -/
theorem IsForwardOperatorMonoid.eq_smul_of_isAlephFor {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {u μ : H} (hu : IsAlephFor F u) (hμ : IsAlephFor F μ) :
    u = (⟪μ, u⟫_ℂ / (‖μ‖ ^ 2 : ℂ)) • μ := by
  set c : ℂ := ⟪μ, u⟫_ℂ / (‖μ‖ ^ 2 : ℂ)
  let φ : H →L[ℂ] ℂ := innerSL ℂ (u - c • μ)
  have hle : invariantSubspace F μ ≤ φ.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ φ.isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨T, hT, rfl⟩
    change ⟪u - c • μ, T μ⟫_ℂ = 0
    by_cases hT1 : T = 1
    · subst hT1
      rw [one_apply_eq_self]
      apply inner_eq_zero_symm.mp
      have hnorm : ((‖μ‖ : ℂ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hμ.ne_zero))
      have hself : ⟪μ, μ⟫_ℂ = (‖μ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K μ
      rw [inner_sub_right, inner_smul_right, hself]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hnorm, sub_self]
    · rw [inner_sub_left, inner_smul_left,
        hF.inner_apply_eq_zero_of_isAlephFor hu μ hT hT1,
        hμ.2.inner_right_eq_zero hT hT1, mul_zero, sub_zero]
  have h0 : u - c • μ ∈ φ.ker := by
    rw [hμ.1.2] at hle
    exact hle trivial
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Aleph vectors for a forward operator monoid are unique up to a nonzero complex scalar. -/
theorem IsForwardOperatorMonoid.exists_ne_zero_smul_eq_of_isAlephFor {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {u μ : H} (hu : IsAlephFor F u) (hμ : IsAlephFor F μ) :
    ∃ c : ℂ, c ≠ 0 ∧ u = c • μ := by
  refine ⟨⟪μ, u⟫_ℂ / (‖μ‖ ^ 2 : ℂ), ?_, hF.eq_smul_of_isAlephFor hu hμ⟩
  intro hc
  have hu0 := hF.eq_smul_of_isAlephFor hu hμ
  rw [hc, zero_smul] at hu0
  exact hu.ne_zero hu0

/-! ### Scalar multiples of the identity without cyclic or inner vectors -/

/-- If `α ≠ 0` is not a root of unity on a nontrivial space `H`, then the iterates of `α • 1`
form a forward operator monoid. -/
theorem isForwardOperatorMonoid_iterateSet_smul_id [Nontrivial H]
    {α : ℂ} (hα0 : α ≠ 0) (hα_pow : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) :
    IsForwardOperatorMonoid (iterateSet (α • (1 : H →L[ℂ] H))) := by
  refine isForwardOperatorMonoid_iterateSet_of_injective ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have key : ∀ {j k : ℕ}, j ≤ k →
      (α • (1 : H →L[ℂ] H)) ^ j = (α • (1 : H →L[ℂ] H)) ^ k → j = k := by
    intro j k hjk hpow
    have hv_eq : (α ^ j) • v = (α ^ k) • v := by
      have h' := DFunLike.congr_fun hpow v
      simpa [smul_pow] using h'
    have hα_eq : α ^ j = α ^ k :=
      sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hv_eq, sub_self])).resolve_right hv)
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · have hmul : α ^ j * 1 = α ^ j * α ^ (k - j) := by
        rw [mul_one, ← pow_add, Nat.add_sub_of_le hjk, hα_eq]
      exact absurd (mul_left_cancel₀ (pow_ne_zero j hα0) hmul).symm
        (hα_pow (k - j) (Nat.sub_pos_of_lt hlt))
  intro j k hpow
  rcases le_total j k with hjk | hkj
  · exact key hjk hpow
  · exact (key hkj hpow.symm).symm

/-- For every scalar `α : ℂ` and vector `h : H`, the invariant subspace generated by `h` under
the iterates of `α • 1` is the one-dimensional span `ℂ ∙ h`. -/
theorem invariantSubspace_iterateSet_smul_id (α : ℂ) (h : H) :
    invariantSubspace (iterateSet (α • (1 : H →L[ℂ] H))) h = ℂ ∙ h := by
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ ?_
      (Submodule.isClosed_of_finiteDimensional (ℂ ∙ h))
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    dsimp only
    rw [smul_pow, one_pow, smul_apply, one_apply_eq_self]
    exact Submodule.smul_mem _ (α ^ j) (Submodule.mem_span_singleton_self h)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact mem_invariantSubspace_self (mem_iterateSet_iff.mpr ⟨0, pow_zero _⟩) h

/-- If `α ≠ 0` is not a root of unity, then `iterateSet (α • 1)` admits no inner vectors. -/
theorem not_isInnerFor_iterateSet_smul_id
    {α : ℂ} (hα0 : α ≠ 0) (hα_pow : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) (h : H) :
    ¬ IsInnerFor (iterateSet (α • (1 : H →L[ℂ] H))) h := by
  rintro ⟨hh0, hinner⟩
  have hne1 : α • (1 : H →L[ℂ] H) ≠ 1 := by
    intro heq
    have hv : α • h = h := by simpa using DFunLike.congr_fun heq h
    have hα1 : α = 1 := sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, one_smul, hv, sub_self])).resolve_right hh0)
    exact hα_pow 1 zero_lt_one (by rw [pow_one, hα1])
  have horth := hinner (α • (1 : H →L[ℂ] H)) ⟨1, pow_one _⟩ hne1
  rw [smul_apply, one_apply_eq_self, inner_smul_left, mul_eq_zero, map_eq_zero,
    inner_self_eq_zero] at horth
  exact horth.elim hα0 hh0

/-- On an infinite-dimensional complex inner product space, `iterateSet (α • 1)` admits no cyclic
vectors. -/
theorem not_isCyclicFor_iterateSet_smul_id
    (hinf : ¬ FiniteDimensional ℂ H) (α : ℂ) (h : H) :
    ¬ IsCyclicFor (iterateSet (α • (1 : H →L[ℂ] H))) h := by
  rintro ⟨-, htop⟩
  rw [invariantSubspace_iterateSet_smul_id] at htop
  have hfin_top : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := by
    rw [← htop]
    infer_instance
  exact hinf Submodule.topEquiv.finiteDimensional

/-- On an infinite-dimensional complex inner product space, `iterateSet (α • 1)` admits no aleph
vectors. -/
theorem not_isAlephFor_iterateSet_smul_id
    (hinf : ¬ FiniteDimensional ℂ H) (α : ℂ) (h : H) :
    ¬ IsAlephFor (iterateSet (α • (1 : H →L[ℂ] H))) h :=
  fun ha ↦ not_isCyclicFor_iterateSet_smul_id hinf α h ha.1

end InnerProductSpace

/-! ### Orthogonal-projection characterization of inner vectors on Hilbert spaces -/

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complete-space instance on `invariantSubspace F h` inside a Hilbert space `H`. -/
scoped instance instCompleteSpaceInvariantSubspace (F : Set (H →L[ℂ] H)) (h : H) :
    CompleteSpace (invariantSubspace F h) :=
  (isClosed_invariantSubspace F h).completeSpace_coe

/-- Complete-space instance on `nonIdOrbitSubspace F h` inside a Hilbert space `H`. -/
scoped instance instCompleteSpaceNonIdOrbitSubspace (F : Set (H →L[ℂ] H)) (h : H) :
    CompleteSpace (nonIdOrbitSubspace F h) :=
  (isClosed_nonIdOrbitSubspace F h).completeSpace_coe

/-- For every vector `h` in a Hilbert space `H`, subtracting its orthogonal projection onto
`nonIdOrbitSubspace F h` yields either `0` or an `F`-inner vector. -/
theorem IsForwardOperatorMonoid.sub_starProjection_nonIdOrbitSubspace {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) (h : H) :
    h - (nonIdOrbitSubspace F h).starProjection h = 0 ∨
      IsInnerFor F (h - (nonIdOrbitSubspace F h).starProjection h) := by
  set M := nonIdOrbitSubspace F h
  by_cases hv : h - M.starProjection h = 0
  · exact Or.inl hv
  · refine Or.inr ⟨hv, fun T hT hT1 ↦ ?_⟩
    have hmem : T (h - M.starProjection h) ∈ M := by
      rw [map_sub]
      exact M.sub_mem (mem_nonIdOrbitSubspace_apply hT hT1 h)
        (hF.map_mem_nonIdOrbitSubspace hT (Submodule.starProjection_apply_mem M h))
    exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero h _ hmem)

/-- Every `F`-inner vector `h` is already orthogonal to `nonIdOrbitSubspace F h`, so subtracting
its orthogonal projection onto `nonIdOrbitSubspace F h` leaves `h` unchanged. -/
theorem IsInnerFor.sub_starProjection_nonIdOrbitSubspace_eq_self {F : Set (H →L[ℂ] H)}
    {h : H} (hh : IsInnerFor F h) :
    h - (nonIdOrbitSubspace F h).starProjection h = h := by
  have horth : h ∈ (nonIdOrbitSubspace F h)ᗮ := by
    let ψ : H →L[ℂ] ℂ := innerSL ℂ h
    have hle : nonIdOrbitSubspace F h ≤ ψ.ker := by
      refine Submodule.topologicalClosure_minimal _ ?_ ψ.isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨T, ⟨hT, hT1⟩, rfl⟩
      exact hh.inner_right_eq_zero hT hT1
    exact (Submodule.mem_orthogonal _ h).mpr fun w hw ↦ inner_eq_zero_symm.mp (hle hw)
  rw [(Submodule.starProjection_apply_eq_zero_iff (nonIdOrbitSubspace F h)).mpr horth, sub_zero]

/-- A vector `v` in a Hilbert space is inner for a forward operator monoid `F` if and only if
`v ≠ 0` and `v = h - (nonIdOrbitSubspace F h).starProjection h` for some `h : H`. -/
theorem IsForwardOperatorMonoid.isInnerFor_iff_exists_sub_starProjection {F : Set (H →L[ℂ] H)}
    (hF : IsForwardOperatorMonoid F) {v : H} :
    IsInnerFor F v ↔
      v ≠ 0 ∧ ∃ h : H, v = h - (nonIdOrbitSubspace F h).starProjection h :=
  ⟨fun hv ↦ ⟨hv.ne_zero, v, hv.sub_starProjection_nonIdOrbitSubspace_eq_self.symm⟩,
   fun ⟨hv0, h, hv⟩ ↦ hv ▸ (hF.sub_starProjection_nonIdOrbitSubspace h).resolve_left (hv ▸ hv0)⟩

end HilbertSpace

/-! ### Forward shift monoid on boundary Hardy space $H^2(\mathbb{T})$ -/

section HardyShift

open TauCeti TauCeti.HardySpace

/-- The boundary Hardy space `TauCeti.HardySpace` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_hardySpace : ¬ FiniteDimensional ℂ HardySpace :=
  fun _ ↦ Infinite.not_finite hardyBasis.orthonormal.linearIndependent.finite

/-- The additive forward operator monoid `{hardyShift ^ j : j ∈ ℕ}` generated by the unilateral
forward shift on `TauCeti.HardySpace`. -/
def hardyShiftMonoid : Set (HardySpace →L[ℂ] HardySpace) :=
  iterateSet hardyShift

/-- Explicit definition of `hardyShiftMonoid`. -/
theorem hardyShiftMonoid_def :
    hardyShiftMonoid = iterateSet hardyShift :=
  (rfl)

/-- The iterates of `TauCeti.hardyShift` form a forward operator monoid on `TauCeti.HardySpace`. -/
theorem isForwardOperatorMonoid_hardyShiftMonoid :
    IsForwardOperatorMonoid hardyShiftMonoid := by
  refine isForwardOperatorMonoid_iterateSet_of_injective fun j k hpow ↦ ?_
  have h0 := DFunLike.congr_fun hpow (hardyBasis 0)
  rw [hardyShift_pow_hardyBasis, hardyShift_pow_hardyBasis, add_zero, add_zero] at h0
  exact hardyBasis.orthonormal.linearIndependent.injective h0

/-- The constant basis vector `hardyBasis 0` is an aleph vector for `hardyShiftMonoid`. -/
theorem isAlephFor_hardyShiftMonoid_hardyBasis_zero :
    IsAlephFor hardyShiftMonoid (hardyBasis 0) := by
  have h0_ne : hardyBasis 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hardyBasis.orthonormal.1 0]; exact one_ne_zero)
  refine ⟨⟨h0_ne, top_unique ?_⟩, ⟨h0_ne, ?_⟩⟩
  · rw [← hardyBasis.dense_span]
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_invariantSubspace _ _)
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    have hn : hardyBasis n = (hardyShift ^ n) (hardyBasis 0) := by
      rw [hardyShift_pow_hardyBasis, add_zero]
    rw [hn]
    exact mem_invariantSubspace_apply
      (⟨n, rfl⟩ : hardyShift ^ n ∈ hardyShiftMonoid) (hardyBasis 0)
  · rintro _ ⟨j, rfl⟩ hj1
    have hj0 : j ≠ 0 := fun h ↦ hj1 (by dsimp only; rw [h, pow_zero])
    rw [hardyShift_pow_hardyBasis, add_zero]
    exact hardyBasis.orthonormal.2 hj0

/-- Every aleph vector for `hardyShiftMonoid` is a nonzero scalar multiple of `hardyBasis 0`. -/
theorem exists_ne_zero_smul_eq_of_isAlephFor_hardyShiftMonoid {u : HardySpace}
    (hu : IsAlephFor hardyShiftMonoid u) :
    ∃ c : ℂ, c ≠ 0 ∧ u = c • hardyBasis 0 :=
  isForwardOperatorMonoid_hardyShiftMonoid.exists_ne_zero_smul_eq_of_isAlephFor
    hu isAlephFor_hardyShiftMonoid_hardyBasis_zero

private lemma norm_sq_sum_hardyBasis_shift (N : ℕ) :
    ‖∑ k ∈ Finset.range N, hardyBasis (k + 1)‖ ^ 2 = (N : ℝ) := by
  let s : HardySpace := ∑ k ∈ Finset.range N, hardyBasis (k + 1)
  have hself : ⟪s, s⟫_ℂ = (‖s‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K s
  have hinner : ⟪s, s⟫_ℂ = (N : ℂ) := by
    dsimp only [s]
    rw [sum_inner]
    trans ∑ k ∈ Finset.range N, (1 : ℂ)
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_self_eq_norm_sq_to_K, hardyBasis.orthonormal.1 (k + 1)]
        norm_num
      · intro j _ hjk
        exact hardyBasis.orthonormal.2 (by omega)
      · intro hkn
        exact absurd hk hkn
    · simp
  exact_mod_cast hself.symm.trans hinner

/-- The outer vector `hardyBasis 0 - hardyBasis 1` ($1 - z$) is cyclic for `hardyShiftMonoid`. -/
theorem isCyclicFor_hardyShiftMonoid_sub_hardyBasis_zero_one :
    IsCyclicFor hardyShiftMonoid (hardyBasis 0 - hardyBasis 1) := by
  have hnontriv : Nontrivial HardySpace :=
    ⟨⟨hardyBasis 0, 0,
      norm_ne_zero_iff.mp (by rw [hardyBasis.orthonormal.1 0]; exact one_ne_zero)⟩⟩
  rw [isCyclicFor_iff_invariantSubspace_eq_top]
  set g : HardySpace := hardyBasis 0 - hardyBasis 1
  set M := invariantSubspace hardyShiftMonoid g
  have hs_eq (k : ℕ) :
      ∑ j ∈ Finset.range (k + 1), (hardyShift ^ j) g = hardyBasis 0 - hardyBasis (k + 1) := by
    have hterm (j : ℕ) : (hardyShift ^ j) g = hardyBasis j - hardyBasis (j + 1) := by
      simp [g, map_sub]
    simp_rw [hterm]
    exact Finset.sum_range_sub' hardyBasis (k + 1)
  have hs_mem (k : ℕ) : hardyBasis 0 - hardyBasis (k + 1) ∈ M := by
    rw [← hs_eq k]
    exact M.sum_mem fun j _ ↦ mem_invariantSubspace_apply
      (⟨j, rfl⟩ : hardyShift ^ j ∈ hardyShiftMonoid) g
  let σ : ℕ → HardySpace := fun N ↦
    (((N + 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (hardyBasis 0 - hardyBasis (k + 1))
  have hσ_mem (N : ℕ) : σ N ∈ M :=
    M.smul_mem _ (M.sum_mem fun k _ ↦ hs_mem k)
  have hσ_sub (N : ℕ) :
      σ N - hardyBasis 0 =
        -((((N + 1 : ℕ) : ℂ)⁻¹) • ∑ k ∈ Finset.range (N + 1), hardyBasis (k + 1)) := by
    have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    dsimp only [σ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul, sub_sub_cancel_left]
  have hnorm_sq (N : ℕ) : ‖σ N - hardyBasis 0‖ ^ 2 = 1 / ((N : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [hσ_sub N, norm_neg, norm_smul, norm_inv, Complex.norm_natCast, Nat.cast_succ,
      mul_pow, norm_sq_sum_hardyBasis_shift (N + 1), Nat.cast_succ, inv_pow]
    field_simp [hpos.ne']
  have htend : Tendsto σ atTop (𝓝 (hardyBasis 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun N : ℕ ↦ ‖σ N - hardyBasis 0‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hnorm_sq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hsqrt : Tendsto (fun N : ℕ ↦ √(‖σ N - hardyBasis 0‖ ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun N ↦ Real.sqrt_sq (norm_nonneg _)
  have h0_mem : hardyBasis 0 ∈ M :=
    (isClosed_invariantSubspace _ _).mem_of_tendsto htend (Eventually.of_forall hσ_mem)
  exact top_unique <|
    isAlephFor_hardyShiftMonoid_hardyBasis_zero.1.2 ▸
      invariantSubspace_le_of_mem isForwardOperatorMonoid_hardyShiftMonoid h0_mem

/-- The cyclic vector `hardyBasis 0 - hardyBasis 1` is not inner for `hardyShiftMonoid`. -/
theorem not_isInnerFor_hardyShiftMonoid_sub_hardyBasis_zero_one :
    ¬ IsInnerFor hardyShiftMonoid (hardyBasis 0 - hardyBasis 1) := by
  intro hinner
  have hS_ne : hardyShift ≠ 1 := by
    intro heq
    have h0 := DFunLike.congr_fun heq (hardyBasis 0)
    rw [hardyShift_hardyBasis, one_apply_eq_self] at h0
    exact Nat.zero_ne_one (hardyBasis.orthonormal.linearIndependent.injective h0).symm
  have horth := hinner.inner_left_eq_zero ⟨1, pow_one hardyShift⟩ hS_ne
  rw [map_sub, hardyShift_hardyBasis, hardyShift_hardyBasis, inner_sub_left, inner_sub_right,
    inner_sub_right, hardyBasis.orthonormal.2 (by decide : (1 : ℕ) ≠ 0),
    inner_self_eq_norm_sq_to_K, hardyBasis.orthonormal.1 1,
    hardyBasis.orthonormal.2 (by decide : (2 : ℕ) ≠ 0),
    hardyBasis.orthonormal.2 (by decide : (2 : ℕ) ≠ 1)] at horth
  norm_num at horth

end HardyShift

end Papers.arxiv_2409_16489
