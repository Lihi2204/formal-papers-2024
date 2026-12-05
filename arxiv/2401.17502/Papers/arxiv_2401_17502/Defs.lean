module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mark L. Lewis and Shannon M. Tefft, "The Period of Ducci
Cycles on \mathbb{Z}_{2^l} for Tuples of Length 2^k", arXiv:2401.17502 (August
2024 source), https://arxiv.org/abs/2401.17502. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2401_17502/README.md. -/

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Basic

import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
import Mathlib.Algebra.BigOperators.Pi

/-!
# Core Definitions and Dynamics for Ducci Sequences on $\mathbb{Z}_m^n$

This module formalizes the foundational objects and elementary dynamical properties of Ducci
sequences on $(\mathbb{Z}/m\mathbb{Z})^n$ ($n \ge 1$) from Sections 1–3 of Mark L. Lewis and
Shannon M. Tefft, *The Period of Ducci Cycles on $\mathbb{Z}_{2^l}$ for Tuples of Length $2^k$*
(`main.tex`, `arXiv:2401.17502`).

## Main declarations

- **Basic tuple, cyclic shift, and Ducci operator**:
  `Ducci.basicTuple`, `Ducci.shiftHom`, `Ducci.shiftEquiv`, `Ducci.ducciHom`,
  `Ducci.ducciLinearMap`, `Ducci.ducciHom_eq_id_add_shiftHom`,
  `Ducci.commute_ducciHom_shiftHom`, `Ducci.commute_ducciHom_shiftEquiv_symm`,
  `Ducci.ducciHom_smul`, `Ducci.ducciHom_iterate_smul`, `Ducci.isFixedPt_ducciHom_iff_eq_zero`,
  `Ducci.eq_sum_shiftEquiv_symm_basicTuple`, `Ducci.ducciHom_map_natCast`.
- **Ducci cycles, length, period, vanishing, and cycle subgroup carrier**:
  `Ducci.ducciCycle`, `Ducci.ducciLen`, `Ducci.ducciPer`,
  `Ducci.mem_ducciCycle_iff_exists_iterate_mem_periodicPts`, `Ducci.ducciLen_eq_find_periodicPts`,
  `Ducci.iterate_ducciLen_mem_periodicPts`, `Ducci.ducciLen_le_of_iterate_mem_periodicPts`,
  `Ducci.ducciPer_pos`, `Ducci.ducciPer_eq_minimalPeriod`, `Ducci.ducciCycle_eq_periodicOrbit`,
  `Ducci.ncard_ducciCycle_eq_ducciPer`, `Ducci.ducciLen_shiftHom_le`, `Ducci.ducciPer_shiftHom`,
  `Ducci.Vanishes`, `Ducci.vanishes_iff_ducciPer_eq_one`,
  `Ducci.vanishes_iff_exists_iterate_eq_zero`, `Ducci.ducciLen_eq_of_iterate_eq_zero`,
  `Ducci.ducciCycleSet`, `Ducci.mem_ducciCycleSet_iff_mem_periodicPts`,
  `Ducci.ducciMaxLen`, `Ducci.ducciMaxPer`.
- **Basic Ducci coefficients $a_{r,s}$**:
  `Ducci.ducciCoeff`, `Ducci.ducciCoeff_zero`, `Ducci.ducciCoeff_succ`,
  `Ducci.ducciIterate_basicTuple_apply`.

## Source correspondence

- Section 1 (`\label{introduction}`, lines 54–96): `Ducci.ducciHom`, `Ducci.ducciCycle`,
  `Ducci.ducciLen`, `Ducci.ducciPer`, `Ducci.ducciCycleSet`, `Ducci.isFixedPt_ducciHom_iff_eq_zero`,
  `Ducci.Vanishes`, `Ducci.vanishes_iff_ducciPer_eq_one`,
  `Ducci.vanishes_iff_exists_iterate_eq_zero`, `Ducci.basicTuple`, `Ducci.ducciMaxLen`,
  `Ducci.ducciMaxPer`.
- Section 2 (`\label{Background}`, lines 215–229): `Ducci.ducciLinearMap`, `Ducci.ducciHom_smul`,
  `Ducci.ducciHom_iterate_smul`, `Ducci.shiftHom`, `Ducci.shiftEquiv`,
  `Ducci.ducciHom_eq_id_add_shiftHom`, `Ducci.commute_ducciHom_shiftHom`,
  `Ducci.commute_ducciHom_shiftEquiv_symm`, `Ducci.ducciLen_shiftHom_le`, `Ducci.ducciPer_shiftHom`.
- Section 3 (`\label{Findings_General}`, lines 258–296): `Ducci.eq_sum_shiftEquiv_symm_basicTuple`,
  `Ducci.ducciHom_map_natCast`, `Ducci.ducciCoeff`, `Ducci.ducciCoeff_zero`,
  `Ducci.ducciCoeff_succ`, `Ducci.ducciIterate_basicTuple_apply`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Ducci

section Operators

/-- The standard basic tuple $(0, \dots, 0, 1) \in A^n$ with $1$ in the last coordinate
$(-1 : \mathrm{Fin}\ n)$ (index $n - 1$) and $0$ elsewhere. -/
def basicTuple (n : ℕ) [NeZero n] (A : Type*) [Zero A] [One A] : Fin n → A :=
  Pi.single (-1 : Fin n) 1

/-- Definitional equality for `Ducci.basicTuple`. -/
lemma basicTuple_def (n : ℕ) [NeZero n] (A : Type*) [Zero A] [One A] :
    basicTuple n A = Pi.single (-1 : Fin n) 1 :=
  rfl

/-- Simp characterization of coordinates of `Ducci.basicTuple`. -/
@[simp, grind =]
lemma basicTuple_apply {n : ℕ} [NeZero n] {A : Type*} [Zero A] [One A] (i : Fin n) :
    basicTuple n A i = if i = -1 then 1 else 0 :=
  Pi.single_apply (-1 : Fin n) (1 : A) i

/-- The last coordinate $(-1 : \mathrm{Fin}\ n)$ of `Ducci.basicTuple` equals $1$. -/
lemma basicTuple_neg_one (n : ℕ) [NeZero n] (A : Type*) [Zero A] [One A] :
    basicTuple n A (-1) = 1 := by
  simp [basicTuple_apply]

/-- Every coordinate of `Ducci.basicTuple` other than $(-1 : \mathrm{Fin}\ n)$ equals $0$. -/
lemma basicTuple_of_ne {n : ℕ} [NeZero n] {A : Type*} [Zero A] [One A] {i : Fin n}
    (hi : i ≠ -1) :
    basicTuple n A i = 0 := by
  simp [basicTuple_apply, hi]

/-- The cyclic left-shift endomorphism $H : A^n \to A^n$ sending
$(x_0, \dots, x_{n-1}) \mapsto (x_1, \dots, x_{n-1}, x_0)$, i.e., $i \mapsto x(i + 1)$. -/
def shiftHom (n : ℕ) [NeZero n] (A : Type*) [AddCommMonoid A] : (Fin n → A) →+ (Fin n → A) where
  toFun x i := x (i + 1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The cyclic left-shift additive automorphism $H : A^n \simeq+ A^n$ with inverse $H^{-1}$
given by $i \mapsto x(i - 1)$. -/
def shiftEquiv (n : ℕ) [NeZero n] (A : Type*) [AddCommMonoid A] : (Fin n → A) ≃+ (Fin n → A) where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := funext fun i ↦ congrArg x (sub_add_cancel i 1)
  right_inv x := funext fun i ↦ congrArg x (add_sub_cancel_right i 1)
  map_add' _ _ := rfl

/-- Coordinatewise evaluation of `Ducci.shiftHom`. -/
@[simp, grind =]
lemma shiftHom_apply {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A] (x : Fin n → A)
    (i : Fin n) :
    shiftHom n A x i = x (i + 1) :=
  rfl

/-- Coordinatewise evaluation of `Ducci.shiftEquiv`. -/
@[simp, grind =]
lemma shiftEquiv_apply {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A] (x : Fin n → A)
    (i : Fin n) :
    shiftEquiv n A x i = x (i + 1) :=
  rfl

/-- Coordinatewise evaluation of the inverse cyclic shift `(shiftEquiv n A).symm`. -/
@[simp, grind =]
lemma shiftEquiv_symm_apply {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A] (x : Fin n → A)
    (i : Fin n) :
    (shiftEquiv n A).symm x i = x (i - 1) :=
  rfl

/-- The underlying additive monoid homomorphism of `Ducci.shiftEquiv` equals `Ducci.shiftHom`. -/
lemma shiftEquiv_toAddMonoidHom (n : ℕ) [NeZero n] (A : Type*) [AddCommMonoid A] :
    (shiftEquiv n A).toAddMonoidHom = shiftHom n A :=
  rfl

/-- Iterating the inverse shift `(shiftEquiv n A).symm` $k$ times shifts coordinates by
$-\mathrm{Fin.ofNat}\ n\ k$. -/
lemma shiftEquiv_symm_iterate_apply {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A] (k : ℕ)
    (x : Fin n → A) (i : Fin n) :
    ((shiftEquiv n A).symm^[k] x) i = x (i - Fin.ofNat n k) := by
  induction k generalizing x i with
  | zero => simp
  | succ k ih =>
    have hsucc : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
      ext
      simp [Fin.val_add, Nat.add_mod]
    rw [Function.iterate_succ_apply', shiftEquiv_symm_apply, ih, hsucc, sub_sub,
      add_comm (Fin.ofNat n k) 1]

/-- Iterating `(shiftEquiv n R).symm` $s + 1$ times on `Ducci.basicTuple` yields the $s$-th
standard basis vector `Pi.single s 1`. -/
lemma shiftEquiv_symm_iterate_basicTuple {n : ℕ} [NeZero n] (R : Type*) [Semiring R]
    (s : Fin n) :
    ((shiftEquiv n R).symm^[s.val + 1] (basicTuple n R)) = Pi.single s (1 : R) := by
  ext i
  have hof : Fin.ofNat n (s.val + 1) = s + 1 := by
    ext
    simp [Fin.val_add]
  rw [shiftEquiv_symm_iterate_apply, basicTuple_apply, Pi.single_apply, hof]
  have hiff : i - (s + 1) = -1 ↔ i = s := by
    rw [sub_eq_iff_eq_add, add_comm s 1, neg_add_cancel_left]
  simp [hiff]

/-- The Ducci endomorphism $D : A^n \to A^n$ sending $x \mapsto (i \mapsto x(i) + x(i + 1))$. -/
def ducciHom (n : ℕ) [NeZero n] (A : Type*) [AddCommMonoid A] : (Fin n → A) →+ (Fin n → A) where
  toFun x i := x i + x (i + 1)
  map_zero' := funext fun _ ↦ add_zero 0
  map_add' x y := funext fun i ↦ add_add_add_comm (x i) (y i) (x (i + 1)) (y (i + 1))

/-- The Ducci $R$-linear endomorphism $D : R^n \toₗ[R] R^n$ over a semiring $R$. -/
def ducciLinearMap (n : ℕ) [NeZero n] (R : Type*) [Semiring R] :
    (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun x i := x i + x (i + 1)
  map_add' x y := funext fun i ↦ add_add_add_comm (x i) (y i) (x (i + 1)) (y (i + 1))
  map_smul' r x := funext fun i ↦ (smul_add r (x i) (x (i + 1))).symm

/-- Coordinatewise evaluation of `Ducci.ducciHom`. -/
@[simp, grind =]
lemma ducciHom_apply {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A] (x : Fin n → A)
    (i : Fin n) :
    ducciHom n A x i = x i + x (i + 1) :=
  rfl

/-- Coordinatewise evaluation of `Ducci.ducciLinearMap`. -/
@[simp, grind =]
lemma ducciLinearMap_apply {n : ℕ} [NeZero n] {R : Type*} [Semiring R] (x : Fin n → R)
    (i : Fin n) :
    ducciLinearMap n R x i = x i + x (i + 1) :=
  rfl

/-- The underlying additive monoid homomorphism of `Ducci.ducciLinearMap` equals
`Ducci.ducciHom`. -/
lemma ducciLinearMap_toAddMonoidHom (n : ℕ) [NeZero n] (R : Type*) [Semiring R] :
    (ducciLinearMap n R).toAddMonoidHom = ducciHom n R :=
  rfl

/-- The Ducci operator decomposes as $D = I + H$, i.e., `AddMonoidHom.id _ + shiftHom n A`. -/
lemma ducciHom_eq_id_add_shiftHom (n : ℕ) [NeZero n] (A : Type*) [AddCommMonoid A] :
    ducciHom n A = AddMonoidHom.id (Fin n → A) + shiftHom n A :=
  rfl

/-- The Ducci operator $D$ commutes with the cyclic shift $H$. -/
lemma commute_ducciHom_shiftHom (n : ℕ) [NeZero n] (A : Type*) [AddCommMonoid A] :
    Function.Commute (ducciHom n A) (shiftHom n A) := by
  intro x
  ext i
  simp [ducciHom_apply, shiftHom_apply]

/-- The Ducci operator $D$ commutes with the inverse cyclic shift $H^{-1}$. -/
lemma commute_ducciHom_shiftEquiv_symm (n : ℕ) [NeZero n] (A : Type*) [AddCommMonoid A] :
    Function.Commute (ducciHom n A) (shiftEquiv n A).symm := by
  intro x
  ext i
  simp [ducciHom_apply, shiftEquiv_symm_apply]

/-- Scalar multiplication by any distributive scalar action commutes with `Ducci.ducciHom`. -/
lemma ducciHom_smul {n : ℕ} [NeZero n] {R A : Type*} [AddCommMonoid A] [DistribSMul R A]
    (c : R) (x : Fin n → A) :
    ducciHom n A (c • x) = c • ducciHom n A x := by
  ext i
  simp [ducciHom_apply, smul_add]

/-- Iterates of `Ducci.ducciHom` commute with any distributive scalar action. -/
lemma ducciHom_iterate_smul {n : ℕ} [NeZero n] {R A : Type*} [AddCommMonoid A] [DistribSMul R A]
    (r : ℕ) (c : R) (x : Fin n → A) :
    (ducciHom n A)^[r] (c • x) = c • (ducciHom n A)^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Function.iterate_succ_apply', ih, ducciHom_smul]

/-- Over an additive commutative group, $0$ is the unique fixed point of `Ducci.ducciHom`. -/
lemma isFixedPt_ducciHom_iff_eq_zero {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]
    {u : Fin n → A} :
    Function.IsFixedPt (ducciHom n A) u ↔ u = 0 := by
  constructor
  · intro hu
    ext i
    have hi : u (i - 1) + u ((i - 1) + 1) = u (i - 1) := by
      simpa [ducciHom_apply] using congrFun hu (i - 1)
    have h0 : u ((i - 1) + 1) = 0 := add_eq_left.mp hi
    simpa [sub_add_cancel] using h0
  · rintro rfl
    exact map_zero (ducciHom n A)

/-- Equality formulation of `Ducci.isFixedPt_ducciHom_iff_eq_zero`. -/
lemma ducciHom_eq_self_iff {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A] {u : Fin n → A} :
    ducciHom n A u = u ↔ u = 0 :=
  isFixedPt_ducciHom_iff_eq_zero

/-- Over a semiring $R$, every tuple $x \in R^n$ expands in the shifted basic-tuple basis
$\{(H^{-1})^{s+1}(0, \dots, 0, 1) \mid s \in \mathrm{Fin}\ n\}$. -/
theorem eq_sum_shiftEquiv_symm_basicTuple {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (x : Fin n → R) :
    x = ∑ s : Fin n, x s • ((shiftEquiv n R).symm^[s.val + 1] (basicTuple n R)) := by
  simp_rw [shiftEquiv_symm_iterate_basicTuple]
  exact pi_eq_sum_univ' x

/-- Coordinatewise reduction modulo $m$ intertwines `ducciHom n ℕ` with `ducciHom n (ZMod m)`. -/
lemma ducciHom_map_natCast (n m : ℕ) [NeZero n] (u : Fin n → ℕ) :
    ducciHom n (ZMod m) (fun i ↦ (u i : ZMod m)) = fun i ↦ (ducciHom n ℕ u i : ZMod m) := by
  ext i
  simp [ducciHom_apply]

/-- Iterated version of `Ducci.ducciHom_map_natCast`. -/
lemma ducciHom_iterate_map_natCast (n m r : ℕ) [NeZero n] (u : Fin n → ℕ) :
    (ducciHom n (ZMod m))^[r] (fun i ↦ (u i : ZMod m)) =
      fun i ↦ ((ducciHom n ℕ)^[r] u i : ZMod m) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, ducciHom_map_natCast, Function.iterate_succ_apply']

end Operators

section Dynamics

/-- The Ducci cycle of $u \in \mathbb{Z}_m^n$, consisting of all tuples $v$ satisfying
$v = D^{\alpha + \beta}(u) = D^\alpha(u)$ for some $\alpha \ge 0$ and $\beta > 0$. -/
def ducciCycle (n m : ℕ) [NeZero n] (u : Fin n → ZMod m) : Set (Fin n → ZMod m) :=
  {v | ∃ α β : ℕ, 0 < β ∧ v = (ducciHom n (ZMod m))^[α + β] u ∧ v = (ducciHom n (ZMod m))^[α] u}

/-- Definitional equality for `Ducci.ducciCycle`. -/
lemma ducciCycle_def (n m : ℕ) [NeZero n] (u : Fin n → ZMod m) :
    ducciCycle n m u =
      {v | ∃ α β : ℕ, 0 < β ∧ v = (ducciHom n (ZMod m))^[α + β] u ∧
        v = (ducciHom n (ZMod m))^[α] u} :=
  rfl

/-- Simp characterization of membership in `Ducci.ducciCycle`. -/
@[simp, grind =]
lemma mem_ducciCycle_iff {n m : ℕ} [NeZero n] {u v : Fin n → ZMod m} :
    v ∈ ducciCycle n m u ↔
      ∃ α β : ℕ, 0 < β ∧ v = (ducciHom n (ZMod m))^[α + β] u ∧
        v = (ducciHom n (ZMod m))^[α] u :=
  Iff.rfl

/-- Over a finite modulus $m \ne 0$, every Ducci sequence enters a cycle. -/
theorem exists_iterate_add_eq_iterate (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ∃ α : ℕ, ∃ β > 0, (ducciHom n (ZMod m))^[α + β] u = (ducciHom n (ZMod m))^[α] u := by
  have hu : u ∈ Dynamics.singlePreperiodicSet (ducciHom n (ZMod m)) := by
    rw [Dynamics.singlePreperiodicSet_eq_univ_of_finite]
    trivial
  rcases (Dynamics.mem_singlePreperiodicSet_iff_exists_pos_add _ _).mp hu with
    ⟨α, β, hβ, heq⟩
  exact ⟨α, β, hβ, by rwa [Nat.add_comm]⟩

/-- The length $\mathrm{Len}(u)$ of the Ducci sequence of $u \in \mathbb{Z}_m^n$ ($m \ne 0$):
the least $\alpha \in \mathbb{N}$ such that $D^{\alpha + \beta}(u) = D^\alpha(u)$ for some
$\beta > 0$. -/
noncomputable def ducciLen (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) : ℕ :=
  @Nat.find (fun α ↦ ∃ β > 0, (ducciHom n (ZMod m))^[α + β] u = (ducciHom n (ZMod m))^[α] u)
    (fun _ ↦ Classical.propDecidable _) (exists_iterate_add_eq_iterate n m u)

/-- Definitional equality for `Ducci.ducciLen`. -/
lemma ducciLen_def (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciLen n m u =
      @Nat.find (fun α ↦ ∃ β > 0, (ducciHom n (ZMod m))^[α + β] u = (ducciHom n (ZMod m))^[α] u)
        (fun _ ↦ Classical.propDecidable _) (exists_iterate_add_eq_iterate n m u) :=
  rfl

/-- Over a finite modulus $m \ne 0$, every Ducci sequence has a positive cycle period. -/
theorem exists_pos_period_iterate_eq (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ∃ β : ℕ, 0 < β ∧ ∃ α : ℕ, (ducciHom n (ZMod m))^[α + β] u = (ducciHom n (ZMod m))^[α] u := by
  rcases exists_iterate_add_eq_iterate n m u with ⟨α, β, hβ, heq⟩
  exact ⟨β, hβ, α, heq⟩

/-- The period $\mathrm{Per}(u)$ of the Ducci sequence of $u \in \mathbb{Z}_m^n$ ($m \ne 0$):
the least $\beta > 0$ such that $D^{\alpha + \beta}(u) = D^\alpha(u)$ for some $\alpha \in
\mathbb{N}$. -/
noncomputable def ducciPer (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) : ℕ :=
  @Nat.find
    (fun β ↦ 0 < β ∧ ∃ α : ℕ, (ducciHom n (ZMod m))^[α + β] u = (ducciHom n (ZMod m))^[α] u)
    (fun _ ↦ Classical.propDecidable _) (exists_pos_period_iterate_eq n m u)

/-- Definitional equality for `Ducci.ducciPer`. -/
lemma ducciPer_def (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciPer n m u =
      @Nat.find
        (fun β ↦ 0 < β ∧ ∃ α : ℕ, (ducciHom n (ZMod m))^[α + β] u = (ducciHom n (ZMod m))^[α] u)
        (fun _ ↦ Classical.propDecidable _) (exists_pos_period_iterate_eq n m u) :=
  rfl

/-- A tuple $v$ lies in `Ducci.ducciCycle` of $u$ if and only if $v = D^\alpha(u)$ for some
$\alpha \in \mathbb{N}$ such that $D^\alpha(u)$ is a periodic point of $D$. -/
theorem mem_ducciCycle_iff_exists_iterate_mem_periodicPts {n m : ℕ} [NeZero n]
    {u v : Fin n → ZMod m} :
    v ∈ ducciCycle n m u ↔
      ∃ α : ℕ, (ducciHom n (ZMod m))^[α] u ∈ Function.periodicPts (ducciHom n (ZMod m)) ∧
        v = (ducciHom n (ZMod m))^[α] u := by
  constructor
  · rintro ⟨α, β, hβ, h1, rfl⟩
    refine ⟨α, ⟨β, hβ, ?_⟩, rfl⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, Nat.add_comm]
    exact h1.symm
  · rintro ⟨α, ⟨β, hβ, hper⟩, rfl⟩
    refine ⟨α, β, hβ, ?_, rfl⟩
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact hper.eq.symm

/-- Over a finite modulus $m \ne 0$, some forward iterate of $u$ under `Ducci.ducciHom` lies in
`Function.periodicPts`. -/
theorem exists_iterate_mem_periodicPts (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ∃ α : ℕ, (ducciHom n (ZMod m))^[α] u ∈ Function.periodicPts (ducciHom n (ZMod m)) := by
  rcases exists_iterate_add_eq_iterate n m u with ⟨α, β, hβ, heq⟩
  refine ⟨α, β, hβ, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, Nat.add_comm]
  exact heq

/-- For $m \ne 0$, `Ducci.ducciLen` is the least $\alpha \in \mathbb{N}$ such that $D^\alpha(u)$
is a periodic point of `Ducci.ducciHom`. -/
theorem ducciLen_eq_find_periodicPts (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciLen n m u =
      @Nat.find (fun α ↦ (ducciHom n (ZMod m))^[α] u ∈ Function.periodicPts (ducciHom n (ZMod m)))
        (fun _ ↦ Classical.propDecidable _) (exists_iterate_mem_periodicPts n m u) := by
  rw [ducciLen_def]
  refine @Nat.find_congr' _ _ (fun _ ↦ Classical.propDecidable _)
    (fun _ ↦ Classical.propDecidable _) _ _ fun {α} ↦ ?_
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    ← Function.iterate_add_apply, Nat.add_comm α]

/-- The iterate $D^{\mathrm{Len}(u)}(u)$ belongs to `Function.periodicPts` of `Ducci.ducciHom`. -/
theorem iterate_ducciLen_mem_periodicPts (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    (ducciHom n (ZMod m))^[ducciLen n m u] u ∈ Function.periodicPts (ducciHom n (ZMod m)) := by
  rw [ducciLen_eq_find_periodicPts]
  exact @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _)
    (exists_iterate_mem_periodicPts n m u)

/-- If $D^\alpha(u)$ is a periodic point of `Ducci.ducciHom`, then $\mathrm{Len}(u) \le \alpha$. -/
theorem ducciLen_le_of_iterate_mem_periodicPts {n m : ℕ} [NeZero n] [NeZero m]
    {u : Fin n → ZMod m} {α : ℕ}
    (h : (ducciHom n (ZMod m))^[α] u ∈ Function.periodicPts (ducciHom n (ZMod m))) :
    ducciLen n m u ≤ α := by
  rw [ducciLen_eq_find_periodicPts]
  exact @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _)
    (exists_iterate_mem_periodicPts n m u) _ h

/-- The period `Ducci.ducciPer` is strictly positive for $m \ne 0$. -/
theorem ducciPer_pos (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    0 < ducciPer n m u := by
  rw [ducciPer_def]
  exact (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _)
    (exists_pos_period_iterate_eq n m u)).1

/-- For $m \ne 0$, `Ducci.ducciPer` equals the minimal period of $D^{\mathrm{Len}(u)}(u)$ under
`Ducci.ducciHom`. -/
theorem ducciPer_eq_minimalPeriod (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciPer n m u =
      Function.minimalPeriod (ducciHom n (ZMod m))
        ((ducciHom n (ZMod m))^[ducciLen n m u] u) := by
  set f := ducciHom n (ZMod m)
  set x₀ := f^[ducciLen n m u] u
  have hx₀ : x₀ ∈ Function.periodicPts f := iterate_ducciLen_mem_periodicPts n m u
  have hmin_pos : 0 < Function.minimalPeriod f x₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts hx₀
  have hmin_per : f^[ducciLen n m u + Function.minimalPeriod f x₀] u = x₀ := by
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact Function.iterate_minimalPeriod
  rw [ducciPer_def]
  refine (@Nat.find_eq_iff _ _ (fun _ ↦ Classical.propDecidable _)
    (exists_pos_period_iterate_eq n m u)).mpr ⟨⟨hmin_pos, ducciLen n m u, hmin_per⟩, ?_⟩
  rintro β hβ_lt ⟨hβ_pos, α, hα_eq⟩
  have hα_mem : f^[α] u ∈ Function.periodicPts f := by
    refine ⟨β, hβ_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, Nat.add_comm]
    exact hα_eq
  have hle : ducciLen n m u ≤ α := ducciLen_le_of_iterate_mem_periodicPts hα_mem
  have hper_α : Function.IsPeriodicPt f β (f^[α - ducciLen n m u] x₀) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply, Nat.add_assoc, Nat.add_comm (α - ducciLen n m u),
      Nat.add_sub_of_le hle, Nat.add_comm]
    calc f^[α + β] u = f^[α] u := hα_eq
      _ = f^[ducciLen n m u + (α - ducciLen n m u)] u := by rw [Nat.add_sub_of_le hle]
      _ = f^[α - ducciLen n m u] x₀ := by rw [Nat.add_comm, Function.iterate_add_apply]
  have hper_x₀ : Function.IsPeriodicPt f β x₀ :=
    Function.isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate hx₀ hper_α
  exact (hper_x₀.minimalPeriod_le hβ_pos).not_gt hβ_lt

/-- For $m \ne 0$, `Ducci.ducciCycle` of $u$ coincides with the vertices of the Mathlib periodic
orbit of $D^{\mathrm{Len}(u)}(u)$. -/
theorem ducciCycle_eq_periodicOrbit (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciCycle n m u =
      {v | v ∈ Function.periodicOrbit (ducciHom n (ZMod m))
        ((ducciHom n (ZMod m))^[ducciLen n m u] u)} := by
  ext v
  have hx₀ :
      (ducciHom n (ZMod m))^[ducciLen n m u] u ∈ Function.periodicPts (ducciHom n (ZMod m)) :=
    iterate_ducciLen_mem_periodicPts n m u
  change _ ↔ v ∈ Function.periodicOrbit (ducciHom n (ZMod m))
    ((ducciHom n (ZMod m))^[ducciLen n m u] u)
  rw [Function.mem_periodicOrbit_iff hx₀, mem_ducciCycle_iff_exists_iterate_mem_periodicPts]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hle : ducciLen n m u ≤ α := ducciLen_le_of_iterate_mem_periodicPts hα
    refine ⟨α - ducciLen n m u, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  · rintro ⟨k, rfl⟩
    refine ⟨k + ducciLen n m u, ?_, (Function.iterate_add_apply _ _ _ _).symm⟩
    rw [Function.iterate_add_apply]
    rcases hx₀ with ⟨β, hβ, hper⟩
    exact ⟨β, hβ, hper.apply_iterate k⟩

/-- The cardinality of the Ducci cycle of $u$ equals `Ducci.ducciPer`. -/
theorem ncard_ducciCycle_eq_ducciPer (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    (ducciCycle n m u).ncard = ducciPer n m u := by
  set f := ducciHom n (ZMod m)
  set x₀ := f^[ducciLen n m u] u
  have hx₀ : x₀ ∈ Function.periodicPts f := iterate_ducciLen_mem_periodicPts n m u
  have hcyc : ducciCycle n m u = (fun k : ℕ ↦ f^[k] x₀) '' Set.Iio (ducciPer n m u) := by
    ext v
    rw [ducciCycle_eq_periodicOrbit]
    change (v ∈ Function.periodicOrbit f x₀) ↔ _
    rw [Function.mem_periodicOrbit_iff hx₀]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k % ducciPer n m u, Nat.mod_lt _ (ducciPer_pos n m u), ?_⟩
      rw [ducciPer_eq_minimalPeriod]
      exact Function.iterate_mod_minimalPeriod_eq
    · rintro ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
  have hinj : Set.InjOn (fun k : ℕ ↦ f^[k] x₀) (Set.Iio (ducciPer n m u)) := by
    rw [ducciPer_eq_minimalPeriod]
    exact Function.iterate_injOn_Iio_minimalPeriod
  rw [hcyc, Set.InjOn.ncard_image hinj]
  have hset : Set.Iio (ducciPer n m u) = (Finset.range (ducciPer n m u) : Set ℕ) := by
    ext k
    simp
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

/-- Shifting a tuple cyclically does not increase its Ducci length. -/
theorem ducciLen_shiftHom_le (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciLen n m (shiftHom n (ZMod m) u) ≤ ducciLen n m u := by
  refine ducciLen_le_of_iterate_mem_periodicPts ?_
  have hcomm := (commute_ducciHom_shiftHom n (ZMod m)).iterate_left (ducciLen n m u)
  rw [hcomm u]
  exact (commute_ducciHom_shiftHom n (ZMod m)).symm.mapsTo_periodicPts
    (iterate_ducciLen_mem_periodicPts n m u)

/-- Shifting a tuple cyclically preserves its Ducci length. -/
theorem ducciLen_shiftHom (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciLen n m (shiftHom n (ZMod m) u) = ducciLen n m u := by
  refine le_antisymm (ducciLen_shiftHom_le n m u) ?_
  refine ducciLen_le_of_iterate_mem_periodicPts ?_
  have hmem := iterate_ducciLen_mem_periodicPts n m (shiftHom n (ZMod m) u)
  have hcomm := (commute_ducciHom_shiftHom n (ZMod m)).iterate_left
    (ducciLen n m (shiftHom n (ZMod m) u))
  rw [hcomm u] at hmem
  have hsem : Function.Semiconj (shiftEquiv n (ZMod m)).symm
      (ducciHom n (ZMod m)) (ducciHom n (ZMod m)) :=
    (commute_ducciHom_shiftEquiv_symm n (ZMod m)).symm
  have hres := hsem.mapsTo_periodicPts hmem
  change (shiftEquiv n (ZMod m)).symm
      ((shiftEquiv n (ZMod m)) ((ducciHom n (ZMod m))^[ducciLen n m (shiftHom n (ZMod m) u)] u)) ∈
    Function.periodicPts (ducciHom n (ZMod m)) at hres
  rwa [AddEquiv.symm_apply_apply] at hres

/-- Shifting a tuple cyclically preserves its Ducci period. -/
theorem ducciPer_shiftHom (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciPer n m (shiftHom n (ZMod m) u) = ducciPer n m u := by
  have hinj : Function.Injective (shiftHom n (ZMod m)) := (shiftEquiv n (ZMod m)).injective
  have heq_iff : ∀ α β : ℕ,
      (ducciHom n (ZMod m))^[α + β] (shiftHom n (ZMod m) u) =
        (ducciHom n (ZMod m))^[α] (shiftHom n (ZMod m) u) ↔
      (ducciHom n (ZMod m))^[α + β] u = (ducciHom n (ZMod m))^[α] u := by
    intro α β
    have h1 := (commute_ducciHom_shiftHom n (ZMod m)).iterate_left (α + β) u
    have h2 := (commute_ducciHom_shiftHom n (ZMod m)).iterate_left α u
    rw [h1, h2]
    exact hinj.eq_iff
  simp only [ducciPer_def]
  exact @Nat.find_congr' _ _ (fun _ ↦ Classical.propDecidable _)
    (fun _ ↦ Classical.propDecidable _) _ _ fun {β} ↦ by simp only [heq_iff]

/-- A Ducci sequence vanishes if its Ducci cycle is `{0}`. -/
def Vanishes (n m : ℕ) [NeZero n] (u : Fin n → ZMod m) : Prop :=
  ducciCycle n m u = {0}

/-- Definitional equality for `Ducci.Vanishes`. -/
lemma vanishes_def (n m : ℕ) [NeZero n] (u : Fin n → ZMod m) :
    Vanishes n m u = (ducciCycle n m u = {0}) :=
  rfl

/-- Simp characterization of `Ducci.Vanishes`. -/
@[simp, grind =]
lemma vanishes_iff {n m : ℕ} [NeZero n] {u : Fin n → ZMod m} :
    Vanishes n m u ↔ ducciCycle n m u = {0} :=
  Iff.rfl

/-- For $m \ne 0$, a Ducci sequence vanishes if and only if its period equals $1$. -/
theorem vanishes_iff_ducciPer_eq_one {n m : ℕ} [NeZero n] [NeZero m] {u : Fin n → ZMod m} :
    Vanishes n m u ↔ ducciPer n m u = 1 := by
  constructor
  · intro h
    rw [← ncard_ducciCycle_eq_ducciPer, vanishes_iff.mp h, Set.ncard_singleton]
  · intro h
    rw [ducciPer_eq_minimalPeriod, Function.minimalPeriod_eq_one_iff_isFixedPt,
      isFixedPt_ducciHom_iff_eq_zero] at h
    rw [vanishes_iff, ducciCycle_eq_periodicOrbit]
    ext v
    have h0 : (0 : Fin n → ZMod m) ∈ Function.periodicPts (ducciHom n (ZMod m)) :=
      ⟨1, Nat.zero_lt_one, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩
    change (v ∈ Function.periodicOrbit (ducciHom n (ZMod m))
      ((ducciHom n (ZMod m))^[ducciLen n m u] u)) ↔ _
    rw [h, Function.mem_periodicOrbit_iff h0, Set.mem_singleton_iff]
    simp [eq_comm]

private lemma iterate_eq_zero_of_le_of_iterate_eq_zero {n m : ℕ} [NeZero n]
    {u : Fin n → ZMod m} {a b : ℕ} (hab : a ≤ b) (ha : (ducciHom n (ZMod m))^[a] u = 0) :
    (ducciHom n (ZMod m))^[b] u = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_comm, Function.iterate_add_apply, ha, iterate_map_zero]

/-- A Ducci sequence vanishes if and only if some forward iterate equals $0$. -/
theorem vanishes_iff_exists_iterate_eq_zero {n m : ℕ} [NeZero n] {u : Fin n → ZMod m} :
    Vanishes n m u ↔ ∃ α : ℕ, (ducciHom n (ZMod m))^[α] u = 0 := by
  rw [vanishes_iff]
  constructor
  · intro h
    have h0 : (0 : Fin n → ZMod m) ∈ ducciCycle n m u := by
      rw [h]
      exact Set.mem_singleton 0
    rcases mem_ducciCycle_iff.mp h0 with ⟨α, _, _, _, hα⟩
    exact ⟨α, hα.symm⟩
  · rintro ⟨α, hα⟩
    ext v
    rw [mem_ducciCycle_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨γ, β, hβ, h1, rfl⟩
      have hmul : ∀ k : ℕ,
          (ducciHom n (ZMod m))^[γ + k * β] u = (ducciHom n (ZMod m))^[γ] u := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, ← Nat.add_assoc, ← ih, Nat.add_assoc, Nat.add_comm (k * β) β,
            ← Nat.add_assoc, Nat.add_comm (γ + β) (k * β), Function.iterate_add_apply,
            ← h1, ← Function.iterate_add_apply, Nat.add_comm]
      have hge : α ≤ γ + α * β :=
        le_trans (Nat.le_mul_of_pos_right α hβ) (Nat.le_add_left _ γ)
      rw [← hmul α]
      exact iterate_eq_zero_of_le_of_iterate_eq_zero hge hα
    · rintro rfl
      refine ⟨α, 1, Nat.zero_lt_one, ?_, hα.symm⟩
      rw [Function.iterate_succ_apply', hα, map_zero]

/-- If $D^r(u) = 0$ (with $m \ne 0$), then $\mathrm{Len}(u) \le r$. -/
theorem ducciLen_le_of_iterate_eq_zero {n m : ℕ} [NeZero n] [NeZero m] {u : Fin n → ZMod m}
    {r : ℕ} (hr : (ducciHom n (ZMod m))^[r] u = 0) :
    ducciLen n m u ≤ r := by
  refine ducciLen_le_of_iterate_mem_periodicPts ?_
  refine ⟨1, Nat.zero_lt_one, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one, hr, map_zero]

/-- If $u$ vanishes (with $m \ne 0$), then $D^{\mathrm{Len}(u)}(u) = 0$. -/
theorem iterate_ducciLen_eq_zero_of_vanishes {n m : ℕ} [NeZero n] [NeZero m]
    {u : Fin n → ZMod m} (hu : Vanishes n m u) :
    (ducciHom n (ZMod m))^[ducciLen n m u] u = 0 := by
  have hmem : (ducciHom n (ZMod m))^[ducciLen n m u] u ∈ ducciCycle n m u :=
    mem_ducciCycle_iff_exists_iterate_mem_periodicPts.mpr
      ⟨ducciLen n m u, iterate_ducciLen_mem_periodicPts n m u, rfl⟩
  rw [vanishes_iff.mp hu, Set.mem_singleton_iff] at hmem
  exact hmem

/-- For $m \ne 0$, if $r$ is the least index with $D^r(u) = 0$, then $\mathrm{Len}(u) = r$. -/
theorem ducciLen_eq_of_iterate_eq_zero {n m : ℕ} [NeZero n] [NeZero m] {u : Fin n → ZMod m}
    {r : ℕ} (hr : (ducciHom n (ZMod m))^[r] u = 0)
    (hmin : ∀ k < r, (ducciHom n (ZMod m))^[k] u ≠ 0) :
    ducciLen n m u = r := by
  refine le_antisymm (ducciLen_le_of_iterate_eq_zero hr) ?_
  by_contra hlt
  push Not at hlt
  have hvan : Vanishes n m u := vanishes_iff_exists_iterate_eq_zero.mpr ⟨r, hr⟩
  exact hmin (ducciLen n m u) hlt (iterate_ducciLen_eq_zero_of_vanishes hvan)

/-- For $m \ne 0$, if $D^{r+1}(u) = 0$ and $D^r(u) \ne 0$, then $\mathrm{Len}(u) = r + 1$. -/
theorem ducciLen_eq_of_iterate_succ_eq_zero {n m : ℕ} [NeZero n] [NeZero m]
    {u : Fin n → ZMod m} {r : ℕ} (hr : (ducciHom n (ZMod m))^[r + 1] u = 0)
    (hprev : (ducciHom n (ZMod m))^[r] u ≠ 0) :
    ducciLen n m u = r + 1 := by
  refine ducciLen_eq_of_iterate_eq_zero hr fun k hk hk0 ↦ hprev ?_
  exact iterate_eq_zero_of_le_of_iterate_eq_zero (Nat.lt_succ_iff.mp hk) hk0

/-- The set $K(\mathbb{Z}_m^n)$ of all tuples in $\mathbb{Z}_m^n$ lying in some Ducci cycle. -/
def ducciCycleSet (n m : ℕ) [NeZero n] : Set (Fin n → ZMod m) :=
  {v | ∃ u, v ∈ ducciCycle n m u}

/-- Definitional equality for `Ducci.ducciCycleSet`. -/
lemma ducciCycleSet_def (n m : ℕ) [NeZero n] :
    ducciCycleSet n m = {v | ∃ u, v ∈ ducciCycle n m u} :=
  rfl

/-- Simp characterization of membership in `Ducci.ducciCycleSet`. -/
@[simp, grind =]
lemma mem_ducciCycleSet_iff {n m : ℕ} [NeZero n] {v : Fin n → ZMod m} :
    v ∈ ducciCycleSet n m ↔ ∃ u, v ∈ ducciCycle n m u :=
  Iff.rfl

/-- A tuple lies in $K(\mathbb{Z}_m^n)$ if and only if it is a periodic point of
`Ducci.ducciHom`. -/
theorem mem_ducciCycleSet_iff_mem_periodicPts {n m : ℕ} [NeZero n] {v : Fin n → ZMod m} :
    v ∈ ducciCycleSet n m ↔ v ∈ Function.periodicPts (ducciHom n (ZMod m)) := by
  constructor
  · rintro ⟨u, hu⟩
    rcases mem_ducciCycle_iff_exists_iterate_mem_periodicPts.mp hu with ⟨α, hα, rfl⟩
    exact hα
  · intro hv
    exact ⟨v, mem_ducciCycle_iff_exists_iterate_mem_periodicPts.mpr ⟨0, hv, rfl⟩⟩

/-- Set equality identifying $K(\mathbb{Z}_m^n)$ with `Function.periodicPts` of
`Ducci.ducciHom`. -/
theorem ducciCycleSet_eq_periodicPts (n m : ℕ) [NeZero n] :
    ducciCycleSet n m = Function.periodicPts (ducciHom n (ZMod m)) :=
  Set.ext fun _ ↦ mem_ducciCycleSet_iff_mem_periodicPts

/-- The length $L_m(n) = \mathrm{Len}(0, \dots, 0, 1)$ of the basic Ducci sequence in
$\mathbb{Z}_m^n$. -/
noncomputable def ducciMaxLen (n m : ℕ) [NeZero n] [NeZero m] : ℕ :=
  ducciLen n m (basicTuple n (ZMod m))

/-- Definitional equality for `Ducci.ducciMaxLen`. -/
lemma ducciMaxLen_def (n m : ℕ) [NeZero n] [NeZero m] :
    ducciMaxLen n m = ducciLen n m (basicTuple n (ZMod m)) :=
  rfl

/-- The period $P_m(n) = \mathrm{Per}(0, \dots, 0, 1)$ of the basic Ducci sequence in
$\mathbb{Z}_m^n$. -/
noncomputable def ducciMaxPer (n m : ℕ) [NeZero n] [NeZero m] : ℕ :=
  ducciPer n m (basicTuple n (ZMod m))

/-- Definitional equality for `Ducci.ducciMaxPer`. -/
lemma ducciMaxPer_def (n m : ℕ) [NeZero n] [NeZero m] :
    ducciMaxPer n m = ducciPer n m (basicTuple n (ZMod m)) :=
  rfl

end Dynamics

section Coeffs

/-- The universal basic Ducci coefficient $a_{r,s} \in \mathbb{N}$ for $r \ge 0$ and
$s \in \mathbb{Z}/n\mathbb{Z}$, defined so that $D^r(0, \dots, 0, 1) =
(a_{r,n}, a_{r,n-1}, \dots, a_{r,1})$ over $\mathbb{N}$. -/
def ducciCoeff (n : ℕ) [NeZero n] (r : ℕ) (s : ZMod n) : ℕ :=
  ((ducciHom n ℕ)^[r] (basicTuple n ℕ)) ⟨(-s).val, ZMod.val_lt _⟩

/-- Definitional equality for `Ducci.ducciCoeff`. -/
lemma ducciCoeff_def (n : ℕ) [NeZero n] (r : ℕ) (s : ZMod n) :
    ducciCoeff n r s = ((ducciHom n ℕ)^[r] (basicTuple n ℕ)) ⟨(-s).val, ZMod.val_lt _⟩ :=
  rfl

private lemma neg_val_fin_eq_neg_one_iff {n : ℕ} [NeZero n] (s : ZMod n) :
    (⟨(-s).val, ZMod.val_lt _⟩ : Fin n) = -1 ↔ s = 1 := by
  have hcast :
      ((⟨(-s).val, ZMod.val_lt _⟩ : Fin n).val : ZMod n) =
        ((-1 : Fin n).val : ZMod n) ↔ (⟨(-s).val, ZMod.val_lt _⟩ : Fin n) = -1 := by
    constructor
    · intro h
      have hval : ((-s).val : ℕ) = (-1 : Fin n).val := by
        have hlt1 : (-s).val < n := ZMod.val_lt _
        have hlt2 : (-1 : Fin n).val < n := (-1 : Fin n).isLt
        have h1 := congrArg ZMod.val h
        simpa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] using h1
      exact Fin.ext hval
    · intro h
      rw [h]
  rw [← hcast]
  have h1 : ((-s).val : ZMod n) = -s := ZMod.natCast_zmod_val _
  have h2 : ((-1 : Fin n).val : ZMod n) = -1 := by
    rcases n with _ | n
    · exact (NeZero.ne 0 rfl).elim
    · exact Fin.cast_val_eq_self (-1 : Fin (n + 1))
  dsimp only
  rw [h1, h2, neg_inj]

/-- Initial condition for `Ducci.ducciCoeff`: $a_{0,s} = 1$ if $s = 1$ and $0$ otherwise. -/
@[simp, grind =]
lemma ducciCoeff_zero {n : ℕ} [NeZero n] (s : ZMod n) :
    ducciCoeff n 0 s = if s = 1 then 1 else 0 := by
  rw [ducciCoeff_def, Function.iterate_zero_apply, basicTuple_apply]
  simp [neg_val_fin_eq_neg_one_iff]

private lemma neg_val_fin_add_one {n : ℕ} [NeZero n] (s : ZMod n) :
    (⟨(-s).val, ZMod.val_lt _⟩ : Fin n) + 1 = ⟨(-(s - 1)).val, ZMod.val_lt _⟩ := by
  rcases n with _ | n
  · exact (NeZero.ne 0 rfl).elim
  · ext
    have hsub : (-(s - 1) : ZMod (n + 1)) = -s + 1 := by
      rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_comm (1 : ZMod (n + 1))]
    rw [hsub]
    rfl

/-- Recurrence relation for `Ducci.ducciCoeff`: $a_{r+1,s} = a_{r,s} + a_{r,s-1}$. -/
theorem ducciCoeff_succ {n : ℕ} [NeZero n] (r : ℕ) (s : ZMod n) :
    ducciCoeff n (r + 1) s = ducciCoeff n r s + ducciCoeff n r (s - 1) := by
  rw [ducciCoeff_def, Function.iterate_succ_apply', ducciHom_apply, neg_val_fin_add_one]
  rfl

/-- Coordinatewise formula for iterates of `Ducci.ducciHom` on `Ducci.basicTuple` in
$\mathbb{Z}_m^n$ in terms of `Ducci.ducciCoeff`. -/
theorem ducciIterate_basicTuple_apply {n m : ℕ} [NeZero n] (r : ℕ) (i : Fin n) :
    ((ducciHom n (ZMod m))^[r] (basicTuple n (ZMod m))) i =
      (ducciCoeff n r (-(i.val : ZMod n)) : ZMod m) := by
  have hinit : (fun j : Fin n ↦ (basicTuple n ℕ j : ZMod m)) = basicTuple n (ZMod m) := by
    ext j
    simp [basicTuple_apply]
  have hiter := ducciHom_iterate_map_natCast n m r (basicTuple n ℕ)
  rw [hinit] at hiter
  have hi := congrFun hiter i
  rw [hi, ducciCoeff_def]
  have hidx : (⟨(-(-(i.val : ZMod n))).val, ZMod.val_lt _⟩ : Fin n) = i := by
    ext
    simp [ZMod.val_natCast_of_lt i.isLt]
  rw [hidx]

/-- Variant of `Ducci.ducciIterate_basicTuple_apply` indexed by $s \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem ducciIterate_basicTuple_neg_val {n m : ℕ} [NeZero n] (r : ℕ) (s : ZMod n) :
    ((ducciHom n (ZMod m))^[r] (basicTuple n (ZMod m))) ⟨(-s).val, ZMod.val_lt _⟩ =
      (ducciCoeff n r s : ZMod m) := by
  rw [ducciIterate_basicTuple_apply, ZMod.natCast_zmod_val, neg_neg]

end Coeffs

end Ducci
