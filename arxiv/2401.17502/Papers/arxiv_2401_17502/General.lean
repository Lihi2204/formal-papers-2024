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

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Papers.arxiv_2401_17502.Defs

import Mathlib.Data.Nat.Choose.Sum

/-!
# General Ducci Theory on $\mathbb{Z}_m^n$

This module formalizes the general results (for arbitrary length $n \ge 1$ and modulus $m$) from
Sections 1–3 of Mark L. Lewis and Shannon M. Tefft, *The Period of Ducci Cycles on
$\mathbb{Z}_{2^l}$ for Tuples of Length $2^k$* (`main.tex`,
`arXiv:2401.17502`, August 2024).

## Main declarations

- **Cycle subgroup**:
  `Ducci.ducciHom_iterate_add`, `Ducci.ducciHom_iterate_neg`, `Ducci.ducciHom_iterate_sum`,
  `Ducci.ducciCycleSubgroup`, `Ducci.coe_ducciCycleSubgroup`, `Ducci.mem_ducciCycleSubgroup_iff`,
  `Ducci.mem_ducciCycleSubgroup_iff_mem_periodicPts`, `Ducci.smul_mem_ducciCycleSubgroup`,
  `Ducci.shiftHom_mem_ducciCycleSubgroup`, `Ducci.shiftHom_iterate_mem_ducciCycleSubgroup`.
- **Breuer's Lemma 1 and vanishing criteria**:
  `Ducci.ducciLen_le_ducciMaxLen`, `Ducci.ducciPer_dvd_ducciMaxPer`,
  `Ducci.iterate_eq_zero_of_iterate_basicTuple_eq_zero`,
  `Ducci.vanishes_forall_of_vanishes_basicTuple`,
  `Ducci.ducciCycleSubgroup_eq_bot_of_vanishes_basicTuple`,
  `Ducci.ducciCycleSubgroup_eq_bot_iff_forall_vanishes`.
- **Predecessors for even tuple length**:
  `Ducci.altShift`, `Ducci.altShift_def`, `Ducci.altShift_apply`, `Ducci.altShift_zero`,
  `Ducci.altShift_left_injective`, `Ducci.ducciHom_altShift_eq`,
  `Ducci.altShift_predecessors_eq_range`, `Ducci.predecessors_eq_range_altShift`,
  `Ducci.ncard_predecessors_eq`.
- **General $a_{r,s}$ theory and monoid-algebra bridge**:
  `Ducci.ducciGen`, `Ducci.ducciGen_def`, `Ducci.coeff_ducciGen`, `Ducci.coeff_mul_ducciGen`,
  `Ducci.ducciCoeff_eq_coeff_ducciGen_pow`, `Ducci.cast_ducciCoeff_eq_coeff_ducciGen_pow`,
  `Ducci.ducciGen_pow_eq_sum`, `Ducci.ducciCoeff_eq_sum_choose`, `Ducci.ducciIterate_apply`,
  `Ducci.ducciIterate_apply_zero`, `Ducci.ducciCoeff_natCast_add_one_eq_choose_of_lt`,
  `Ducci.ducciCoeff_eq_choose_of_lt`, `Ducci.ducciCoeff_add`, `Ducci.ducciCoeff_self_eq`,
  `Ducci.ducciCoeff_symm`.

## Source correspondence

- Section 1 (`\label{introduction}`, lines 72–79 & 91–94) and Section 3
  (`\label{Findings_General}`, lines 231–257): `Ducci.ducciHom_iterate_add`,
  `Ducci.ducciCycleSubgroup`, `Ducci.mem_ducciCycleSubgroup_iff`,
  `Ducci.ducciLen_le_ducciMaxLen`, `Ducci.ducciPer_dvd_ducciMaxPer`,
  `Ducci.iterate_eq_zero_of_iterate_basicTuple_eq_zero`,
  `Ducci.vanishes_forall_of_vanishes_basicTuple`,
  `Ducci.ducciCycleSubgroup_eq_bot_of_vanishes_basicTuple`.
- Section 2 (`\label{Background}`, lines 202–229): `Ducci.altShift`, `Ducci.ducciHom_altShift_eq`,
  `Ducci.predecessors_eq_range_altShift`, `Ducci.ncard_predecessors_eq`,
  `Ducci.smul_mem_ducciCycleSubgroup`, `Ducci.shiftHom_mem_ducciCycleSubgroup`,
  `Ducci.shiftHom_iterate_mem_ducciCycleSubgroup`.
- Section 3 (`\label{Findings_General}`, lines 258–381): `Ducci.ducciGen`,
  `Ducci.ducciCoeff_eq_coeff_ducciGen_pow`, `Ducci.ducciGen_pow_eq_sum`,
  `Ducci.ducciIterate_apply`, `Ducci.ducciIterate_apply_zero`,
  `Ducci.ducciCoeff_eq_choose_of_lt`, `Ducci.ducciCoeff_add`, `Ducci.ducciCoeff_self_eq`,
  `Ducci.ducciCoeff_symm`.

## Formalization Notes

- Corollary after `\label{BigCoeffThm}` (`main.tex`, lines 340–346): writes $a_{n,1}$ on the
  left-hand side while the right-hand side depends on $s$; the intended left-hand side is
  $a_{n,s}$ (`Ducci.ducciCoeff_self_eq`).
- Section 3 (`main.tex`, line 264): describes $a_{r,s}$ as the coefficient on $x_{s-i+1}$ in
  the $i$-th coordinate of $D^r(x_1,\dots,x_n)$, whereas line 263 gives $\sum_{s=1}^n x_s
  a_{r,s-i+1}$, so $a_{r,s}$ is the coefficient of $x_{s+i-1}$ (`Ducci.ducciIterate_apply`).
-/

@[expose] public section

namespace Ducci

section CycleSubgroup

/-- Iterates of `Ducci.ducciHom` preserve addition. -/
theorem ducciHom_iterate_add {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A]
    (r : ℕ) (x y : Fin n → A) :
    (ducciHom n A)^[r] (x + y) = (ducciHom n A)^[r] x + (ducciHom n A)^[r] y := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Function.iterate_succ_apply', ih, map_add]

/-- Over an additive commutative group, iterates of `Ducci.ducciHom` preserve negation. -/
theorem ducciHom_iterate_neg {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]
    (r : ℕ) (x : Fin n → A) :
    (ducciHom n A)^[r] (-x) = -(ducciHom n A)^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Function.iterate_succ_apply', ih, map_neg]

/-- Iterates of `Ducci.ducciHom` commute with finite sums. -/
theorem ducciHom_iterate_sum {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A]
    {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → Fin n → A) :
    (ducciHom n A)^[r] (∑ j ∈ s, f j) = ∑ j ∈ s, (ducciHom n A)^[r] (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterate_map_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ducciHom_iterate_add, ih, Finset.sum_insert hj]

/-- The subgroup $K(\mathbb{Z}_m^n)$ of all tuples in $\mathbb{Z}_m^n$ lying in some Ducci
cycle. -/
def ducciCycleSubgroup (n m : ℕ) [NeZero n] : AddSubgroup (Fin n → ZMod m) where
  carrier := ducciCycleSet n m
  zero_mem' := by
    rw [mem_ducciCycleSet_iff_mem_periodicPts]
    exact ⟨1, Nat.zero_lt_one, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩
  add_mem' {x y} hx hy := by
    rw [mem_ducciCycleSet_iff_mem_periodicPts] at hx hy ⊢
    rcases hx with ⟨a, ha_pos, ha_per⟩
    rcases hy with ⟨b, hb_pos, hb_per⟩
    refine ⟨a * b, Nat.mul_pos ha_pos hb_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ducciHom_iterate_add,
      (ha_per.mul_const b).eq, (hb_per.const_mul a).eq]
  neg_mem' {x} hx := by
    rw [mem_ducciCycleSet_iff_mem_periodicPts] at hx ⊢
    rcases hx with ⟨a, ha_pos, ha_per⟩
    refine ⟨a, ha_pos, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ducciHom_iterate_neg, ha_per.eq]

/-- Underlying carrier set of `Ducci.ducciCycleSubgroup`. -/
lemma coe_ducciCycleSubgroup (n m : ℕ) [NeZero n] :
    (ducciCycleSubgroup n m : Set (Fin n → ZMod m)) = ducciCycleSet n m :=
  rfl

/-- Membership in `Ducci.ducciCycleSubgroup` is equivalent to membership in
`Ducci.ducciCycleSet`. -/
@[simp, grind =]
lemma mem_ducciCycleSubgroup_iff {n m : ℕ} [NeZero n] {v : Fin n → ZMod m} :
    v ∈ ducciCycleSubgroup n m ↔ v ∈ ducciCycleSet n m :=
  Iff.rfl

/-- A tuple belongs to `Ducci.ducciCycleSubgroup` if and only if it is a periodic point of
`Ducci.ducciHom`. -/
theorem mem_ducciCycleSubgroup_iff_mem_periodicPts {n m : ℕ} [NeZero n]
    {v : Fin n → ZMod m} :
    v ∈ ducciCycleSubgroup n m ↔ v ∈ Function.periodicPts (ducciHom n (ZMod m)) :=
  mem_ducciCycleSet_iff_mem_periodicPts

/-- The cycle subgroup $K(\mathbb{Z}_m^n)$ is closed under any distributive scalar action on
$\mathbb{Z}_m$ (in particular, scalar multiplication by $\mathbb{Z}_m$). -/
theorem smul_mem_ducciCycleSubgroup {n m : ℕ} [NeZero n] {R : Type*}
    [DistribSMul R (ZMod m)] (c : R) {v : Fin n → ZMod m}
    (hv : v ∈ ducciCycleSubgroup n m) :
    c • v ∈ ducciCycleSubgroup n m := by
  rw [mem_ducciCycleSubgroup_iff_mem_periodicPts] at hv ⊢
  rcases hv with ⟨a, ha_pos, ha_per⟩
  refine ⟨a, ha_pos, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ducciHom_iterate_smul, ha_per.eq]

/-- The cycle subgroup $K(\mathbb{Z}_m^n)$ is invariant under the cyclic shift
`Ducci.shiftHom`. -/
theorem shiftHom_mem_ducciCycleSubgroup {n m : ℕ} [NeZero n] {v : Fin n → ZMod m}
    (hv : v ∈ ducciCycleSubgroup n m) :
    shiftHom n (ZMod m) v ∈ ducciCycleSubgroup n m := by
  rw [mem_ducciCycleSubgroup_iff_mem_periodicPts] at hv ⊢
  exact (commute_ducciHom_shiftHom n (ZMod m)).symm.mapsTo_periodicPts hv

/-- The cycle subgroup $K(\mathbb{Z}_m^n)$ is invariant under all iterates of
`Ducci.shiftHom`. -/
theorem shiftHom_iterate_mem_ducciCycleSubgroup {n m : ℕ} [NeZero n] (β : ℕ)
    {v : Fin n → ZMod m} (hv : v ∈ ducciCycleSubgroup n m) :
    (shiftHom n (ZMod m))^[β] v ∈ ducciCycleSubgroup n m := by
  induction β with
  | zero => exact hv
  | succ β ih =>
    rw [Function.iterate_succ_apply']
    exact shiftHom_mem_ducciCycleSubgroup ih

end CycleSubgroup

section BreuerLemma

private lemma ducciHom_iterate_eq_sum_basicTuple {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (r : ℕ) (u : Fin n → R) :
    (ducciHom n R)^[r] u =
      ∑ s : Fin n, u s •
        ((shiftEquiv n R).symm^[s.val + 1] ((ducciHom n R)^[r] (basicTuple n R))) := by
  conv_lhs => rw [eq_sum_shiftEquiv_symm_basicTuple u]
  rw [ducciHom_iterate_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ducciHom_iterate_smul,
    ((commute_ducciHom_shiftEquiv_symm n R).iterate_left r).iterate_right (s.val + 1)]

private lemma ducciHom_iterate_ducciMaxLen_add_ducciMaxPer (n m : ℕ) [NeZero n] [NeZero m]
    (u : Fin n → ZMod m) :
    (ducciHom n (ZMod m))^[ducciMaxLen n m + ducciMaxPer n m] u =
      (ducciHom n (ZMod m))^[ducciMaxLen n m] u := by
  have he :
      (ducciHom n (ZMod m))^[ducciMaxLen n m + ducciMaxPer n m] (basicTuple n (ZMod m)) =
        (ducciHom n (ZMod m))^[ducciMaxLen n m] (basicTuple n (ZMod m)) := by
    rw [ducciMaxLen_def, ducciMaxPer_def, Nat.add_comm, Function.iterate_add_apply,
      ducciPer_eq_minimalPeriod, Function.iterate_minimalPeriod]
  rw [ducciHom_iterate_eq_sum_basicTuple (ducciMaxLen n m + ducciMaxPer n m) u,
    ducciHom_iterate_eq_sum_basicTuple (ducciMaxLen n m) u, he]

/-- Breuer's Lemma 1 (length bound): every tuple in $\mathbb{Z}_m^n$ ($m \ne 0$) enters its
Ducci cycle in at most $L_m(n)$ steps. -/
theorem ducciLen_le_ducciMaxLen (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciLen n m u ≤ ducciMaxLen n m := by
  refine ducciLen_le_of_iterate_mem_periodicPts ?_
  refine ⟨ducciMaxPer n m, ?_, ?_⟩
  · rw [ducciMaxPer_def]
    exact ducciPer_pos n m (basicTuple n (ZMod m))
  · rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
      Nat.add_comm]
    exact ducciHom_iterate_ducciMaxLen_add_ducciMaxPer n m u

/-- Breuer's Lemma 1 (period divisibility): for every tuple $u \in \mathbb{Z}_m^n$ ($m \ne 0$),
$\mathrm{Per}(u) \mid P_m(n)$. -/
theorem ducciPer_dvd_ducciMaxPer (n m : ℕ) [NeZero n] [NeZero m] (u : Fin n → ZMod m) :
    ducciPer n m u ∣ ducciMaxPer n m := by
  set f := ducciHom n (ZMod m)
  have hle : ducciLen n m u ≤ ducciMaxLen n m := ducciLen_le_ducciMaxLen n m u
  have hper_max :
      Function.IsPeriodicPt f (ducciMaxPer n m)
        (f^[ducciMaxLen n m - ducciLen n m u] (f^[ducciLen n m u] u)) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle,
      Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, Nat.add_comm]
    exact ducciHom_iterate_ducciMaxLen_add_ducciMaxPer n m u
  have hper_len : Function.IsPeriodicPt f (ducciMaxPer n m) (f^[ducciLen n m u] u) :=
    Function.isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate
      (iterate_ducciLen_mem_periodicPts n m u) hper_max
  rw [ducciPer_eq_minimalPeriod]
  exact hper_len.minimalPeriod_dvd

/-- If $r$ iterations of `Ducci.ducciHom` annihilate `Ducci.basicTuple`, then $r$ iterations
annihilate every tuple $u \in R^n$. -/
theorem iterate_eq_zero_of_iterate_basicTuple_eq_zero {n : ℕ} [NeZero n] {R : Type*}
    [Semiring R] {r : ℕ} (hr : (ducciHom n R)^[r] (basicTuple n R) = 0) (u : Fin n → R) :
    (ducciHom n R)^[r] u = 0 := by
  rw [ducciHom_iterate_eq_sum_basicTuple, hr]
  simp [iterate_map_zero]

/-- If the basic Ducci sequence in $\mathbb{Z}_m^n$ vanishes, then every Ducci sequence in
$\mathbb{Z}_m^n$ vanishes. -/
theorem vanishes_forall_of_vanishes_basicTuple {n m : ℕ} [NeZero n]
    (h : Vanishes n m (basicTuple n (ZMod m))) (u : Fin n → ZMod m) :
    Vanishes n m u := by
  obtain ⟨r, hr⟩ := vanishes_iff_exists_iterate_eq_zero.mp h
  exact vanishes_iff_exists_iterate_eq_zero.mpr
    ⟨r, iterate_eq_zero_of_iterate_basicTuple_eq_zero hr u⟩

/-- If the basic Ducci sequence in $\mathbb{Z}_m^n$ vanishes, then the cycle subgroup
$K(\mathbb{Z}_m^n)$ is trivial. -/
theorem ducciCycleSubgroup_eq_bot_of_vanishes_basicTuple {n m : ℕ} [NeZero n]
    (h : Vanishes n m (basicTuple n (ZMod m))) :
    ducciCycleSubgroup n m = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro v hv
  rcases mem_ducciCycleSet_iff.mp (mem_ducciCycleSubgroup_iff.mp hv) with ⟨u, hu⟩
  have hvan : Vanishes n m u := vanishes_forall_of_vanishes_basicTuple h u
  rw [vanishes_iff.mp hvan, Set.mem_singleton_iff] at hu
  exact hu

/-- For $m \ne 0$, the cycle subgroup $K(\mathbb{Z}_m^n)$ is trivial if and only if every
Ducci sequence in $\mathbb{Z}_m^n$ vanishes. -/
theorem ducciCycleSubgroup_eq_bot_iff_forall_vanishes (n m : ℕ) [NeZero n] [NeZero m] :
    ducciCycleSubgroup n m = ⊥ ↔ ∀ u : Fin n → ZMod m, Vanishes n m u := by
  constructor
  · intro hbot u
    rw [vanishes_iff]
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨?_, fun v hv ↦ ?_⟩
    · have hmem : (ducciHom n (ZMod m))^[ducciLen n m u] u ∈ ducciCycle n m u :=
        mem_ducciCycle_iff_exists_iterate_mem_periodicPts.mpr
          ⟨ducciLen n m u, iterate_ducciLen_mem_periodicPts n m u, rfl⟩
      have hsub : (ducciHom n (ZMod m))^[ducciLen n m u] u ∈ ducciCycleSubgroup n m :=
        mem_ducciCycleSubgroup_iff.mpr (mem_ducciCycleSet_iff.mpr ⟨u, hmem⟩)
      rw [hbot, AddSubgroup.mem_bot] at hsub
      rwa [hsub] at hmem
    · have hsub : v ∈ ducciCycleSubgroup n m :=
        mem_ducciCycleSubgroup_iff.mpr (mem_ducciCycleSet_iff.mpr ⟨u, hv⟩)
      rwa [hbot, AddSubgroup.mem_bot] at hsub
  · intro hvan
    rw [AddSubgroup.eq_bot_iff_forall]
    intro v hv
    rcases mem_ducciCycleSet_iff.mp (mem_ducciCycleSubgroup_iff.mp hv) with ⟨u, hu⟩
    rw [vanishes_iff.mp (hvan u), Set.mem_singleton_iff] at hu
    exact hu

end BreuerLemma

section Predecessors

/-- Alternating coordinate shift $(y_0 + z, y_1 - z, y_2 + z, \dots)$ of a tuple $y \in A^n$
by $z \in A$. -/
def altShift (n : ℕ) {A : Type*} [AddCommGroup A] (z : A) (y : Fin n → A) : Fin n → A :=
  fun i ↦ y i + if Even i.val then z else -z

/-- Definitional equality for `Ducci.altShift`. -/
lemma altShift_def (n : ℕ) {A : Type*} [AddCommGroup A] (z : A) (y : Fin n → A) :
    altShift n z y = fun i ↦ y i + if Even i.val then z else -z :=
  rfl

/-- Coordinatewise evaluation of `Ducci.altShift`. -/
@[simp, grind =]
lemma altShift_apply {n : ℕ} {A : Type*} [AddCommGroup A] (z : A) (y : Fin n → A) (i : Fin n) :
    altShift n z y i = y i + if Even i.val then z else -z :=
  rfl

/-- Shifting by $0$ with `Ducci.altShift` is the identity. -/
@[simp]
lemma altShift_zero {n : ℕ} {A : Type*} [AddCommGroup A] (y : Fin n → A) :
    altShift n 0 y = y := by
  ext i
  simp [altShift_apply]

/-- For $n \ne 0$, `fun z ↦ altShift n z y` is injective. -/
lemma altShift_left_injective {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A] (y : Fin n → A) :
    Function.Injective (fun z : A ↦ altShift n z y) := by
  intro z₁ z₂ hz
  have h0 := congrFun hz 0
  simp only [altShift_apply, Fin.val_zero] at h0
  simpa using h0

private lemma even_fin_add_one_iff_not_even {n : ℕ} [NeZero n] (hn : Even n) (i : Fin n) :
    Even (i + 1 : Fin n).val ↔ ¬ Even i.val := by
  have hn_ge : 2 ≤ n := by
    rcases hn with ⟨k, rfl⟩
    have hk : k ≠ 0 := fun hk0 ↦ NeZero.ne (k + k) (by simp [hk0])
    omega
  have h1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval : (i + 1 : Fin n).val = (i.val + 1) % n := by
    rw [Fin.val_add, h1]
  rw [hval, even_iff_two_dvd, even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero,
    Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hn)]
  omega

/-- When $n$ is even ($n \ne 0$), `Ducci.altShift` preserves `Ducci.ducciHom`. -/
theorem ducciHom_altShift_eq {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]
    (hn : Even n) (z : A) (y : Fin n → A) :
    ducciHom n A (altShift n z y) = ducciHom n A y := by
  ext i
  simp only [ducciHom_apply, altShift_apply, even_fin_add_one_iff_not_even hn i]
  by_cases hi : Even i.val
  · simp only [hi, ↓reduceIte, not_true_eq_false]
    rw [add_add_add_comm, add_neg_cancel, add_zero]
  · simp only [hi, ↓reduceIte, not_false_eq_true]
    rw [add_add_add_comm, neg_add_cancel, add_zero]

private lemma altShift_eq_of_ducciHom_eq {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]
    {w y : Fin n → A} (hw : ducciHom n A w = ducciHom n A y) :
    w = altShift n (w 0 - y 0) y := by
  ext ⟨k, hk⟩
  induction k with
  | zero =>
    change w 0 = altShift n (w 0 - y 0) y 0
    simp [altShift_apply]
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have ih' : w ⟨k, hk'⟩ = altShift n (w 0 - y 0) y ⟨k, hk'⟩ := ih hk'
    have h1 : (1 : Fin n).val = 1 := by
      change 1 % n = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hsucc : (⟨k, hk'⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
      ext
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hk]
    have hD := congrFun hw ⟨k, hk'⟩
    simp only [ducciHom_apply, hsucc] at hD
    rw [ih', altShift_apply] at hD
    simp only [altShift_apply]
    by_cases hke : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hke
      simp only [hke, ↓reduceIte] at hD
      simp only [hk1, ↓reduceIte]
      rw [add_assoc] at hD
      rw [eq_neg_add_of_add_eq (add_left_cancel hD), add_comm]
    · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hke
      simp only [hke, ↓reduceIte] at hD
      simp only [hk1, ↓reduceIte]
      rw [add_assoc] at hD
      rw [eq_add_of_neg_add_eq (add_left_cancel hD), add_comm]

/-- Over any additive commutative group, if $n$ is even ($n \ne 0$) and $y$ is a predecessor of
$u$ under `Ducci.ducciHom`, then the set of predecessors of $u$ is the range of
`fun z ↦ altShift n z y`. -/
theorem altShift_predecessors_eq_range {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]
    (hn : Even n) {u y : Fin n → A} (hy : ducciHom n A y = u) :
    {w | ducciHom n A w = u} = Set.range (fun z : A ↦ altShift n z y) := by
  ext w
  rw [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hw
    exact ⟨w 0 - y 0, (altShift_eq_of_ducciHom_eq (hw.trans hy.symm)).symm⟩
  · rintro ⟨z, rfl⟩
    rw [ducciHom_altShift_eq hn, hy]

/-- If $n$ is even ($n \ne 0$) and $y \in \mathbb{Z}_m^n$ is a predecessor of $u$, then the set
of predecessors of $u$ in $\mathbb{Z}_m^n$ is the range of `fun z : ZMod m ↦ altShift n z y`. -/
theorem predecessors_eq_range_altShift {n m : ℕ} [NeZero n] (hn : Even n)
    {u y : Fin n → ZMod m} (hy : ducciHom n (ZMod m) y = u) :
    {w | ducciHom n (ZMod m) w = u} = Set.range (fun z : ZMod m ↦ altShift n z y) :=
  altShift_predecessors_eq_range hn hy

/-- If $n$ is even ($n \ne 0$) and $m \ne 0$, then every tuple $u \in \mathbb{Z}_m^n$ having at
least one predecessor has exactly $m$ predecessors. -/
theorem ncard_predecessors_eq {n m : ℕ} [NeZero n] [NeZero m] (hn : Even n)
    {u : Fin n → ZMod m} (hu : ∃ y, ducciHom n (ZMod m) y = u) :
    {w | ducciHom n (ZMod m) w = u}.ncard = m := by
  obtain ⟨y, hy⟩ := hu
  rw [predecessors_eq_range_altShift hn hy,
    Set.ncard_range_of_injective (altShift_left_injective y),
    Nat.card_eq_fintype_card, ZMod.card]

end Predecessors

section Coeffs

/-- The generating element $1 + X \in R[\mathbb{Z}/n\mathbb{Z}]$ representing the Ducci
operator $D = I + H$ in the additive monoid algebra over a semiring $R$. -/
noncomputable def ducciGen (n : ℕ) (R : Type*) [Semiring R] : AddMonoidAlgebra R (ZMod n) :=
  1 + AddMonoidAlgebra.single (1 : ZMod n) 1

/-- Definitional equality for `Ducci.ducciGen`. -/
lemma ducciGen_def (n : ℕ) (R : Type*) [Semiring R] :
    ducciGen n R = 1 + AddMonoidAlgebra.single (1 : ZMod n) 1 :=
  rfl

/-- Coefficient evaluation of `Ducci.ducciGen`. -/
@[simp, grind =]
lemma coeff_ducciGen {n : ℕ} {R : Type*} [Semiring R] (m : ZMod n) :
    (ducciGen n R).coeff m = (if m = 0 then (1 : R) else 0) + (if m = 1 then 1 else 0) := by
  classical
  rw [ducciGen_def, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.one_def]
  simp [Finsupp.single_apply, eq_comm]

/-- Multiplying an element of $R[\mathbb{Z}/n\mathbb{Z}]$ on the right by `Ducci.ducciGen`
computes the Ducci recurrence on coefficients. -/
lemma coeff_mul_ducciGen {n : ℕ} {R : Type*} [Semiring R]
    (f : AddMonoidAlgebra R (ZMod n)) (m : ZMod n) :
    (f * ducciGen n R).coeff m = f.coeff m + f.coeff (m - 1) := by
  rw [ducciGen_def, mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]

/-- The universal Ducci coefficient $a_{r,s}$ equals the coefficient of $s - 1$ in
`(ducciGen n ℕ) ^ r`. -/
theorem ducciCoeff_eq_coeff_ducciGen_pow {n : ℕ} [NeZero n] (r : ℕ) (s : ZMod n) :
    ducciCoeff n r s = ((ducciGen n ℕ) ^ r).coeff (s - 1) := by
  induction r generalizing s with
  | zero =>
    classical
    rw [ducciCoeff_zero, pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have hiff : (0 : ZMod n) = s - 1 ↔ s = 1 := by rw [eq_comm, sub_eq_zero]
    simp [hiff]
  | succ r ih =>
    rw [ducciCoeff_succ, pow_succ, coeff_mul_ducciGen, ih s, ih (s - 1)]

/-- Over any semiring $R$, `(ducciCoeff n r s : R)` equals the coefficient of $s - 1$ in
`(ducciGen n R) ^ r`. -/
theorem cast_ducciCoeff_eq_coeff_ducciGen_pow {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (r : ℕ) (s : ZMod n) :
    (ducciCoeff n r s : R) = ((ducciGen n R) ^ r).coeff (s - 1) := by
  induction r generalizing s with
  | zero =>
    classical
    rw [ducciCoeff_zero, pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    simp only [eq_comm (a := (0 : ZMod n)), sub_eq_zero]
    split_ifs <;> simp
  | succ r ih =>
    rw [ducciCoeff_succ, Nat.cast_add, pow_succ, coeff_mul_ducciGen, ih s, ih (s - 1)]

/-- Binomial expansion of `(ducciGen n R) ^ r` in $R[\mathbb{Z}/n\mathbb{Z}]$. -/
theorem ducciGen_pow_eq_sum (n r : ℕ) (R : Type*) [Semiring R] :
    (ducciGen n R) ^ r =
      ∑ k ∈ Finset.range (r + 1), AddMonoidAlgebra.single (k : ZMod n) (r.choose k : R) := by
  rw [ducciGen_def]
  have hcomm : Commute (AddMonoidAlgebra.single (1 : ZMod n) (1 : R)) 1 := Commute.one_right _
  rw [add_comm (1 : AddMonoidAlgebra R (ZMod n)), hcomm.add_pow r]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one,
    AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

/-- Explicit binomial-sum formula for `Ducci.ducciCoeff` for all $r \ge 0$. -/
theorem ducciCoeff_eq_sum_choose {n : ℕ} [NeZero n] (r : ℕ) (s : ZMod n) :
    ducciCoeff n r s =
      ∑ k ∈ Finset.range (r + 1), if (k : ZMod n) = s - 1 then r.choose k else 0 := by
  classical
  rw [ducciCoeff_eq_coeff_ducciGen_pow, ducciGen_pow_eq_sum, AddMonoidAlgebra.coeff_sum]
  simp [Finsupp.single_apply]

/-- For $r < n$ and $0 \le k < n$, $a_{r, k+1} = \binom{r}{k}$. -/
theorem ducciCoeff_natCast_add_one_eq_choose_of_lt {n r k : ℕ} [NeZero n]
    (hr : r < n) (hk : k < n) :
    ducciCoeff n r ((k + 1 : ℕ) : ZMod n) = r.choose k := by
  rw [ducciCoeff_eq_sum_choose]
  have hsub : ((k + 1 : ℕ) : ZMod n) - 1 = (k : ZMod n) := by
    push_cast
    ring
  rw [hsub]
  have hcongr : ∀ j ∈ Finset.range (r + 1),
      (if (j : ZMod n) = (k : ZMod n) then r.choose j else 0) =
        (if j = k then r.choose j else 0) := by
    intro j hj
    have hj_lt : j < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hr
    have hiff : (j : ZMod n) = (k : ZMod n) ↔ j = k := by
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        simpa [ZMod.val_natCast_of_lt hj_lt, ZMod.val_natCast_of_lt hk] using hv
      · rintro rfl
        rfl
    simp only [hiff]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  split_ifs with hkr
  · rfl
  · exact (Nat.choose_eq_zero_of_lt (lt_of_not_ge (fun h ↦ hkr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le h))))).symm

/-- For $r < n$ and $1 \le s \le n$, $a_{r,s} = \binom{r}{s-1}$. -/
theorem ducciCoeff_eq_choose_of_lt {n r s : ℕ} [NeZero n]
    (hr : r < n) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    ducciCoeff n r (s : ZMod n) = r.choose (s - 1) := by
  have hs : ((s - 1 + 1 : ℕ) : ZMod n) = (s : ZMod n) := by
    rw [Nat.sub_add_cancel hs1]
  rw [← hs]
  exact ducciCoeff_natCast_add_one_eq_choose_of_lt hr (by omega)

/-- Addition formula for universal Ducci coefficients:
$a_{r+t, s} = \sum_{i \in \mathbb{Z}/n\mathbb{Z}} a_{t,i} a_{r, s-i+1}$. -/
theorem ducciCoeff_add {n : ℕ} [NeZero n] (r t : ℕ) (s : ZMod n) :
    ducciCoeff n (r + t) s =
      ∑ i : ZMod n, ducciCoeff n t i * ducciCoeff n r (s - i + 1) := by
  rw [ducciCoeff_eq_coeff_ducciGen_pow, Nat.add_comm r t, pow_add,
    AddMonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun i ↦ ?_
  change ((ducciGen n ℕ) ^ t).coeff i * ((ducciGen n ℕ) ^ r).coeff (-i + (s - 1)) =
    ducciCoeff n t (i + 1) * ducciCoeff n r (s - (i + 1) + 1)
  rw [ducciCoeff_eq_coeff_ducciGen_pow, ducciCoeff_eq_coeff_ducciGen_pow]
  congr 2 <;> ring

/-- For $1 \le s \le n$, $a_{n,s} = 2$ if $s = 1$ and $a_{n,s} = \binom{n}{s-1}$ otherwise. -/
theorem ducciCoeff_self_eq {n s : ℕ} [NeZero n] (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    ducciCoeff n n (s : ZMod n) = if s = 1 then 2 else n.choose (s - 1) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hpred : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
  have hr : n - 1 < n := Nat.sub_lt hn_pos Nat.one_pos
  have hsucc := ducciCoeff_succ (n := n) (n - 1) (s : ZMod n)
  rw [hpred] at hsucc
  by_cases hs : s = 1
  · subst hs
    have hsub : ((1 : ℕ) : ZMod n) - 1 = (n : ZMod n) := by simp
    simp only [↓reduceIte]
    rw [hsucc, hsub,
      ducciCoeff_eq_choose_of_lt hr le_rfl (by omega),
      ducciCoeff_eq_choose_of_lt hr hn_pos le_rfl,
      Nat.sub_self, Nat.choose_zero_right, Nat.choose_self]
  · have hsub : (s : ZMod n) - 1 = ((s - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hs1, Nat.cast_one]
    rw [ite_eq_right hs, hsucc, hsub,
      ducciCoeff_eq_choose_of_lt hr hs1 hsn,
      ducciCoeff_eq_choose_of_lt hr (by omega) (by omega),
      show s - 1 - 1 = s - 2 by omega,
      show s - 1 = (s - 2) + 1 by omega,
      add_comm, ← Nat.choose_succ_succ (n - 1) (s - 2)]
    simp only [Nat.succ_eq_add_one, hpred]

/-- Coordinate formula for the $r$-th iterate of `Ducci.ducciHom` over any semiring $R$ in terms
of `Ducci.ducciCoeff`. -/
theorem ducciIterate_apply {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (r : ℕ) (x : Fin n → R) (i : Fin n) :
    ((ducciHom n R)^[r] x) i =
      ∑ s : ZMod n, (ducciCoeff n r s : R) *
        x ⟨(s + (i.val : ZMod n) - 1).val, ZMod.val_lt _⟩ := by
  induction r generalizing i with
  | zero =>
    rw [Function.iterate_zero_apply]
    have h1 : ∀ s : ZMod n, s ≠ 1 →
        (ducciCoeff n 0 s : R) * x ⟨(s + (i.val : ZMod n) - 1).val, ZMod.val_lt _⟩ = 0 := by
      intro s hs
      simp [ducciCoeff_zero, hs]
    rw [Finset.sum_eq_single 1 (fun s _ hs ↦ h1 s hs) (by simp)]
    have hv : ((1 : ZMod n) + (i.val : ZMod n) - 1).val = i.val := by
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt i.isLt]
    have hidx : (⟨((1 : ZMod n) + (i.val : ZMod n) - 1).val, ZMod.val_lt _⟩ : Fin n) = i :=
      Fin.ext hv
    rw [hidx, ducciCoeff_zero]
    simp only [↓reduceIte, Nat.cast_one, one_mul]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ducciHom_apply, ih i, ih (i + 1)]
    have hi1 : ((i + 1 : Fin n).val : ZMod n) = (i.val : ZMod n) + 1 := by
      by_cases hn1 : n = 1
      · subst hn1
        exact Subsingleton.elim _ _
      · have h1 : (1 : Fin n).val = 1 := by
          change 1 % n = 1
          exact Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)
        rw [Fin.val_add, h1]
        have hmod : (((i.val + 1) % n : ℕ) : ZMod n) = (i.val + 1 : ℕ) := by
          rw [ZMod.natCast_eq_natCast_iff]
          exact Nat.mod_modEq _ _
        rw [hmod, Nat.cast_add, Nat.cast_one]
    have hshift :
        (∑ s : ZMod n, (ducciCoeff n r s : R) *
          x ⟨(s + ((i + 1 : Fin n).val : ZMod n) - 1).val, ZMod.val_lt _⟩) =
        ∑ s : ZMod n, (ducciCoeff n r (s - 1) : R) *
          x ⟨(s + (i.val : ZMod n) - 1).val, ZMod.val_lt _⟩ := by
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun s ↦ ?_
      change (ducciCoeff n r s : R) *
          x ⟨(s + ((i + 1 : Fin n).val : ZMod n) - 1).val, _⟩ =
        (ducciCoeff n r ((s + 1) - 1) : R) *
          x ⟨((s + 1) + (i.val : ZMod n) - 1).val, _⟩
      rw [add_sub_cancel_right, hi1]
      have harg : s + ((i.val : ZMod n) + 1) - 1 = s + 1 + (i.val : ZMod n) - 1 := by ring
      rw [harg]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ducciCoeff_succ, Nat.cast_add, add_mul]

/-- First-coordinate formula for `((ducciHom n R)^[r] x) 0`: the universal coefficient
$a_{r,s}$ is the coefficient of $x_s$. -/
theorem ducciIterate_apply_zero {n : ℕ} [NeZero n] {R : Type*} [Semiring R]
    (r : ℕ) (x : Fin n → R) :
    ((ducciHom n R)^[r] x) 0 =
      ∑ s : ZMod n, (ducciCoeff n r s : R) * x ⟨(s - 1).val, ZMod.val_lt _⟩ := by
  simpa using ducciIterate_apply r x 0

/-- Reflection symmetry of universal Ducci coefficients: $a_{r,s} = a_{r, r - s + 2}$. -/
theorem ducciCoeff_symm {n : ℕ} [NeZero n] (r : ℕ) (s : ZMod n) :
    ducciCoeff n r s = ducciCoeff n r ((r : ZMod n) - s + 2) := by
  induction r generalizing s with
  | zero =>
    simp only [ducciCoeff_zero, Nat.cast_zero, zero_sub]
    have hiff : (-s + 2 : ZMod n) = 1 ↔ s = 1 := by
      constructor
      · intro h
        calc
          s = s + (-s + 2 - 1) := by rw [h, sub_self, add_zero]
          _ = 1 := by ring
      · rintro rfl
        ring
    simp [hiff]
  | succ r ih =>
    rw [ducciCoeff_succ, ih s, ih (s - 1)]
    have h1 : (r : ZMod n) - (s - 1) + 2 = ((r + 1 : ℕ) : ZMod n) - s + 2 := by
      push_cast
      ring
    have h2 : (r : ZMod n) - s + 2 = (((r + 1 : ℕ) : ZMod n) - s + 2) - 1 := by
      push_cast
      ring
    rw [h1, h2, add_comm, ← ducciCoeff_succ]

end Coeffs

end Ducci
