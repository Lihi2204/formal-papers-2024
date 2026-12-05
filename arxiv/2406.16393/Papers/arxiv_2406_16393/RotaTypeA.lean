module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Type-B analogue
   of Bell numbers using Rota's Umbral calculus approach", arXiv:2406.16393 (arXiv:2406.16393v1),
   https://arxiv.org/abs/2406.16393, DOI: https://doi.org/10.4204/EPTCS.403.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Polynomial Bases and Rota's Umbral Theorem for Classical Bell Numbers

This module formalizes Section 1 of Eli Bagno and David Garber, *"Type-B analogue of Bell numbers
using Rota's Umbral calculus approach"* (`arXiv:2406.16393v1`), under standard Lean axioms.

## Source correspondence

* Degree-graded polynomial basis constructors (`basisOfMonicNatDegree`, `basisOfDegreeNeZero`,
  `basisOfDegree`) and the falling factorial basis (`descPochhammerBasis`) — Section 1, p. 1,
  lines 115–117.
* Rota's umbral linear functional $L : \mathbb{R}[u] \to \mathbb{R}$ uniquely determined by
  $L((u)_j) = 1$ (`rotaFunctionalA`, `rotaFunctionalA_unique`) and its umbral shift identity
  $L(u \, p(u - 1)) = L(p(u))$ (`rotaFunctionalA_X_mul_comp_sub_one`) — Section 1, p. 1,
  lines 116–118.
* Rota's Theorem 1.1 (`\label{theorem of Rota}`, `theorem_of_rota`):
  1. $B_n = L(u^n)$ (`bell_eq_rotaFunctionalA_X_pow`),
  2. $B_{n+1} = \sum_{j=0}^n \binom{n}{j} B_j$ (`bell_succ_eq_sum_choose`,
     `bell_succ_cast_eq_sum_choose`),
  3. Dobiński's formula $B_n = \frac{1}{e} \sum_{j \ge 0} \frac{j^n}{j!}$ together with series
     summability (`summable_pow_div_factorial`, `dobinski_formula`).
-/

public section

namespace Papers.arxiv_2406_16393

open Polynomial

/-! ### Degree-graded polynomial bases -/

/-- In a linear combination of monic polynomials `b k` with `(b k).natDegree = k` over a finite
nonempty index set `s`, the coefficient at the maximum index `m = s.max' hs` equals the scalar
coefficient `c m`. -/
private lemma coeff_sum_max_of_monic_natDegree {R : Type*} [CommRing R]
    {b : ℕ → R[X]} (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k)
    {s : Finset ℕ} (hs : s.Nonempty) (c : ℕ → R) :
    (∑ k ∈ s, c k • b k).coeff (s.max' hs) = c (s.max' hs) := by
  classical
  set m := s.max' hs
  have hm_mem : m ∈ s := Finset.max'_mem s hs
  rw [← Finset.add_sum_erase s (fun k ↦ c k • b k) hm_mem, coeff_add,
    ← lcoeff_apply m (∑ k ∈ s.erase m, c k • b k), map_sum]
  have htop : (c m • b m).coeff m = c m := by
    rw [smul_eq_C_mul, coeff_C_mul]
    have hcoeff : (b m).coeff m = 1 := by
      have hlc : (b m).coeff (b m).natDegree = 1 := (hmonic m).leadingCoeff
      rwa [hdeg m] at hlc
    rw [hcoeff, mul_one]
  have hrest : ∑ k ∈ s.erase m, (lcoeff R m) (c k • b k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [lcoeff_apply]
    have hk_ne : k ≠ m := (Finset.mem_erase.mp hk).1
    have hk_le : k ≤ m := Finset.le_max' s k (Finset.mem_erase.mp hk).2
    have hk_lt : k < m := lt_of_le_of_ne hk_le hk_ne
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_smul_le (c k) (b k)).trans_lt (by simpa [hdeg k] using hk_lt)
  rw [htop, hrest, add_zero]

private lemma linearIndependent_of_monic_natDegree {R : Type*} [CommRing R]
    {b : ℕ → R[X]} (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k) :
    LinearIndependent R b := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  set m := l.support.max' hsupp
  have hm_mem : m ∈ l.support := Finset.max'_mem l.support hsupp
  have hsum : ∑ k ∈ l.support, l k • b k = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hcoeff : (∑ k ∈ l.support, l k • b k).coeff m = 0 := by simp [hsum]
  rw [coeff_sum_max_of_monic_natDegree hmonic hdeg hsupp l] at hcoeff
  exact (Finsupp.mem_support_iff.mp hm_mem) hcoeff

private lemma mem_span_range_of_natDegree_le {R : Type*} [CommRing R]
    {b : ℕ → R[X]} (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k) :
    ∀ (n : ℕ) {p : R[X]}, p.natDegree ≤ n →
      p ∈ Submodule.span R (b '' (Finset.range (n + 1) : Set ℕ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      exact Submodule.zero_mem _
    set d := p.natDegree
    have hd_le : d ≤ n := hp
    have hbd_mem : b d ∈ Submodule.span R (b '' (Finset.range (n + 1) : Set ℕ)) := by
      apply Submodule.subset_span
      exact ⟨d, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le)), rfl⟩
    by_cases hd0 : d = 0
    · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      have hb0 : b 0 = 1 := (hmonic 0).natDegree_eq_zero.mp (hdeg 0)
      have hpeq : p = p.coeff 0 • b 0 := by
        rw [hb0, Algebra.smul_def, mul_one, algebraMap_eq]
        exact hpC
      rw [hpeq]
      have hb0_mem : b 0 ∈ Submodule.span R (b '' (Finset.range (n + 1) : Set ℕ)) := by
        simpa [hd0] using hbd_mem
      exact Submodule.smul_mem _ _ hb0_mem
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      set q := p - p.coeff d • b d
      have hq_deg : q.natDegree ≤ d - 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        have hNd : d ≤ N := by omega
        simp only [q, coeff_sub]
        rw [smul_eq_C_mul, coeff_C_mul]
        rcases eq_or_lt_of_le hNd with rfl | hlt
        · have hcoeff : (b d).coeff d = 1 := by
            have hlc : (b d).coeff (b d).natDegree = 1 := (hmonic d).leadingCoeff
            rwa [hdeg d] at hlc
          rw [hcoeff, mul_one, sub_self]
        · have hpN : p.coeff N = 0 := coeff_eq_zero_of_natDegree_lt hlt
          have hbN : (b d).coeff N = 0 :=
            coeff_eq_zero_of_natDegree_lt (by simpa [hdeg d] using hlt)
          rw [hpN, hbN, mul_zero, sub_zero]
      have hdn_lt : d - 1 < n := by omega
      have hq_small :
          q ∈ Submodule.span R (b '' (Finset.range (d - 1 + 1) : Set ℕ)) :=
        ih (d - 1) hdn_lt hq_deg
      have hsub :
          (b '' (Finset.range (d - 1 + 1) : Set ℕ)) ⊆
            (b '' (Finset.range (n + 1) : Set ℕ)) := by
        apply Set.image_mono
        intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk ⊢
        omega
      have hq_mem : q ∈ Submodule.span R (b '' (Finset.range (n + 1) : Set ℕ)) :=
        Submodule.span_mono hsub hq_small
      have hp_decomp : p = q + p.coeff d • b d := by simp [q]
      rw [hp_decomp]
      exact Submodule.add_mem _ hq_mem (Submodule.smul_mem _ _ hbd_mem)

private lemma top_le_span_of_monic_natDegree {R : Type*} [CommRing R]
    {b : ℕ → R[X]} (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k) :
    ⊤ ≤ Submodule.span R (Set.range b) := by
  intro p _
  have hp : p ∈ Submodule.span R (b '' (Finset.range (p.natDegree + 1) : Set ℕ)) :=
    mem_span_range_of_natDegree_le hmonic hdeg p.natDegree le_rfl
  exact Submodule.span_mono (Set.image_subset_range _ _) hp

/-- Any sequence of monic polynomials `b : ℕ → R[X]` over a commutative ring `R` with
`(b k).natDegree = k` for all `k` forms an `R`-basis of `R[X]`. -/
noncomputable def basisOfMonicNatDegree {R : Type*} [CommRing R]
    (b : ℕ → R[X]) (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k) :
    Module.Basis ℕ R R[X] :=
  Module.Basis.mk (linearIndependent_of_monic_natDegree hmonic hdeg)
    (top_le_span_of_monic_natDegree hmonic hdeg)

/-- Evaluation of `basisOfMonicNatDegree` at index `k`. -/
@[simp]
theorem basisOfMonicNatDegree_apply {R : Type*} [CommRing R]
    (b : ℕ → R[X]) (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k) (k : ℕ) :
    basisOfMonicNatDegree b hmonic hdeg k = b k := by
  exact Module.Basis.mk_apply _ _ k

/-- For any polynomial `p` with `p.natDegree ≤ n`, the coordinate support of `p` in a monic
degree-graded basis `basisOfMonicNatDegree b hmonic hdeg` is contained in
`Finset.range (n + 1)`. -/
theorem basisOfMonicNatDegree_repr_support_subset {R : Type*} [CommRing R]
    (b : ℕ → R[X]) (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k)
    {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n) :
    ((basisOfMonicNatDegree b hmonic hdeg).repr p).support ⊆ Finset.range (n + 1) := by
  set B := basisOfMonicNatDegree b hmonic hdeg
  intro k hk
  have hsupp : (B.repr p).support.Nonempty := ⟨k, hk⟩
  set m := (B.repr p).support.max' hsupp
  have hm_mem : m ∈ (B.repr p).support := Finset.max'_mem _ hsupp
  have hsum : ∑ i ∈ (B.repr p).support, (B.repr p i) • b i = p := by
    have hlc := B.linearCombination_repr p
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlc
    simpa [B] using hlc
  have hcoeff : p.coeff m = B.repr p m := by
    conv_lhs => rw [← hsum]
    exact coeff_sum_max_of_monic_natDegree hmonic hdeg hsupp (B.repr p)
  have hp_coeff_ne : p.coeff m ≠ 0 := by
    rw [hcoeff]
    exact Finsupp.mem_support_iff.mp hm_mem
  have hm_le : m ≤ n := (le_natDegree_of_ne_zero hp_coeff_ne).trans hp
  have hk_le : k ≤ m := Finset.le_max' _ k hk
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le.trans hm_le))

/-- Any polynomial `p` with `p.natDegree ≤ n` expands as a finite sum over `Finset.range (n + 1)`
with respect to `basisOfMonicNatDegree b hmonic hdeg`. -/
theorem basisOfMonicNatDegree_sum_range_repr {R : Type*} [CommRing R]
    (b : ℕ → R[X]) (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k)
    {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n) :
    p = ∑ k ∈ Finset.range (n + 1), (basisOfMonicNatDegree b hmonic hdeg).repr p k • b k := by
  set B := basisOfMonicNatDegree b hmonic hdeg
  have hsub := basisOfMonicNatDegree_repr_support_subset b hmonic hdeg hp
  have hsum : (B.repr p).sum (fun k c ↦ c • B k) = p := by
    simpa [Finsupp.linearCombination_apply] using B.linearCombination_repr p
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun k _ ↦ zero_smul R (B k))] at hsum
  simpa [B] using hsum.symm

/-- For `p ∈ Polynomial.degreeLE R n`, the coordinate support of `p` in
`basisOfMonicNatDegree b hmonic hdeg` is contained in `Finset.range (n + 1)`. -/
theorem basisOfMonicNatDegree_repr_support_subset_of_mem_degreeLE {R : Type*} [CommRing R]
    (b : ℕ → R[X]) (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k)
    {n : ℕ} {p : R[X]} (hp : p ∈ degreeLE R n) :
    ((basisOfMonicNatDegree b hmonic hdeg).repr p).support ⊆ Finset.range (n + 1) :=
  basisOfMonicNatDegree_repr_support_subset b hmonic hdeg
    (natDegree_le_of_degree_le (mem_degreeLE.mp hp))

/-- For `p ∈ Polynomial.degreeLE R n`, `p` expands over `Finset.range (n + 1)` in
`basisOfMonicNatDegree b hmonic hdeg`. -/
theorem basisOfMonicNatDegree_sum_range_repr_of_mem_degreeLE {R : Type*} [CommRing R]
    (b : ℕ → R[X]) (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k)
    {n : ℕ} {p : R[X]} (hp : p ∈ degreeLE R n) :
    p = ∑ k ∈ Finset.range (n + 1), (basisOfMonicNatDegree b hmonic hdeg).repr p k • b k :=
  basisOfMonicNatDegree_sum_range_repr b hmonic hdeg
    (natDegree_le_of_degree_le (mem_degreeLE.mp hp))

/-- The first `n + 1` members of a monic degree-graded polynomial sequence span the submodule
`Polynomial.degreeLE R n` of polynomials of degree at most `n`. -/
theorem span_image_range_eq_degreeLE {R : Type*} [CommRing R]
    (b : ℕ → R[X]) (hmonic : ∀ k, (b k).Monic) (hdeg : ∀ k, (b k).natDegree = k) (n : ℕ) :
    Submodule.span R (b '' (Finset.range (n + 1) : Set ℕ)) = degreeLE R n := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro p ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hk
    rw [SetLike.mem_coe, mem_degreeLE]
    refine degree_le_of_natDegree_le ?_
    rw [hdeg k]
    omega
  · intro p hp
    exact mem_span_range_of_natDegree_le hmonic hdeg n
      (natDegree_le_of_degree_le (mem_degreeLE.mp hp))

/-- Over a field `K`, any sequence of nonzero polynomials `b : ℕ → K[X]` with
`(b k).natDegree = k` for all `k` forms a `K`-basis of `K[X]`. -/
noncomputable def basisOfDegreeNeZero {K : Type*} [Field K]
    (b : ℕ → K[X]) (hdeg : ∀ k, (b k).natDegree = k) (hne : ∀ k, b k ≠ 0) :
    Module.Basis ℕ K K[X] := by
  let b' : ℕ → K[X] := fun k ↦ (b k).leadingCoeff⁻¹ • b k
  have hlc_ne : ∀ k, (b k).leadingCoeff ≠ 0 := fun k ↦ leadingCoeff_ne_zero.mpr (hne k)
  have hreg : ∀ k, IsSMulRegular K (b k).leadingCoeff⁻¹ :=
    fun k ↦ IsSMulRegular.of_mul_eq_one (mul_inv_cancel₀ (hlc_ne k))
  have hmonic' : ∀ k, (b' k).Monic := by
    intro k
    rw [Monic.def, leadingCoeff_smul_of_smul_regular _ (hreg k)]
    exact inv_mul_cancel₀ (hlc_ne k)
  have hdeg' : ∀ k, (b' k).natDegree = k := by
    intro k
    rw [natDegree_smul_of_smul_regular _ (hreg k), hdeg k]
  have hli' : LinearIndependent K b' := linearIndependent_of_monic_natDegree hmonic' hdeg'
  have hli : LinearIndependent K b := by
    rw [linearIndependent_iff'] at hli' ⊢
    intro s g hg k hk
    have hsum' : ∑ i ∈ s, (g i * (b i).leadingCoeff) • b' i = 0 := by
      have heq : ∀ i ∈ s, (g i * (b i).leadingCoeff) • b' i = g i • b i := by
        intro i _
        simp only [b', smul_smul, mul_assoc, mul_inv_cancel₀ (hlc_ne i), mul_one]
      rw [Finset.sum_congr rfl heq]
      exact hg
    have hzero := hli' s (fun i ↦ g i * (b i).leadingCoeff) hsum' k hk
    exact (mul_eq_zero.mp hzero).resolve_right (hlc_ne k)
  have hsp : ⊤ ≤ Submodule.span K (Set.range b) := by
    refine (top_le_span_of_monic_natDegree hmonic' hdeg').trans ?_
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact Module.Basis.mk hli hsp

/-- Evaluation of `basisOfDegreeNeZero` at index `k`. -/
@[simp]
theorem basisOfDegreeNeZero_apply {K : Type*} [Field K]
    (b : ℕ → K[X]) (hdeg : ∀ k, (b k).natDegree = k) (hne : ∀ k, b k ≠ 0) (k : ℕ) :
    basisOfDegreeNeZero b hdeg hne k = b k := by
  unfold basisOfDegreeNeZero
  exact Module.Basis.mk_apply _ _ k

/-- Over a field `K`, any sequence of polynomials `b : ℕ → K[X]` of exact degree
`(b k).degree = k` for all `k : ℕ` forms a `K`-basis of `K[X]`. -/
noncomputable def basisOfDegree {K : Type*} [Field K]
    (b : ℕ → K[X]) (hdeg : ∀ k : ℕ, (b k).degree = k) :
    Module.Basis ℕ K K[X] :=
  basisOfDegreeNeZero b
    (fun k ↦ natDegree_eq_of_degree_eq_some (hdeg k))
    (fun k hk ↦ by simpa [hk] using hdeg k)

/-- Evaluation of `basisOfDegree` at index `k`. -/
@[simp]
theorem basisOfDegree_apply {K : Type*} [Field K]
    (b : ℕ → K[X]) (hdeg : ∀ k : ℕ, (b k).degree = k) (k : ℕ) :
    basisOfDegree b hdeg k = b k := by
  simp [basisOfDegree]

/-! ### Falling factorial basis and Rota's umbral functional -/

private lemma monic_descPochhammer_ring (R : Type*) [CommRing R] :
    ∀ k : ℕ, (descPochhammer R k).Monic
  | 0 => by rw [descPochhammer_zero]; exact monic_one
  | k + 1 => by
      rw [descPochhammer_succ_right]
      exact (monic_descPochhammer_ring R k).mul (monic_X_sub_C (k : R))

private lemma natDegree_descPochhammer_ring (R : Type*) [CommRing R] [Nontrivial R] :
    ∀ k : ℕ, (descPochhammer R k).natDegree = k
  | 0 => by rw [descPochhammer_zero, natDegree_one]
  | k + 1 => by
      rw [descPochhammer_succ_right, ← C_eq_natCast,
        (monic_descPochhammer_ring R k).natDegree_mul (monic_X_sub_C (k : R)),
        natDegree_descPochhammer_ring R k, natDegree_X_sub_C]

/-- The falling factorials `(X)_k = descPochhammer R k` form an `R`-basis of `R[X]` over any
nontrivial commutative ring `R`. -/
noncomputable def descPochhammerBasis (R : Type*) [CommRing R] [Nontrivial R] :
    Module.Basis ℕ R R[X] :=
  basisOfMonicNatDegree (descPochhammer R)
    (monic_descPochhammer_ring R) (natDegree_descPochhammer_ring R)

/-- Evaluation of `descPochhammerBasis R` at index `k`. -/
@[simp]
theorem descPochhammerBasis_apply (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    descPochhammerBasis R k = descPochhammer R k := by
  simp [descPochhammerBasis]

/-- Rota's umbral linear functional `L : ℝ[X] →ₗ[ℝ] ℝ` uniquely determined on the falling
factorial basis by `L((X)_j) = 1` for all `j : ℕ`. -/
noncomputable def rotaFunctionalA : ℝ[X] →ₗ[ℝ] ℝ :=
  (descPochhammerBasis ℝ).constr ℝ (fun _ : ℕ ↦ (1 : ℝ))

/-- Unfolded definition of Rota's umbral linear functional `rotaFunctionalA` on the falling
factorial basis. -/
theorem rotaFunctionalA_def :
    rotaFunctionalA = (descPochhammerBasis ℝ).constr ℝ (fun _ : ℕ ↦ (1 : ℝ)) := by
  rfl

/-- Evaluation of Rota's umbral functional `rotaFunctionalA` on the falling factorial `(X)_j`. -/
@[simp]
theorem rotaFunctionalA_descPochhammer (j : ℕ) :
    rotaFunctionalA (descPochhammer ℝ j) = 1 := by
  have h := (descPochhammerBasis ℝ).constr_basis ℝ (fun _ : ℕ ↦ (1 : ℝ)) j
  simpa [rotaFunctionalA] using h

/-- Uniqueness of Rota's linear functional `L : ℝ[X] →ₗ[ℝ] ℝ`: any `ℝ`-linear functional sending
every falling factorial `descPochhammer ℝ j` to `1` equals `rotaFunctionalA`. -/
theorem rotaFunctionalA_unique (f : ℝ[X] →ₗ[ℝ] ℝ)
    (hf : ∀ j : ℕ, f (descPochhammer ℝ j) = 1) :
    f = rotaFunctionalA := by
  apply (descPochhammerBasis ℝ).ext
  intro j
  simp [hf j]

/-- Umbral shift identity for Rota's functional: `L(X * p(X - 1)) = L(p(X))` for every
polynomial `p ∈ ℝ[X]`. -/
theorem rotaFunctionalA_X_mul_comp_sub_one (p : ℝ[X]) :
    rotaFunctionalA (X * p.comp (X - 1)) = rotaFunctionalA p := by
  let shiftMap : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ rotaFunctionalA (X * q.comp (X - 1))
      map_add' := fun q₁ q₂ ↦ by
        rw [add_comp, mul_add, map_add]
      map_smul' := fun c q ↦ by
        rw [smul_eq_C_mul, mul_comp, C_comp, mul_left_comm, ← smul_eq_C_mul,
          map_smul, RingHom.id_apply] }
  have hshift : shiftMap = rotaFunctionalA := by
    apply rotaFunctionalA_unique
    intro j
    change rotaFunctionalA (X * (descPochhammer ℝ j).comp (X - 1)) = 1
    rw [← descPochhammer_succ_left, rotaFunctionalA_descPochhammer]
  exact DFunLike.congr_fun hshift p

/-! ### Stirling expansion, Bell recurrence, and Rota's Theorem -/

/-- Expansion of the monomial `X ^ n` in the falling factorial basis over any commutative ring,
with Stirling numbers of the second kind as coefficients. -/
theorem X_pow_eq_sum_stirlingSecond_descPochhammer {R : Type*} [CommRing R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R[X]) * descPochhammer R k := by
  induction n with
  | zero =>
    simp [Nat.stirlingSecond_zero, descPochhammer_zero]
  | succ n ih =>
    have hmul : ∀ k : ℕ,
        descPochhammer R k * X =
          descPochhammer R (k + 1) + (k : R[X]) * descPochhammer R k := by
      intro k
      rw [descPochhammer_succ_right]
      ring
    calc
      (X : R[X]) ^ (n + 1)
          = (X : R[X]) ^ n * X := pow_succ X n
      _ = (∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : R[X]) * descPochhammer R k) * X := by
            rw [ih]
      _ = ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : R[X]) * (descPochhammer R k * X) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_assoc]
      _ = (∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : R[X]) * descPochhammer R (k + 1)) +
          (∑ k ∈ Finset.range (n + 1),
            ((k * Nat.stirlingSecond n k : ℕ) : R[X]) * descPochhammer R k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hmul k, mul_add, Nat.cast_mul]
            ring
      _ = ∑ k ∈ Finset.range (n + 2),
            (Nat.stirlingSecond (n + 1) k : R[X]) * descPochhammer R k := by
            have hsecond :
                ∑ k ∈ Finset.range (n + 1),
                  ((k * Nat.stirlingSecond n k : ℕ) : R[X]) * descPochhammer R k =
                ∑ j ∈ Finset.range (n + 1),
                  (((j + 1) * Nat.stirlingSecond n (j + 1) : ℕ) : R[X]) *
                    descPochhammer R (j + 1) := by
              rw [Finset.sum_range_succ' _ n]
              simp only [zero_mul, Nat.cast_zero, add_zero]
              symm
              rw [Finset.sum_range_succ]
              simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
            rw [hsecond, ← Finset.sum_add_distrib]
            rw [Finset.sum_range_succ' _ (n + 1)]
            simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Nat.stirlingSecond_succ_succ, Nat.cast_add]
            ring

/-- Binomial recurrence for the Bell numbers:
`B_{n+1} = ∑_{j=0}^n n.choose j * B_j`. -/
theorem bell_succ_eq_sum_choose (n : ℕ) :
    (n + 1).bell = ∑ j ∈ Finset.range (n + 1), n.choose j * j.bell := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + 1 - 1 - j = n - j := rfl
  rw [hsub, Nat.choose_symm hj_le, Nat.sub_sub_self hj_le]

/-- Umbral binomial recurrence for moments of Rota's functional `L`:
`L(X ^ (n + 1)) = ∑_{j=0}^n n.choose j * L(X ^ j)`. -/
theorem rotaFunctionalA_X_pow_succ (n : ℕ) :
    rotaFunctionalA (X ^ (n + 1)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * rotaFunctionalA (X ^ j) := by
  have hcomp : (X : ℝ[X]) ^ (n + 1) = X * (((X + 1 : ℝ[X]) ^ n).comp (X - 1)) := by
    rw [pow_comp]
    have hX : (X + 1 : ℝ[X]).comp (X - 1) = X := by
      rw [add_comp, X_comp, one_comp]
      ring
    rw [hX, ← pow_succ']
  rw [hcomp, rotaFunctionalA_X_mul_comp_sub_one]
  rw [add_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm :
      (X : ℝ[X]) ^ j * (1 : ℝ[X]) ^ (n - j) * (n.choose j : ℝ[X]) =
        (n.choose j : ℝ) • (X : ℝ[X]) ^ j := by
    rw [one_pow, mul_one, Algebra.smul_def, algebraMap_eq, mul_comm, C_eq_natCast]
  rw [hterm, map_smul, smul_eq_mul]

/-- Rota's umbral representation of the Bell numbers: `B_n = L(X ^ n)` for all `n : ℕ`. -/
theorem bell_eq_rotaFunctionalA_X_pow (n : ℕ) :
    (n.bell : ℝ) = rotaFunctionalA (X ^ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · have h0 : (X : ℝ[X]) ^ 0 = descPochhammer ℝ 0 := by
        rw [pow_zero, descPochhammer_zero]
      rw [Nat.bell_zero, Nat.cast_one, h0, rotaFunctionalA_descPochhammer]
    · rw [bell_succ_eq_sum_choose, Nat.cast_sum, rotaFunctionalA_X_pow_succ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      rw [Nat.cast_mul, ih j hj_lt]

/-- Row-sum identity expressing the `n`-th Bell number as the sum of the Stirling numbers of the
second kind `S(n, k)` for `0 ≤ k ≤ n`. -/
theorem bell_eq_sum_stirlingSecond (n : ℕ) :
    n.bell = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k := by
  apply Nat.cast_injective (R := ℝ)
  rw [bell_eq_rotaFunctionalA_X_pow, X_pow_eq_sum_stirlingSecond_descPochhammer, map_sum,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm :
      (Nat.stirlingSecond n k : ℝ[X]) * descPochhammer ℝ k =
        (Nat.stirlingSecond n k : ℝ) • descPochhammer ℝ k := by
    rw [Algebra.smul_def, algebraMap_eq, C_eq_natCast]
  rw [hterm, map_smul, rotaFunctionalA_descPochhammer, smul_eq_mul, mul_one]

/-- Real-cast form of the Bell binomial recurrence:
`(B_{n+1} : ℝ) = ∑_{j=0}^n (n.choose j : ℝ) * (B_j : ℝ)`. -/
theorem bell_succ_cast_eq_sum_choose (n : ℕ) :
    ((n + 1).bell : ℝ) = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (j.bell : ℝ) := by
  rw [bell_succ_eq_sum_choose, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul]

/-! ### Dobiński's formula and summability -/

private lemma descFactorial_div_factorial_add (m k : ℕ) :
    (((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ)) =
      (1 : ℝ) ^ m / (m.factorial : ℝ) := by
  have hfact : m.factorial * (m + k).descFactorial k = (m + k).factorial := by
    simpa [Nat.add_sub_cancel_right] using
      Nat.factorial_mul_descFactorial (Nat.le_add_left k m)
  have hdesc_pos : 0 < (m + k).descFactorial k :=
    Nat.descFactorial_pos.mpr (Nat.le_add_left k m)
  have hdesc_ne : ((m + k).descFactorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hdesc_pos.ne'
  have hcast : ((m + k).factorial : ℝ) = (m.factorial : ℝ) * ((m + k).descFactorial k : ℝ) := by
    exact_mod_cast hfact.symm
  rw [hcast, one_pow, div_mul_cancel_right₀ hdesc_ne, one_div]

/-- Summability of the falling-factorial series `∑_{j ≥ 0} j.descFactorial k / j!` for every
`k : ℕ`. -/
theorem summable_descFactorial_div_factorial (k : ℕ) :
    Summable (fun j : ℕ ↦ (j.descFactorial k : ℝ) / (j.factorial : ℝ)) := by
  rw [← summable_nat_add_iff k]
  have hfun :
      (fun m : ℕ ↦ (((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ))) =
        (fun m : ℕ ↦ (1 : ℝ) ^ m / (m.factorial : ℝ)) := by
    ext m
    exact descFactorial_div_factorial_add m k
  rw [hfun]
  exact Real.summable_pow_div_factorial 1

/-- For every `k : ℕ`, the falling-factorial series `∑_{j ≥ 0} j.descFactorial k / j!` evaluates
to `e = Real.exp 1`. -/
theorem tsum_descFactorial_div_factorial (k : ℕ) :
    (∑' j : ℕ, (j.descFactorial k : ℝ) / (j.factorial : ℝ)) = Real.exp 1 := by
  have hsum := (summable_descFactorial_div_factorial k).sum_add_tsum_nat_add k
  rw [← hsum]
  have hinit :
      ∑ j ∈ Finset.range k, ((j.descFactorial k : ℝ) / (j.factorial : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj_lt]
  have htail :
      (∑' m : ℕ, (((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ))) =
        ∑' m : ℕ, (1 : ℝ) ^ m / (m.factorial : ℝ) := by
    refine tsum_congr fun m ↦ descFactorial_div_factorial_add m k
  rw [hinit, zero_add, htail, Real.exp_eq_exp_ℝ]
  exact (congr_fun NormedSpace.exp_eq_tsum_div (1 : ℝ)).symm

/-- Summability of the Dobiński series `∑_{j ≥ 0} j ^ n / j!` for every `n : ℕ`. -/
theorem summable_pow_div_factorial (n : ℕ) :
    Summable (fun j : ℕ ↦ (j : ℝ) ^ n / (j.factorial : ℝ)) := by
  have hfun :
      (fun j : ℕ ↦ (j : ℝ) ^ n / (j.factorial : ℝ)) =
        fun j : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℝ) * ((j.descFactorial k : ℝ) / (j.factorial : ℝ)) := by
    ext j
    have hpow :
        (j : ℝ) ^ n =
          ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : ℝ) * (j.descFactorial k : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial j n
    rw [hpow, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← div_eq_mul_inv]
  rw [hfun]
  exact summable_sum fun k _ ↦ (summable_descFactorial_div_factorial k).mul_left _

/-- For every real polynomial `p`, the series `∑_{j ≥ 0} p(j) / j!` is summable. -/
theorem summable_eval_div_factorial (p : ℝ[X]) :
    Summable (fun j : ℕ ↦ p.eval (j : ℝ) / (j.factorial : ℝ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun :
        (fun j : ℕ ↦ (p + q).eval (j : ℝ) / (j.factorial : ℝ)) =
          fun j : ℕ ↦ p.eval (j : ℝ) / (j.factorial : ℝ) +
            q.eval (j : ℝ) / (j.factorial : ℝ) := by
      ext j
      rw [eval_add, add_div]
    rw [hfun]
    exact hp.add hq
  | monomial n a =>
    have hfun :
        (fun j : ℕ ↦ (monomial n a).eval (j : ℝ) / (j.factorial : ℝ)) =
          fun j : ℕ ↦ a * ((j : ℝ) ^ n / (j.factorial : ℝ)) := by
      ext j
      rw [eval_monomial, mul_div_assoc]
    rw [hfun]
    exact (summable_pow_div_factorial n).mul_left a

/-- Explicit analytical representation of Rota's umbral functional as expectation against the
unit-rate Poisson distribution: `L(p) = (1 / e) * ∑_{j ≥ 0} p(j) / j!`. -/
theorem rotaFunctionalA_eq_one_div_exp_mul_tsum (p : ℝ[X]) :
    rotaFunctionalA p =
      1 / Real.exp 1 * ∑' j : ℕ, p.eval (j : ℝ) / (j.factorial : ℝ) := by
  let poissonMap : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ 1 / Real.exp 1 * ∑' j : ℕ, q.eval (j : ℝ) / (j.factorial : ℝ)
      map_add' := fun q₁ q₂ ↦ by
        have hfun :
            (fun j : ℕ ↦ (q₁ + q₂).eval (j : ℝ) / (j.factorial : ℝ)) =
              fun j : ℕ ↦ q₁.eval (j : ℝ) / (j.factorial : ℝ) +
                q₂.eval (j : ℝ) / (j.factorial : ℝ) := by
          ext j
          rw [eval_add, add_div]
        rw [hfun,
          (summable_eval_div_factorial q₁).tsum_add (summable_eval_div_factorial q₂),
          mul_add]
      map_smul' := fun c q ↦ by
        have hfun :
            (fun j : ℕ ↦ (c • q).eval (j : ℝ) / (j.factorial : ℝ)) =
              fun j : ℕ ↦ c * (q.eval (j : ℝ) / (j.factorial : ℝ)) := by
          ext j
          rw [smul_eq_C_mul, eval_mul, eval_C, mul_div_assoc]
        rw [hfun, tsum_mul_left, RingHom.id_apply, smul_eq_mul]
        ring }
  have hpoisson : poissonMap = rotaFunctionalA := by
    apply rotaFunctionalA_unique
    intro k
    change 1 / Real.exp 1 *
      (∑' j : ℕ, (descPochhammer ℝ k).eval (j : ℝ) / (j.factorial : ℝ)) = 1
    have hfun :
        (fun j : ℕ ↦ (descPochhammer ℝ k).eval (j : ℝ) / (j.factorial : ℝ)) =
          fun j : ℕ ↦ (j.descFactorial k : ℝ) / (j.factorial : ℝ) := by
      ext j
      rw [descPochhammer_eval_eq_descFactorial]
    rw [hfun, tsum_descFactorial_div_factorial k]
    exact one_div_mul_cancel (Real.exp_ne_zero 1)
  exact (DFunLike.congr_fun hpoisson p).symm

/-- Dobiński's formula for the `n`-th Bell number:
`B_n = (1 / e) * ∑_{j ≥ 0} j ^ n / j!`. -/
theorem dobinski_formula (n : ℕ) :
    (n.bell : ℝ) = 1 / Real.exp 1 * ∑' j : ℕ, (j : ℝ) ^ n / (j.factorial : ℝ) := by
  rw [bell_eq_rotaFunctionalA_X_pow, rotaFunctionalA_eq_one_div_exp_mul_tsum]
  simp

/-- Combined statement of Rota's umbral characterization of the classical Bell numbers:
1. `B_n = L(X ^ n)`,
2. `B_{n+1} = ∑_{j=0}^n n.choose j * B_j`, and
3. Dobiński's formula `B_n = (1 / e) * ∑_{j ≥ 0} j ^ n / j!` with series summability. -/
theorem theorem_of_rota (n : ℕ) :
    (n.bell : ℝ) = rotaFunctionalA (X ^ n) ∧
      ((n + 1).bell : ℝ) = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (j.bell : ℝ)) ∧
      Summable (fun j : ℕ ↦ (j : ℝ) ^ n / (j.factorial : ℝ)) ∧
      (n.bell : ℝ) = 1 / Real.exp 1 * ∑' j : ℕ, (j : ℝ) ^ n / (j.factorial : ℝ) :=
  ⟨bell_eq_rotaFunctionalA_X_pow n,
    bell_succ_cast_eq_sum_choose n,
    summable_pow_div_factorial n,
    dobinski_formula n⟩

/-! ### Concrete sanity witnesses -/

/-- Concrete evaluation `B_3 = 5` verifying the Bell recurrence on a nontrivial case. -/
theorem bell_three : Nat.bell 3 = 5 := by
  rw [bell_succ_eq_sum_choose 2]
  simp [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two]

/-- Concrete evaluation `L(X ^ 3) = 5` of Rota's umbral functional at `n = 3`. -/
theorem rotaFunctionalA_X_pow_three : rotaFunctionalA (X ^ 3) = 5 := by
  rw [← bell_eq_rotaFunctionalA_X_pow 3, bell_three]
  norm_num

end Papers.arxiv_2406_16393
