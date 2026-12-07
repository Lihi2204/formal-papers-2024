module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Harrison, Clare Pruss, "Circulant
   graphs as an example of discrete quantum unique ergodicity", arXiv:2411.09028 (v2),
   https://arxiv.org/abs/2411.09028. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.ZMod.Basic

/-!
# Core Definitions and Structural API for Circulant Graph DQUE

This module establishes the foundational definitions and structural API for circulant graphs
`C_n(a_1, ..., a_m)` (`SimpleGraph.circulantGraph`), their adjacency and Laplacian matrices,
connectivity, quantum probability measures `\mu_\psi = \sum_v |\psi(v)|^2 \delta_v`, discrete
quantum unique ergodicity (DQUE) for orthonormal eigenbasis families, and the parameterized real
rotated Fourier eigenbases `\mathcal{B}_n(\theta_n)`.

## Main declarations

- `IsCirculantGenerators`, `IsRegularCirculantGenerators`, `circulantGraphFin`:
  canonical circulant graphs on `Fin n` via `SimpleGraph.circulantGraph`.
- `circulantGraphFin_isRegularOfDegree`, `adjMatrix_circulantGraphFin_eq_circulant`,
  `lapMatrix_circulantGraphFin_eq_sub`, `connected_circulantGraphFin_iff`:
  regularity, circulant adjacency matrix, Laplacian identity, and gcd connectivity criterion.
- `quantumMeasure`, `isProbabilityMeasure_quantumMeasure`, `quantumVertexMass`:
  vertex quantum probability measure `\mu_\psi` and subset mass.
- `IsAdjEigenbasis`, `BasisFamilyExhibitsDQUE`, `basisFamilyExhibitsDQUE_congr_unit_equiv`:
  orthonormal eigenbasis predicate and DQUE convergence property.
- `rotatedFourierBasis`: parameterized real orthonormal Fourier basis `\mathcal{B}_n(\theta)`.

## Source correspondence

- `LMPdraft1.tex` (`arXiv:2411.09028v2`):
  - Section 1 (`\label{sec intro}`, lines 153-167): `quantumMeasure`, `quantumVertexMass`,
    `IsAdjEigenbasis`, `BasisFamilyExhibitsDQUE`.
  - Section 2 (`\label{sec circulant}`, lines 220-255): `IsCirculantGenerators`,
    `circulantGraphFin`, `connected_circulantGraphFin_iff`,
    `adjMatrix_circulantGraphFin_eq_circulant`, `lapMatrix_circulantGraphFin_eq_sub`.
  - Section 4 (`\label{sec DQUE}`, lines 389-442): `rotatedFourierBasis`.

## Formalization notes

None in this module; see `Papers/arxiv_2411_09028/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2411_09028

open Finset Function MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Circulant Graph Generators, Adjacency, Laplacian, and Connectivity -/

section CirculantGraphs

/-- Generator tuple `a : Fin m → ℕ` satisfies the standing paper conditions
`1 ≤ a_1 < ... < a_m ≤ n / 2` (encoded without integer division truncation as `2 * a k ≤ n`). -/
def IsCirculantGenerators (n : ℕ) {m : ℕ} (a : Fin m → ℕ) : Prop :=
  StrictMono a ∧ ∀ k : Fin m, 1 ≤ a k ∧ 2 * a k ≤ n

theorem isCirculantGenerators_def (n : ℕ) {m : ℕ} (a : Fin m → ℕ) :
    IsCirculantGenerators n a ↔ StrictMono a ∧ ∀ k : Fin m, 1 ≤ a k ∧ 2 * a k ≤ n :=
  Iff.rfl

@[simp]
theorem isCirculantGenerators_iff (n : ℕ) {m : ℕ} (a : Fin m → ℕ) :
    IsCirculantGenerators n a ↔ StrictMono a ∧ ∀ k : Fin m, 1 ≤ a k ∧ 2 * a k ≤ n :=
  Iff.rfl

/-- Generator tuple `a : Fin m → ℕ` satisfies the strict half-order condition
`1 ≤ a_1 < ... < a_m < n / 2` ensuring `C_n(a)` is `2m`-regular. -/
def IsRegularCirculantGenerators (n : ℕ) {m : ℕ} (a : Fin m → ℕ) : Prop :=
  StrictMono a ∧ ∀ k : Fin m, 1 ≤ a k ∧ 2 * a k < n

theorem isRegularCirculantGenerators_def (n : ℕ) {m : ℕ} (a : Fin m → ℕ) :
    IsRegularCirculantGenerators n a ↔ StrictMono a ∧ ∀ k : Fin m, 1 ≤ a k ∧ 2 * a k < n :=
  Iff.rfl

@[simp]
theorem isRegularCirculantGenerators_iff (n : ℕ) {m : ℕ} (a : Fin m → ℕ) :
    IsRegularCirculantGenerators n a ↔ StrictMono a ∧ ∀ k : Fin m, 1 ≤ a k ∧ 2 * a k < n :=
  Iff.rfl

/-- Strict half-order generators satisfy the non-strict circulant generator condition. -/
theorem IsRegularCirculantGenerators.isCirculantGenerators {n m : ℕ} {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) : IsCirculantGenerators n a :=
  ⟨ha.1, fun k ↦ ⟨(ha.2 k).1, (ha.2 k).2.le⟩⟩

/-- For odd `n`, any circulant generator tuple automatically satisfies the strict half-order
bound `2 * a k < n`. -/
theorem IsCirculantGenerators.isRegularCirculantGenerators_of_odd {n m : ℕ} {a : Fin m → ℕ}
    (hodd : Odd n) (ha : IsCirculantGenerators n a) : IsRegularCirculantGenerators n a := by
  refine ⟨ha.1, fun k ↦ ⟨(ha.2 k).1, lt_of_le_of_ne (ha.2 k).2 fun heq ↦ ?_⟩⟩
  obtain ⟨r, hr⟩ := hodd
  omega

/-- For prime `n`, `1 ≤ a₁ < a₂ < n / 2` and `1 ≤ a₁ < a₂ ≤ n / 2` coincide (since `n = 2`
admits no `1 ≤ a₁ < a₂ ≤ 1`). -/
theorem isRegularCirculantGenerators_two_iff_of_prime {n a₁ a₂ : ℕ} (hn : n.Prime) :
    IsRegularCirculantGenerators n ![a₁, a₂] ↔ IsCirculantGenerators n ![a₁, a₂] := by
  refine ⟨IsRegularCirculantGenerators.isCirculantGenerators, fun ha ↦ ?_⟩
  refine ha.isRegularCirculantGenerators_of_odd (hn.odd_of_ne_two ?_)
  rintro rfl
  have h01 : a₁ < a₂ := ha.1 (by decide : (0 : Fin 2) < 1)
  have h1 : 1 ≤ a₁ := (ha.2 0).1
  have h2 : 2 * a₂ ≤ 2 := (ha.2 1).2
  omega

/-- The circulant graph `C_n(a_1, ..., a_m)` on vertex set `Fin n`, built directly from
`SimpleGraph.circulantGraph`. -/
def circulantGraphFin (n : ℕ) [NeZero n] {m : ℕ} (a : Fin m → ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.circulantGraph (Set.range fun k : Fin m ↦ Fin.ofNat n (a k))

theorem circulantGraphFin_def (n : ℕ) [NeZero n] {m : ℕ} (a : Fin m → ℕ) :
    circulantGraphFin n a =
      SimpleGraph.circulantGraph (Set.range fun k : Fin m ↦ Fin.ofNat n (a k)) := by
  rfl

@[simp, grind =]
theorem circulantGraphFin_adj_iff (n : ℕ) [NeZero n] {m : ℕ} (a : Fin m → ℕ) (u v : Fin n) :
    (circulantGraphFin n a).Adj u v ↔
      u ≠ v ∧ ∃ k : Fin m, u - v = Fin.ofNat n (a k) ∨ v - u = Fin.ofNat n (a k) := by
  rw [circulantGraphFin_def, SimpleGraph.circulantGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, Or.inl hk.symm⟩
    · exact ⟨k, Or.inr hk.symm⟩
  · rintro ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩

instance instDecidableRelCirculantGraphFinAdj (n : ℕ) [NeZero n] {m : ℕ} (a : Fin m → ℕ) :
    DecidableRel (circulantGraphFin n a).Adj :=
  fun u v ↦ decidable_of_iff' _ (circulantGraphFin_adj_iff n a u v)

private lemma ofNat_fin_injective_of_lt {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) :
    Function.Injective (fun k : Fin m ↦ Fin.ofNat n (a k)) := by
  intro i j hij
  have h1 : (a i) % n = (a j) % n := congrArg Fin.val hij
  have hi : a i < n := by have := (ha.2 i).2; omega
  have hj : a j < n := by have := (ha.2 j).2; omega
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
  exact ha.1.injective h1

private lemma ofNat_fin_ne_neg_ofNat_fin {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (i j : Fin m) :
    Fin.ofNat n (a i) ≠ -Fin.ofNat n (a j) := by
  intro heq
  have h0 : Fin.ofNat n (a i) + Fin.ofNat n (a j) = 0 := eq_neg_iff_add_eq_zero.mp heq
  have hi1 : 1 ≤ a i := (ha.2 i).1
  have hi2 : 2 * a i < n := (ha.2 i).2
  have hj1 : 1 ≤ a j := (ha.2 j).1
  have hj2 : 2 * a j < n := (ha.2 j).2
  have hval := congrArg Fin.val h0
  rw [Fin.val_add, Fin.val_zero] at hval
  have hvi : (Fin.ofNat n (a i)).val = a i := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvj : (Fin.ofNat n (a j)).val = a j := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hvi, hvj, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma ofNat_fin_ne_zero {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (k : Fin m) :
    Fin.ofNat n (a k) ≠ 0 := by
  intro heq
  have hval := congrArg Fin.val heq
  have hk1 : 1 ≤ a k := (ha.2 k).1
  have hk2 : 2 * a k < n := (ha.2 k).2
  rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Adjacency characterization for regular circulant generators via signed shifts. -/
theorem circulantGraphFin_adj_iff_exists_signed {n : ℕ} [NeZero n] {m : ℕ} {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (u v : Fin n) :
    (circulantGraphFin n a).Adj u v ↔
      ∃ k : Fin m, v - u = Fin.ofNat n (a k) ∨ v - u = -Fin.ofNat n (a k) := by
  rw [circulantGraphFin_adj_iff]
  constructor
  · rintro ⟨_, k, hk | hk⟩
    · refine ⟨k, Or.inr ?_⟩
      rw [← neg_sub u v, hk]
    · exact ⟨k, Or.inl hk⟩
  · rintro ⟨k, hk | hk⟩
    · refine ⟨fun huv ↦ ?_, k, Or.inr hk⟩
      subst huv
      rw [sub_self] at hk
      exact ofNat_fin_ne_zero ha k hk.symm
    · refine ⟨fun huv ↦ ?_, k, Or.inl ?_⟩
      · subst huv
        rw [sub_self] at hk
        exact ofNat_fin_ne_zero ha k (neg_eq_zero.mp hk.symm)
      · rw [← neg_sub v u, hk, neg_neg]

/-- Explicit decomposition of the neighbor finset of a vertex `v` in `circulantGraphFin n a`
into forward and backward shifts. -/
theorem circulantGraphFin_neighborFinset_eq {n : ℕ} [NeZero n] {m : ℕ} {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (v : Fin n) :
    (circulantGraphFin n a).neighborFinset v =
      Finset.univ.image (fun k : Fin m ↦ v + Fin.ofNat n (a k)) ∪
        Finset.univ.image (fun k : Fin m ↦ v - Fin.ofNat n (a k)) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, circulantGraphFin_adj_iff_exists_signed ha,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, eq_add_of_sub_eq' hk |>.symm⟩
    · exact Or.inr ⟨k, (sub_eq_add_neg v _).symm ▸ (eq_add_of_sub_eq' hk).symm⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨k, Or.inl (by simp)⟩
    · exact ⟨k, Or.inr (by simp [sub_eq_add_neg])⟩

private lemma disjoint_add_sub_neighbors {n : ℕ} [NeZero n] {m : ℕ} {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (v : Fin n) :
    Disjoint
      (Finset.univ.image (fun k : Fin m ↦ v + Fin.ofNat n (a k)))
      (Finset.univ.image (fun k : Fin m ↦ v - Fin.ofNat n (a k))) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw1 hw2
  obtain ⟨i, rfl⟩ := hw1
  obtain ⟨j, hj⟩ := hw2
  have h' : Fin.ofNat n (a i) = -Fin.ofNat n (a j) := by
    rw [sub_eq_add_neg] at hj
    exact add_left_cancel hj.symm
  exact ofNat_fin_ne_neg_ofNat_fin ha i j h'

/-- Under `1 ≤ a_1 < ... < a_m < n / 2`, `circulantGraphFin n a` is `2m`-regular. -/
theorem circulantGraphFin_isRegularOfDegree {n : ℕ} [NeZero n] {m : ℕ} {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) :
    (circulantGraphFin n a).IsRegularOfDegree (2 * m) := by
  intro v
  rw [SimpleGraph.degree, circulantGraphFin_neighborFinset_eq ha v,
    Finset.card_union_of_disjoint (disjoint_add_sub_neighbors ha v),
    Finset.card_image_of_injective _ (fun _ _ h ↦
      ofNat_fin_injective_of_lt ha (add_left_cancel h)),
    Finset.card_image_of_injective _ (fun x y h ↦ by
      apply ofNat_fin_injective_of_lt ha
      have h' : v + -Fin.ofNat n (a x) = v + -Fin.ofNat n (a y) := by
        simpa [sub_eq_add_neg] using h
      exact neg_inj.mp (add_left_cancel h')),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Indicator vector generating the circulant adjacency matrix of `circulantGraphFin n a`. -/
noncomputable def circulantAdjGen (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n] {m : ℕ}
    (a : Fin m → ℕ) (r : Fin n) : R :=
  let _ := Classical.propDecidable
  if r ≠ 0 ∧ ∃ k : Fin m, r = Fin.ofNat n (a k) ∨ -r = Fin.ofNat n (a k) then 1 else 0

theorem circulantAdjGen_def (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n] {m : ℕ}
    (a : Fin m → ℕ) (r : Fin n) :
    circulantAdjGen R n a r =
      let _ := Classical.propDecidable
      if r ≠ 0 ∧ ∃ k : Fin m, r = Fin.ofNat n (a k) ∨ -r = Fin.ofNat n (a k) then 1 else 0 := by
  rfl

/-- The adjacency matrix of `circulantGraphFin n a` is the circulant matrix generated by
`circulantAdjGen R n a`. -/
theorem adjMatrix_circulantGraphFin_eq_circulant (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n]
    {m : ℕ} (a : Fin m → ℕ) :
    (circulantGraphFin n a).adjMatrix R = Matrix.circulant (circulantAdjGen R n a) := by
  classical
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, circulantGraphFin_adj_iff, Matrix.circulant_apply,
    circulantAdjGen_def, ne_eq, sub_eq_zero, neg_sub]

/-- The adjacency matrix of `circulantGraphFin n a` is symmetric. -/
theorem isSymm_adjMatrix_circulantGraphFin (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n]
    {m : ℕ} (a : Fin m → ℕ) :
    ((circulantGraphFin n a).adjMatrix R).IsSymm :=
  (circulantGraphFin n a).isSymm_adjMatrix

/-- For a `2m`-regular circulant graph, `L = 2m I_n - A`. -/
theorem lapMatrix_circulantGraphFin_eq_sub (R : Type*) [Ring R] (n : ℕ) [NeZero n]
    {m : ℕ} {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) :
    (circulantGraphFin n a).lapMatrix R =
      ((2 * m : ℕ) : R) • (1 : Matrix (Fin n) (Fin n) R) -
        (circulantGraphFin n a).adjMatrix R := by
  rw [SimpleGraph.lapMatrix, (circulantGraphFin_isRegularOfDegree ha).degMatrix_eq R]
  congr 1
  ext i j
  simp [Matrix.natCast_apply, Matrix.one_apply]

/-- Every eigenvector of `A(G)` with eigenvalue `μ` on a `k`-regular graph is an eigenvector of
`L(G)` with eigenvalue `k - μ`. -/
theorem lapMatrix_mulVec_of_adjMatrix_mulVec {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : G.IsRegularOfDegree k)
    {v : V → R} {μ : R} (hv : G.adjMatrix R *ᵥ v = μ • v) :
    G.lapMatrix R *ᵥ v = ((k : R) - μ) • v := by
  rw [SimpleGraph.lapMatrix, hk.degMatrix_eq R, Matrix.sub_mulVec, hv]
  ext x
  simp [Matrix.natCast_mulVec, sub_mul]

/-- On a `k`-regular graph, `v` is a `μ`-eigenvector of `L(G)` if and only if `v` is a
`(k - μ)`-eigenvector of `A(G)`. -/
theorem lapMatrix_mulVec_iff_adjMatrix_mulVec {V R : Type*} [Fintype V] [DecidableEq V]
    [Ring R] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : G.IsRegularOfDegree k)
    (v : V → R) (μ : R) :
    G.lapMatrix R *ᵥ v = μ • v ↔ G.adjMatrix R *ᵥ v = ((k : R) - μ) • v := by
  rw [SimpleGraph.lapMatrix, hk.degMatrix_eq R, Matrix.sub_mulVec,
    show ((k : Matrix V V R) *ᵥ v) = (k : R) • v from by ext x; simp [Matrix.natCast_mulVec],
    sub_smul, sub_eq_iff_eq_add, eq_comm, eq_sub_iff_add_eq, add_comm]

private lemma dvd_fin_val_of_sub_eq_ofNat {n g : ℕ} [NeZero n] {a : ℕ}
    (hgn : g ∣ n) (hga : g ∣ a) {x y : Fin n} (hxy : x - y = Fin.ofNat n a)
    (hx : g ∣ x.val) : g ∣ y.val := by
  have hy_sub : (y.val : ℤ) ≡ (x.val : ℤ) - (a : ℤ) [ZMOD (n : ℤ)] := by
    have hval := congrArg (fun t : Fin n ↦ (t.val : ℤ)) hxy
    rw [Fin.val_sub, Fin.val_ofNat] at hval
    have hle : y.val ≤ n := y.isLt.le
    have h1 : ((n - y.val + x.val : ℕ) : ℤ) % n = ((a % n : ℕ) : ℤ) := by exact_mod_cast hval
    rw [Int.natCast_add, Int.natCast_sub hle, Int.natCast_emod] at h1
    have h1' : (((n : ℤ) - y.val + x.val)) % n = (a : ℤ) % n := by simpa using h1
    have h2 : ((x.val : ℤ) - y.val) % n = ((n : ℤ) - y.val + x.val) % n := by
      rw [show (x.val : ℤ) - y.val = ((n : ℤ) - y.val + x.val) - n by ring, Int.sub_emod_right]
    change (y.val : ℤ) % n = ((x.val : ℤ) - a) % n
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have h3 : (y.val : ℤ) - (x.val - a) = (a : ℤ) - (x.val - y.val) := by ring
    rw [h3, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, h2, h1']
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hy_sub.symm
  have hdivZ : (g : ℤ) ∣ (y.val : ℤ) := by
    have : (y.val : ℤ) = (x.val : ℤ) - (a : ℤ) + (n : ℤ) * q := by linarith
    rw [this]
    exact dvd_add (dvd_sub (Int.natCast_dvd_natCast.mpr hx) (Int.natCast_dvd_natCast.mpr hga))
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hgn) q)
  exact Int.natCast_dvd_natCast.mp hdivZ

/-- A circulant graph `C_n(a_1, ..., a_m)` is connected if and only if
`gcd(n, a_1, ..., a_m) = 1`. -/
theorem connected_circulantGraphFin_iff (n : ℕ) [NeZero n] {m : ℕ} (a : Fin m → ℕ) :
    (circulantGraphFin n a).Connected ↔ Nat.gcd n (Finset.univ.gcd a) = 1 := by
  classical
  have hn_pos : 0 < n := NeZero.pos n
  let g := Nat.gcd n (Finset.univ.gcd a)
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n _
  have hg_dvd_a : ∀ k : Fin m, g ∣ a k := fun k ↦
    (Nat.gcd_dvd_right n _).trans (Finset.gcd_dvd (Finset.mem_univ k))
  constructor
  · intro hconn
    by_contra hne1
    have hg_gt1 : 1 < g := by
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_n hn_pos
      omega
    have hreach : (circulantGraphFin n a).Reachable 0 ⟨1 % n, Nat.mod_lt 1 hn_pos⟩ :=
      hconn.preconnected _ _
    obtain ⟨w⟩ := hreach
    have hdvd_walk : ∀ {u v : Fin n} (p : (circulantGraphFin n a).Walk u v),
        g ∣ u.val → g ∣ v.val := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | @cons x y z hxy _ ih =>
        apply ih
        rw [circulantGraphFin_adj_iff] at hxy
        rcases hxy with ⟨_, k, hk | hk⟩
        · exact dvd_fin_val_of_sub_eq_ofNat hg_dvd_n (hg_dvd_a k) hk hu
        · have hy_sub : (y.val : ℤ) ≡ (x.val : ℤ) + (a k : ℤ) [ZMOD (n : ℤ)] := by
            have hval := congrArg (fun t : Fin n ↦ (t.val : ℤ)) hk
            rw [Fin.val_sub, Fin.val_ofNat] at hval
            have hle : x.val ≤ n := x.isLt.le
            have h1 : ((n - x.val + y.val : ℕ) : ℤ) % n = ((a k % n : ℕ) : ℤ) := by
              exact_mod_cast hval
            rw [Int.natCast_add, Int.natCast_sub hle, Int.natCast_emod] at h1
            have h1' : (((n : ℤ) - x.val + y.val)) % n = (a k : ℤ) % n := by simpa using h1
            have h2 : ((y.val : ℤ) - x.val) % n = ((n : ℤ) - x.val + y.val) % n := by
              rw [show (y.val : ℤ) - x.val = ((n : ℤ) - x.val + y.val) - n by ring,
                Int.sub_emod_right]
            change (y.val : ℤ) % n = ((x.val : ℤ) + a k) % n
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
            have h3 : (y.val : ℤ) - (x.val + a k) = (y.val : ℤ) - x.val - a k := by ring
            rw [h3, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, h2, h1']
          obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hy_sub.symm
          exact Int.natCast_dvd_natCast.mp <| by
            have : (y.val : ℤ) = (x.val : ℤ) + (a k : ℤ) + (n : ℤ) * q := by linarith
            rw [this]
            exact dvd_add (dvd_add (Int.natCast_dvd_natCast.mpr hu)
              (Int.natCast_dvd_natCast.mpr (hg_dvd_a k)))
              (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hg_dvd_n) q)
    have hdvd1 := hdvd_walk w (by simp)
    have h1n : (1 : ℕ) < n := lt_of_lt_of_le hg_gt1 (Nat.le_of_dvd hn_pos hg_dvd_n)
    simp only [Nat.mod_eq_of_lt h1n] at hdvd1
    have := Nat.le_of_dvd (by omega) hdvd1
    omega
  · intro hgcd
    let S : AddSubgroup (Fin n) :=
      AddSubgroup.closure (Set.range fun k : Fin m ↦ Fin.ofNat n (a k))
    have hstep : ∀ u : Fin n, ∀ k : Fin m,
        (circulantGraphFin n a).Reachable u (u + Fin.ofNat n (a k)) := by
      intro u k
      by_cases h0 : Fin.ofNat n (a k) = 0
      · simp only [h0, add_zero]
        exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable (by
          rw [circulantGraphFin_adj_iff]
          exact ⟨fun h ↦ h0 (by simpa using h.symm), k, Or.inr (by simp)⟩)
    have hreach_mem : ∀ s ∈ S, ∀ u : Fin n, (circulantGraphFin n a).Reachable u (u + s) := by
      intro s hs
      induction hs using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact fun u ↦ hstep u k
      | zero => exact fun u ↦ by simp
      | add x y _ _ ihx ihy =>
        intro u
        rw [← add_assoc]
        exact (ihx u).trans (ihy (u + x))
      | neg x _ ihx =>
        intro u
        have h1 := ihx (u - x)
        rw [sub_add_cancel] at h1
        rw [← sub_eq_add_neg]
        exact h1.symm
    have h1_mem : Fin.ofNat n 1 ∈ S := by
      let T : Finset ℤ := insert (n : ℤ) (Finset.univ.image fun k : Fin m ↦ (a k : ℤ))
      have hT : AddSubgroup.closure (T : Set ℤ) = AddSubgroup.zmultiples (T.gcd id) :=
        Int.closure_eq_zmultiples_finsetGcd T
      have hgcdT : T.gcd id = 1 := by
        have hdiv : (T.gcd id).natAbs ∣ g := by
          apply Nat.dvd_gcd
          · have hmem : (n : ℤ) ∈ T := Finset.mem_insert_self _ _
            have hd : T.gcd id ∣ (n : ℤ) := Finset.gcd_dvd hmem
            simpa using Int.natAbs_dvd_natAbs.mpr hd
          · apply Finset.dvd_gcd
            intro k _
            have hmem : (a k : ℤ) ∈ T :=
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
            have hd : T.gcd id ∣ (a k : ℤ) := Finset.gcd_dvd hmem
            simpa using Int.natAbs_dvd_natAbs.mpr hd
        change (T.gcd id).natAbs ∣ Nat.gcd n (Finset.univ.gcd a) at hdiv
        rw [hgcd] at hdiv
        have hnn := Int.finsetGcd_nonneg (s := T) (f := id)
        have := Nat.dvd_one.mp hdiv
        omega
      have h1Z : (1 : ℤ) ∈ AddSubgroup.closure (T : Set ℤ) := by
        rw [hT, hgcdT]
        exact ⟨1, by simp⟩
      let e : ZMod n ≃+ Fin n := (ZMod.finEquiv n).symm.toAddEquiv
      let φ : ℤ →+ Fin n := e.toAddMonoidHom.comp (Int.castAddHom (ZMod n))
      have he_nat : ∀ k : ℕ, e (k : ZMod n) = Fin.ofNat n k := fun k ↦ by
        cases n with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ m' =>
          apply Fin.ext
          change (k : ZMod (m' + 1)).val = k % (m' + 1)
          rw [ZMod.val_natCast]
      have hφ_1 : φ 1 = Fin.ofNat n 1 := by
        change e ((1 : ℤ) : ZMod n) = Fin.ofNat n 1
        simpa using he_nat 1
      have hφ_mem : ∀ z ∈ AddSubgroup.closure (T : Set ℤ), φ z ∈ S := by
        intro z hz
        induction hz using AddSubgroup.closure_induction with
        | mem x hx =>
          simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
            Set.mem_insert_iff, Set.mem_range, T] at hx
          rcases hx with rfl | ⟨k, rfl⟩
          · have : φ (n : ℤ) = 0 := by
              change e (((n : ℕ) : ℤ) : ZMod n) = 0
              simp
            rw [this]
            exact S.zero_mem
          · have : φ (a k : ℤ) = Fin.ofNat n (a k) := by
              change e (((a k : ℕ) : ℤ) : ZMod n) = Fin.ofNat n (a k)
              simpa using he_nat (a k)
            rw [this]
            exact AddSubgroup.subset_closure ⟨k, rfl⟩
        | zero => simp [S.zero_mem]
        | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
        | neg x _ hx => rw [map_neg]; exact S.neg_mem hx
      rw [← hφ_1]
      exact hφ_mem 1 h1Z
    have hnsmul : ∀ k : ℕ, (k • Fin.ofNat n 1) ∈ S := fun k ↦ S.nsmul_mem h1_mem k
    have hval_nsmul : ∀ k : ℕ, (k • Fin.ofNat n 1).val = k % n := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, Fin.val_add, ih, Fin.val_ofNat, Nat.mod_add_mod,
          Nat.add_mod_mod]
    have hS_top : ∀ v : Fin n, v ∈ S := fun v ↦ by
      have hv : v.val • Fin.ofNat n 1 = v := by
        apply Fin.ext
        rw [hval_nsmul, Nat.mod_eq_of_lt v.isLt]
      rw [← hv]
      exact hnsmul v.val
    refine ⟨fun u v ↦ ?_⟩
    have hv := hreach_mem (v - u) (hS_top (v - u)) u
    simpa [add_sub_cancel] using hv

end CirculantGraphs

/-! ### 2. Quantum Probability Measures and DQUE -/

section QuantumMeasures

/-- The quantum probability measure `\mu_\psi = \sum_{v \in V} |\psi(v)|^2 \delta_v` associated
to a state `\psi \in \ell^2(V)` (`EuclideanSpace 𝕜 V`). -/
noncomputable def quantumMeasure {V 𝕜 : Type*} [Fintype V] [MeasurableSpace V] [RCLike 𝕜]
    (ψ : EuclideanSpace 𝕜 V) : Measure V :=
  ∑ v : V, ENNReal.ofReal (‖ψ v‖ ^ 2) • Measure.dirac v

theorem quantumMeasure_def {V 𝕜 : Type*} [Fintype V] [MeasurableSpace V] [RCLike 𝕜]
    (ψ : EuclideanSpace 𝕜 V) :
    quantumMeasure ψ = ∑ v : V, ENNReal.ofReal (‖ψ v‖ ^ 2) • Measure.dirac v := by
  rfl

/-- If `‖ψ‖ = 1`, then `quantumMeasure ψ` is a probability measure on `V`. -/
theorem isProbabilityMeasure_quantumMeasure {V 𝕜 : Type*} [Fintype V] [MeasurableSpace V]
    [RCLike 𝕜] {ψ : EuclideanSpace 𝕜 V} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (quantumMeasure ψ) := by
  refine ⟨?_⟩
  rw [quantumMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ sq_nonneg _)]
  have hsum : ∑ v : V, ‖ψ v‖ ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  rw [hsum, ENNReal.ofReal_one]

/-- Total quantum probability mass `\mu_\psi(S) = \sum_{v \in S} |\psi(v)|^2` on a finite subset
of vertices `S : Finset V`. -/
noncomputable def quantumVertexMass {V 𝕜 : Type*} [RCLike 𝕜]
    (ψ : EuclideanSpace 𝕜 V) (S : Finset V) : ℝ :=
  ∑ v ∈ S, ‖ψ v‖ ^ 2

theorem quantumVertexMass_def {V 𝕜 : Type*} [RCLike 𝕜]
    (ψ : EuclideanSpace 𝕜 V) (S : Finset V) :
    quantumVertexMass ψ S = ∑ v ∈ S, ‖ψ v‖ ^ 2 := by
  rfl

/-- The real value `(quantumMeasure ψ (S : Set V)).toReal` equals `quantumVertexMass ψ S`. -/
theorem quantumMeasure_apply_finset_toReal {V 𝕜 : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [RCLike 𝕜] (ψ : EuclideanSpace 𝕜 V) (S : Finset V) :
    (quantumMeasure ψ (S : Set V)).toReal = quantumVertexMass ψ S := by
  classical
  rw [quantumMeasure_def]
  have hval : (∑ v : V, ENNReal.ofReal (‖ψ v‖ ^ 2) • Measure.dirac v) (S : Set V) =
      ∑ v : V, (ENNReal.ofReal (‖ψ v‖ ^ 2) • Measure.dirac v) (S : Set V) := by
    rw [FunLike.coe_sum, Finset.sum_apply]
  rw [hval]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply,
    Finset.mem_coe, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter,
    ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ sq_nonneg _), ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun v _ ↦ sq_nonneg _), quantumVertexMass_def]

@[simp]
theorem quantumVertexMass_neg {V 𝕜 : Type*} [RCLike 𝕜]
    (ψ : EuclideanSpace 𝕜 V) (S : Finset V) :
    quantumVertexMass (-ψ) S = quantumVertexMass ψ S := by
  simp [quantumVertexMass_def]

@[simp]
theorem quantumVertexMass_smul_unit {V 𝕜 : Type*} [RCLike 𝕜]
    {c : 𝕜} (hc : ‖c‖ = 1) (ψ : EuclideanSpace 𝕜 V) (S : Finset V) :
    quantumVertexMass (c • ψ) S = quantumVertexMass ψ S := by
  simp [quantumVertexMass_def, hc]

theorem quantumVertexMass_nonneg {V 𝕜 : Type*} [RCLike 𝕜]
    (ψ : EuclideanSpace 𝕜 V) (S : Finset V) :
    0 ≤ quantumVertexMass ψ S :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem quantumVertexMass_univ_eq_one {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜]
    {ψ : EuclideanSpace 𝕜 V} (hψ : ‖ψ‖ = 1) :
    quantumVertexMass ψ Finset.univ = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq ψ
  rw [hψ, one_pow] at hsq
  simpa [quantumVertexMass_def] using hsq.symm

/-- `B` is an orthonormal eigenbasis of `G.adjMatrix 𝕜` if every basis vector `B i` is an
eigenvector of `G.adjMatrix 𝕜`. -/
def IsAdjEigenbasis {V ι : Type*} [Fintype V] [Fintype ι] (𝕜 : Type*) [RCLike 𝕜]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 V)) : Prop :=
  ∀ i : ι, ∃ μ : 𝕜, G.adjMatrix 𝕜 *ᵥ ⇑(B i) = μ • ⇑(B i)

theorem isAdjEigenbasis_def {V ι : Type*} [Fintype V] [Fintype ι] (𝕜 : Type*) [RCLike 𝕜]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 V)) :
    IsAdjEigenbasis 𝕜 G B ↔ ∀ i : ι, ∃ μ : 𝕜, G.adjMatrix 𝕜 *ᵥ ⇑(B i) = μ • ⇑(B i) :=
  Iff.rfl

@[simp]
theorem isAdjEigenbasis_iff {V ι : Type*} [Fintype V] [Fintype ι] (𝕜 : Type*) [RCLike 𝕜]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 V)) :
    IsAdjEigenbasis 𝕜 G B ↔ ∀ i : ι, ∃ μ : 𝕜, G.adjMatrix 𝕜 *ᵥ ⇑(B i) = μ • ⇑(B i) :=
  Iff.rfl

/-- `B` is an orthonormal eigenbasis of `G.lapMatrix 𝕜` if every basis vector `B i` is an
eigenvector of `G.lapMatrix 𝕜`. -/
def IsLapEigenbasis {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] (𝕜 : Type*) [RCLike 𝕜]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 V)) : Prop :=
  ∀ i : ι, ∃ ν : 𝕜, G.lapMatrix 𝕜 *ᵥ ⇑(B i) = ν • ⇑(B i)

theorem isLapEigenbasis_def {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] (𝕜 : Type*)
    [RCLike 𝕜] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 V)) :
    IsLapEigenbasis 𝕜 G B ↔ ∀ i : ι, ∃ ν : 𝕜, G.lapMatrix 𝕜 *ᵥ ⇑(B i) = ν • ⇑(B i) :=
  Iff.rfl

@[simp]
theorem isLapEigenbasis_iff {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] (𝕜 : Type*)
    [RCLike 𝕜] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 V)) :
    IsLapEigenbasis 𝕜 G B ↔ ∀ i : ι, ∃ ν : 𝕜, G.lapMatrix 𝕜 *ᵥ ⇑(B i) = ν • ⇑(B i) :=
  Iff.rfl

/-- On a `k`-regular graph, `B` is an orthonormal eigenbasis of `L(G)` if and only if `B` is an
orthonormal eigenbasis of `A(G)`. -/
theorem isLapEigenbasis_iff_isAdjEigenbasis {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (𝕜 : Type*) [RCLike 𝕜] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : G.IsRegularOfDegree k) (B : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 V)) :
    IsLapEigenbasis 𝕜 G B ↔ IsAdjEigenbasis 𝕜 G B := by
  simp only [isLapEigenbasis_iff, isAdjEigenbasis_iff, lapMatrix_mulVec_iff_adjMatrix_mulVec G hk]
  exact ⟨fun h i ↦ let ⟨ν, hν⟩ := h i; ⟨(k : 𝕜) - ν, hν⟩,
    fun h i ↦ let ⟨μ, hμ⟩ := h i; ⟨(k : 𝕜) - μ, by simpa using hμ⟩⟩

/-- Discrete quantum unique ergodicity (DQUE) for a sequence of orthonormal bases `B n`
indexed over `n ∈ 𝒜`: every sequence of basis eigenfunctions `B n (idx n hn)` (`0 < n`) and
every sequence of vertex subsets `S n ⊆ Fin n` with `|S n| / n → p` satisfies
`\mu_{B n (idx n hn)}(S n) → p` as `n → ∞` in `𝒜`. -/
def BasisFamilyExhibitsDQUE {𝕜 : Type*} [RCLike 𝕜] (𝒜 : Set ℕ) {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)]
    (B : ∀ n, OrthonormalBasis (ι n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) : Prop :=
  ∀ (p : ℝ) (S : ∀ n, Finset (Fin n)) (idx : ∀ n : ℕ, 0 < n → ι n),
    Filter.Tendsto (fun n ↦ ((S n).card : ℝ) / (n : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) →
    Filter.Tendsto
      (fun n ↦ if hn : 0 < n then quantumVertexMass (B n (idx n hn)) (S n) else 0)
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p)

theorem basisFamilyExhibitsDQUE_def {𝕜 : Type*} [RCLike 𝕜] (𝒜 : Set ℕ) {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] (B : ∀ n, OrthonormalBasis (ι n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    BasisFamilyExhibitsDQUE 𝒜 B ↔
      ∀ (p : ℝ) (S : ∀ n, Finset (Fin n)) (idx : ∀ n : ℕ, 0 < n → ι n),
        Filter.Tendsto (fun n ↦ ((S n).card : ℝ) / (n : ℝ))
          (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) →
        Filter.Tendsto
          (fun n ↦ if hn : 0 < n then quantumVertexMass (B n (idx n hn)) (S n) else 0)
          (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) :=
  Iff.rfl

/-- Measure-theoretic characterization of `BasisFamilyExhibitsDQUE` via `quantumMeasure`. -/
theorem basisFamilyExhibitsDQUE_iff_measure {𝕜 : Type*} [RCLike 𝕜] (𝒜 : Set ℕ) {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] (B : ∀ n, OrthonormalBasis (ι n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    BasisFamilyExhibitsDQUE 𝒜 B ↔
      ∀ (p : ℝ) (S : ∀ n, Finset (Fin n)) (idx : ∀ n : ℕ, 0 < n → ι n),
        Filter.Tendsto (fun n ↦ ((S n).card : ℝ) / (n : ℝ))
          (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) →
        Filter.Tendsto
          (fun n ↦ if hn : 0 < n then
            (quantumMeasure (B n (idx n hn)) (S n : Set (Fin n))).toReal else 0)
          (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) := by
  simp_rw [basisFamilyExhibitsDQUE_def, quantumMeasure_apply_finset_toReal]

private lemma basisFamilyExhibitsDQUE_transfer {𝕜 : Type*} [RCLike 𝕜] {𝒜 : Set ℕ}
    {j₁ : ℕ → Type*} {j₂ : ℕ → Type*} [∀ n, Fintype (j₁ n)] [∀ n, Fintype (j₂ n)]
    (C₁ : ∀ n, OrthonormalBasis (j₁ n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (C₂ : ∀ n, OrthonormalBasis (j₂ n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (hC : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜,
      ∃ (e : j₂ n ≃ j₁ n) (τ : j₂ n → 𝕜),
        (∀ k, ‖τ k‖ = 1) ∧ ∀ k, C₂ n k = τ k • C₁ n (e k))
    (hDQUE : BasisFamilyExhibitsDQUE 𝒜 C₁) : BasisFamilyExhibitsDQUE 𝒜 C₂ := by
  classical
  intro p S idx₂ hS
  have hnonempty : ∀ n (hn : 0 < n), Nonempty (j₁ n) := fun n hn ↦ by
    have hcard1 : Fintype.card (j₁ n) = Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
      (Module.finrank_eq_card_basis (C₁ n).toBasis).symm
    have hcard2 : Fintype.card (j₂ n) = Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
      (Module.finrank_eq_card_basis (C₂ n).toBasis).symm
    have hpos : 0 < Fintype.card (j₁ n) := by
      rw [hcard1, ← hcard2]
      exact Fintype.card_pos_iff.mpr ⟨idx₂ n hn⟩
    exact Fintype.card_pos_iff.mp hpos
  let idx₁ : ∀ n : ℕ, 0 < n → j₁ n := fun n hn ↦
    if hrel : ∃ (e : j₂ n ≃ j₁ n) (τ : j₂ n → 𝕜),
        (∀ k, ‖τ k‖ = 1) ∧ ∀ k, C₂ n k = τ k • C₁ n (e k)
    then (Classical.choose hrel) (idx₂ n hn)
    else @Classical.arbitrary (j₁ n) (hnonempty n hn)
  have hidx₁ : ∀ n (hn : 0 < n),
      (∃ (e : j₂ n ≃ j₁ n) (τ : j₂ n → 𝕜),
        (∀ k, ‖τ k‖ = 1) ∧ ∀ k, C₂ n k = τ k • C₁ n (e k)) →
      (if hn' : 0 < n then quantumVertexMass (C₁ n (idx₁ n hn')) (S n) else 0) =
        (if hn' : 0 < n then quantumVertexMass (C₂ n (idx₂ n hn')) (S n) else 0) := by
    intro n hn hrel
    simp only [dite_eq_left hn]
    dsimp [idx₁]
    rw [dite_eq_left hrel]
    have hspec := Classical.choose_spec hrel
    let τ := Classical.choose hspec
    have hτ := Classical.choose_spec hspec
    rw [hτ.2 (idx₂ n hn), quantumVertexMass_smul_unit (hτ.1 (idx₂ n hn))]
  have htend := hDQUE p S idx₁ hS
  refine Filter.Tendsto.congr' ?_ htend
  have hpos_ev : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal 𝒜, 0 < n :=
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn⟩).filter_mono inf_le_left
  filter_upwards [hC, hpos_ev] with n hn hnpos
  exact hidx₁ n hnpos hn

/-- DQUE is invariant under replacing each orthonormal basis `B n` (for eventually all `n ∈ 𝒜`)
by a permuted basis with unit-modulus scalar factors (such as `±1` signs). -/
theorem basisFamilyExhibitsDQUE_congr_unit_equiv {𝕜 : Type*} [RCLike 𝕜] {𝒜 : Set ℕ}
    {ι₁ ι₂ : ℕ → Type*} [∀ n, Fintype (ι₁ n)] [∀ n, Fintype (ι₂ n)]
    {B₁ : ∀ n, OrthonormalBasis (ι₁ n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    {B₂ : ∀ n, OrthonormalBasis (ι₂ n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hrel : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜,
      ∃ (e : ι₁ n ≃ ι₂ n) (σ : ι₁ n → 𝕜),
        (∀ i, ‖σ i‖ = 1) ∧ ∀ i, B₁ n i = σ i • B₂ n (e i)) :
    BasisFamilyExhibitsDQUE 𝒜 B₁ ↔ BasisFamilyExhibitsDQUE 𝒜 B₂ := by
  have hrel' : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜,
      ∃ (e : ι₂ n ≃ ι₁ n) (τ : ι₂ n → 𝕜),
        (∀ j, ‖τ j‖ = 1) ∧ ∀ j, B₂ n j = τ j • B₁ n (e j) := by
    refine hrel.mono fun n ⟨e, σ, hσ, hB⟩ ↦ ?_
    refine ⟨e.symm, fun j ↦ (σ (e.symm j))⁻¹, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [norm_inv, hσ, inv_one]
    · rw [hB (e.symm j), Equiv.apply_symm_apply, smul_smul, inv_mul_cancel₀, one_smul]
      intro h0
      have := hσ (e.symm j)
      simp [h0] at this
  exact ⟨basisFamilyExhibitsDQUE_transfer B₁ B₂ hrel',
    basisFamilyExhibitsDQUE_transfer B₂ B₁ hrel⟩

end QuantumMeasures

/-! ### 3. Parameterized Real Rotated Fourier Basis -/

section RotatedFourierBasis

private def flipIdx (n : ℕ) (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ i.pos⟩

private lemma flipIdx_flipIdx {n : ℕ} (i : Fin n) : flipIdx n (flipIdx n i) = i := by
  ext
  by_cases hi : i.val = 0
  · simp [flipIdx, hi]
  · have hlt := i.isLt
    simp only [flipIdx, Nat.mod_eq_of_lt (by omega : n - i.val < n)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma flipIdx_ne_self_of_pos {n : ℕ} {i : Fin n} (h0 : i.val ≠ 0) (hne : 2 * i.val ≠ n) :
    flipIdx n i ≠ i := by
  intro heq
  have hlt := i.isLt
  have hval := congrArg Fin.val heq
  simp only [flipIdx, Nat.mod_eq_of_lt (by omega : n - i.val < n)] at hval
  omega

private noncomputable def rotCoeff (n : ℕ) (θ : Fin ((n - 1) / 2) → ℝ) (i : Fin n) : ℝ × ℝ :=
  if _ : i.val = 0 then (1, 0)
  else if _ : 1 ≤ i.val ∧ i.val ≤ (n - 1) / 2 then
    let j : Fin ((n - 1) / 2) := ⟨i.val - 1, by omega⟩
    (Real.cos (θ j), Real.sin (θ j))
  else if _ : (n - 1) / 2 < i.val ∧ n < 2 * i.val then
    let j : Fin ((n - 1) / 2) := ⟨n - i.val - 1, by omega⟩
    (Real.cos (θ j), -Real.sin (θ j))
  else (1, 0)

private noncomputable def rotatedFourierVec (n : ℕ) (θ : Fin ((n - 1) / 2) → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  (rotCoeff n θ i).1 • SimpleGraph.cycleFourierBasis n i +
    (rotCoeff n θ i).2 • SimpleGraph.cycleFourierBasis n (flipIdx n i)

private lemma inner_pair_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ y₁ x₂ y₂ : E) (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (a₁ • x₁ + b₁ • y₁) (a₂ • x₂ + b₂ • y₂) =
      a₁ * a₂ * inner ℝ x₁ x₂ + a₁ * b₂ * inner ℝ x₁ y₂ +
        b₁ * a₂ * inner ℝ y₁ x₂ + b₁ * b₂ * inner ℝ y₁ y₂ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  ring

private lemma rotCoeff_zero {n : ℕ} (θ : Fin ((n - 1) / 2) → ℝ) {i : Fin n} (hi : i.val = 0) :
    rotCoeff n θ i = (1, 0) := by
  rw [rotCoeff, dite_eq_left hi]

private lemma rotCoeff_pos {n : ℕ} (θ : Fin ((n - 1) / 2) → ℝ) {i : Fin n}
    (h1 : 1 ≤ i.val) (h2 : i.val ≤ (n - 1) / 2) :
    rotCoeff n θ i = (Real.cos (θ ⟨i.val - 1, by omega⟩), Real.sin (θ ⟨i.val - 1, by omega⟩)) := by
  have hne0 : i.val ≠ 0 := by omega
  rw [rotCoeff, dite_eq_right hne0, dite_eq_left ⟨h1, h2⟩]

private lemma rotCoeff_neg {n : ℕ} (θ : Fin ((n - 1) / 2) → ℝ) {i : Fin n}
    (h1 : (n - 1) / 2 < i.val) (h2 : n < 2 * i.val) :
    rotCoeff n θ i =
      (Real.cos (θ ⟨n - i.val - 1, by omega⟩), -Real.sin (θ ⟨n - i.val - 1, by omega⟩)) := by
  have hne0 : i.val ≠ 0 := by omega
  have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ (n - 1) / 2) := by omega
  rw [rotCoeff, dite_eq_right hne0, dite_eq_right hnot, dite_eq_left ⟨h1, h2⟩]

private lemma rotCoeff_mid {n : ℕ} (θ : Fin ((n - 1) / 2) → ℝ) {i : Fin n}
    (h0 : i.val ≠ 0) (hm : 2 * i.val = n) :
    rotCoeff n θ i = (1, 0) := by
  have hnot1 : ¬ (1 ≤ i.val ∧ i.val ≤ (n - 1) / 2) := by omega
  have hnot2 : ¬ ((n - 1) / 2 < i.val ∧ n < 2 * i.val) := by omega
  rw [rotCoeff, dite_eq_right h0, dite_eq_right hnot1, dite_eq_right hnot2]

private lemma orthonormal_rotatedFourierVec (n : ℕ) (θ : Fin ((n - 1) / 2) → ℝ) :
    Orthonormal ℝ (rotatedFourierVec n θ) := by
  rw [orthonormal_iff_ite]
  let b := SimpleGraph.cycleFourierBasis n
  have hb : ∀ x y : Fin n, inner ℝ (b x) (b y) = if x = y then 1 else 0 :=
    fun x y ↦ (orthonormal_iff_ite.mp b.orthonormal) x y
  intro u v
  unfold rotatedFourierVec
  rw [inner_pair_pair]
  change (rotCoeff n θ u).1 * (rotCoeff n θ v).1 * inner ℝ (b u) (b v) +
      (rotCoeff n θ u).1 * (rotCoeff n θ v).2 * inner ℝ (b u) (b (flipIdx n v)) +
      (rotCoeff n θ u).2 * (rotCoeff n θ v).1 * inner ℝ (b (flipIdx n u)) (b v) +
      (rotCoeff n θ u).2 * (rotCoeff n θ v).2 * inner ℝ (b (flipIdx n u)) (b (flipIdx n v)) =
    if u = v then 1 else 0
  simp only [hb]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hu_lt := u.isLt
    by_cases hu0 : u.val = 0
    · rw [rotCoeff_zero θ hu0]
      norm_num
    · by_cases hum : 2 * u.val = n
      · rw [rotCoeff_mid θ hu0 hum]
        norm_num
      · have hne : flipIdx n u ≠ u := flipIdx_ne_self_of_pos hu0 hum
        simp only [ite_eq_right hne, ite_eq_right hne.symm, mul_one, mul_zero, add_zero]
        rcases lt_or_gt_of_ne hum with hlt | hgt
        · rw [rotCoeff_pos θ (by omega) (by omega)]
          dsimp only
          rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
        · rw [rotCoeff_neg θ (by omega) hgt]
          dsimp only
          linear_combination Real.cos_sq_add_sin_sq (θ ⟨n - u.val - 1, by omega⟩)
  · simp only [ite_eq_right huv]
    by_cases hufv : u = flipIdx n v
    · have hu_lt := u.isLt; have hv_lt := v.isLt
      have hv_val : v.val = n - u.val ∨ u.val = 0 ∧ v.val = 0 := by
        have hfv := congrArg Fin.val hufv
        simp only [flipIdx] at hfv
        by_cases hv0 : v.val = 0
        · right; simp [hv0] at hfv; omega
        · left; rw [Nat.mod_eq_of_lt (by omega)] at hfv; omega
      rcases hv_val with hvu | ⟨hu0, hv0⟩
      · have hu0 : u.val ≠ 0 := by
          intro h0; rw [h0, Nat.sub_zero] at hvu; omega
        have hv0 : v.val ≠ 0 := by omega
        have hne2u : 2 * u.val ≠ n := fun h2 ↦ huv (Fin.ext (by omega))
        have hfne : flipIdx n u ≠ u := flipIdx_ne_self_of_pos hu0 hne2u
        have hfu : flipIdx n u = v := by rw [hufv, flipIdx_flipIdx]
        have hfufv : flipIdx n u ≠ flipIdx n v := fun h ↦ hfne (h.trans hufv.symm)
        simp only [ite_eq_left hufv, ite_eq_left hfu, ite_eq_right hfufv,
          mul_zero, add_zero, zero_add, mul_one]
        rcases lt_or_gt_of_ne hne2u with hlt | hgt
        · rw [rotCoeff_pos θ (by omega) (by omega), rotCoeff_neg θ (by omega) (by omega)]
          have hj : u.val - 1 = n - v.val - 1 := by omega
          have hj' : (⟨u.val - 1, by omega⟩ : Fin ((n - 1) / 2)) =
              ⟨n - v.val - 1, by omega⟩ := Fin.ext hj
          dsimp only; rw [hj']; ring
        · rw [rotCoeff_neg θ (by omega) hgt, rotCoeff_pos θ (by omega) (by omega)]
          have hj : n - u.val - 1 = v.val - 1 := by omega
          have hj' : (⟨n - u.val - 1, by omega⟩ : Fin ((n - 1) / 2)) =
              ⟨v.val - 1, by omega⟩ := Fin.ext hj
          dsimp only; rw [hj']; ring
      · exfalso; exact huv (Fin.ext (by omega))
    · have hfu_ne_v : flipIdx n u ≠ v := fun h ↦ hufv (by rw [← h, flipIdx_flipIdx])
      have hfu_ne_fv : flipIdx n u ≠ flipIdx n v := fun h ↦ huv (by
        have := congrArg (flipIdx n) h; rwa [flipIdx_flipIdx, flipIdx_flipIdx] at this)
      simp only [ite_eq_right hufv, ite_eq_right hfu_ne_v, ite_eq_right hfu_ne_fv, mul_zero,
        add_zero]

/-- The parameterized real orthonormal Fourier basis `\mathcal{B}_n(\theta)` on
`EuclideanSpace ℝ (Fin n)`, coinciding with `SimpleGraph.cycleFourierBasis n` when `\theta = 0`. -/
noncomputable def rotatedFourierBasis (n : ℕ) (θ : Fin ((n - 1) / 2) → ℝ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  OrthonormalBasis.mk (orthonormal_rotatedFourierVec n θ)
    ((orthonormal_rotatedFourierVec n θ).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge

/-- Evaluation of `rotatedFourierBasis n θ` at index `0`. -/
@[simp]
theorem rotatedFourierBasis_apply_zero {n : ℕ} (hn : 0 < n) (θ : Fin ((n - 1) / 2) → ℝ) :
    rotatedFourierBasis n θ ⟨0, hn⟩ = SimpleGraph.cycleFourierBasis n ⟨0, hn⟩ := by
  simp [rotatedFourierBasis, rotatedFourierVec, rotCoeff]

/-- Cosine-sector vector `c'_j = cos θ_j • c_j + sin θ_j • s_j` of `rotatedFourierBasis n θ`
for `1 ≤ k ≤ (n - 1) / 2`. -/
theorem rotatedFourierBasis_apply_cos {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ (n - 1) / 2)
    (θ : Fin ((n - 1) / 2) → ℝ) :
    let j : Fin ((n - 1) / 2) := ⟨k - 1, by omega⟩
    let ik : Fin n := ⟨k, by omega⟩
    let ik' : Fin n := ⟨n - k, by omega⟩
    rotatedFourierBasis n θ ik =
      Real.cos (θ j) • SimpleGraph.cycleFourierBasis n ik +
        Real.sin (θ j) • SimpleGraph.cycleFourierBasis n ik' := by
  dsimp only
  rw [rotatedFourierBasis, OrthonormalBasis.coe_mk]
  have h1 : 1 ≤ (⟨k, by omega⟩ : Fin n).val := hk1
  have h2 : (⟨k, by omega⟩ : Fin n).val ≤ (n - 1) / 2 := hk2
  simp only [rotatedFourierVec, rotCoeff_pos θ h1 h2,
    flipIdx, Nat.mod_eq_of_lt (by omega : n - k < n)]

/-- Sine-sector vector `s'_j = -sin θ_j • c_j + cos θ_j • s_j` of `rotatedFourierBasis n θ`
at index `n - k` for `1 ≤ k ≤ (n - 1) / 2` (when `n` is odd, `n - k > (n - 1) / 2`). -/
theorem rotatedFourierBasis_apply_sin {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ (n - 1) / 2)
    (hodd : 2 * k < n) (θ : Fin ((n - 1) / 2) → ℝ) :
    let j : Fin ((n - 1) / 2) := ⟨k - 1, by omega⟩
    let ik : Fin n := ⟨k, by omega⟩
    let ik' : Fin n := ⟨n - k, by omega⟩
    rotatedFourierBasis n θ ik' =
      (-Real.sin (θ j)) • SimpleGraph.cycleFourierBasis n ik +
        Real.cos (θ j) • SimpleGraph.cycleFourierBasis n ik' := by
  dsimp only
  rw [rotatedFourierBasis, OrthonormalBasis.coe_mk]
  have hk_lt : k < n := by omega
  have hval : (⟨n - k, by omega⟩ : Fin n).val = n - k := rfl
  have h1 : (n - 1) / 2 < (⟨n - k, by omega⟩ : Fin n).val := by
    rw [hval]; omega
  have h2 : n < 2 * (⟨n - k, by omega⟩ : Fin n).val := by
    rw [hval]; omega
  have hrot : rotCoeff n θ ⟨n - k, by omega⟩ =
      (Real.cos (θ ⟨k - 1, by omega⟩), -Real.sin (θ ⟨k - 1, by omega⟩)) := by
    rw [rotCoeff_neg θ h1 h2]
    have hidx : n - (n - k) - 1 = k - 1 := by omega
    simp only [hidx]
  have hflip : flipIdx n ⟨n - k, by omega⟩ = ⟨k, by omega⟩ := by
    ext
    dsimp [flipIdx]
    have hsub : n - (n - k) = k := by omega
    rw [hsub, Nat.mod_eq_of_lt hk_lt]
  rw [rotatedFourierVec, hrot, hflip, add_comm, neg_smul]

/-- At `θ = 0`, `rotatedFourierBasis n 0` equals `SimpleGraph.cycleFourierBasis n`. -/
theorem rotatedFourierBasis_zero_eq (n : ℕ) :
    rotatedFourierBasis n 0 = SimpleGraph.cycleFourierBasis n := by
  apply DFunLike.coe_injective
  ext i x
  rw [rotatedFourierBasis, OrthonormalBasis.coe_mk]
  unfold rotatedFourierVec rotCoeff
  split_ifs <;> simp

end RotatedFourierBasis

end Papers.arxiv_2411_09028
