module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ethan Patrick White, "A note on
   the no-$(d+2)$-on-a-sphere problem", arXiv:2412.02866 (v1), https://arxiv.org/abs/2412.02866v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Euclidean Lattice Cubes, Spheres, Hyperplanes, and the Suk--White Conjecture

This module develops the foundational geometric and combinatorial definitions and lemmas in
`EuclideanSpace ℝ (Fin d)` for the formalization of Andrew Suk and Ethan Patrick White,
*"A note on the no-$(d+2)$-on-a-sphere problem"* (`arXiv:2412.02866v1`), under standard Lean
axioms.

We construct the integer grid cube $[n]^d$ and its isometric Euclidean embedding `latticeCube d n`,
define $(d-1)$-dimensional spheres (`IsSphere`), lower-dimensional $k$-spheres (`IsKSphere`), and
affine hyperplanes (`IsHyperplane`), prove the slice and sphere-intersection dichotomies and
circumscribed-sphere uniqueness, introduce the point-configuration predicates (`LiesOnSphere`,
`LiesOnHyperplane`, `NoKOnSphere`, `NoKOnHyperplane`, `NoSphereOrHyperplane`), establish the
elementary hyperplane-covering and origin-sphere-partition upper bounds on $[n]^d$, state
Conjecture 1.2 (`SukWhiteSphereConjecture`), and verify concrete $3$-dimensional benchmark
configurations.

## Main declarations

* `Papers.arxiv_2412_02866.intGridCube`: the integer cube $\{1, \dots, n\}^d$ in `Fin d → ℤ`.
* `Papers.arxiv_2412_02866.intToEuclidean`: isometric embedding of `Fin d → ℤ` into
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2412_02866.latticeCube`: the Euclidean lattice cube $[n]^d \subset \mathbb{R}^d$.
* `Papers.arxiv_2412_02866.IsSphere`: positive-radius spheres in `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2412_02866.IsKSphere`: $k$-dimensional spheres in `EuclideanSpace ℝ (Fin d)` as
  intersections of $(k+1)$-dimensional affine subspaces with spheres centered in the subspace.
* `Papers.arxiv_2412_02866.IsHyperplane`: $(d-1)$-dimensional affine subspaces of
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2412_02866.affineSubspace_inter_isSphere_dichotomy`,
  `Papers.arxiv_2412_02866.hyperplane_inter_isSphere_dichotomy`,
  `Papers.arxiv_2412_02866.isSphere_inter_isSphere_dichotomy`,
  `Papers.arxiv_2412_02866.exists_coord_slice_isKSphere_dichotomy`: affine slice, hyperplane
  slice, sphere-sphere intersection, and coordinate slice dichotomies.
* `Papers.arxiv_2412_02866.NoKOnSphere`, `Papers.arxiv_2412_02866.NoKOnHyperplane`,
  `Papers.arxiv_2412_02866.NoSphereOrHyperplane`: forbidden cospherical and cohyperplanar
  subset predicates.
* `Papers.arxiv_2412_02866.card_le_of_noKOnHyperplane_latticeCube`: the $(d+1)n$ upper bound for
  subsets of $[n]^d$ with no $d+2$ points on a hyperplane.
* `Papers.arxiv_2412_02866.card_le_of_noKOnSphere_latticeCube`: the $d(d+1)n^2$ upper bound for
  subsets of $[n]^d$ with no $d+2$ points on a sphere.
* `Papers.arxiv_2412_02866.SukWhiteSphereConjectureAt`,
  `Papers.arxiv_2412_02866.SukWhiteSphereConjecture`: the $\Omega(n^{d/(d+1)})$ lower-bound
  conjecture for subsets of $[n]^d$ with no $d+2$ points on a sphere or hyperplane.

## Source correspondence

* `main.tex`, Section 1 (lines 57--87): lattice cube $[n]^d$,
  $k$-spheres, spheres, hyperplanes, the $(d+1)n$ hyperplane-covering bound (line 65), and
  Conjecture 1.2 (`\label{mainconj}`, lines 79--81).
* `main.tex`, Section 4 (line 379): the $d(d+1)n^2$ origin-sphere
  partition upper bound for sets in $[n]^d$ with no $d+2$ points on a sphere.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02866

open scoped Finset

/-! ### Integer grid cube and Euclidean lattice cube $[n]^d$ -/

/-- The $d$-dimensional integer grid cube $\{1, \dots, n\}^d$ as a `Finset` of functions
`Fin d → ℤ`. -/
def intGridCube (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (1 : ℤ) (n : ℤ)

theorem intGridCube_def (d n : ℕ) :
    intGridCube d n = Fintype.piFinset fun _ ↦ Finset.Icc (1 : ℤ) (n : ℤ) := by
  rfl

@[simp, grind =]
theorem mem_intGridCube {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ intGridCube d n ↔ ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [intGridCube]

/-- The cardinality of the integer grid cube $\{1, \dots, n\}^d$ is $n^d$. -/
@[simp]
theorem card_intGridCube (d n : ℕ) : #(intGridCube d n) = n ^ d := by
  simp [intGridCube]

/-- Monotonicity of the integer grid cube $\{1, \dots, n\}^d$ in the side length $n$. -/
theorem intGridCube_mono {d m n : ℕ} (h : m ≤ n) : intGridCube d m ⊆ intGridCube d n := by
  intro x hx
  rw [mem_intGridCube] at hx ⊢
  exact fun i ↦ ⟨(hx i).1, (hx i).2.trans (Nat.cast_le.mpr h)⟩

/-- When $d \ge 1$ and $n = 0$, the integer grid cube $\{1, \dots, 0\}^d$ is empty. -/
theorem intGridCube_zero {d : ℕ} (hd : 1 ≤ d) : intGridCube d 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h0 := (mem_intGridCube.mp hx) ⟨0, hd⟩
  omega

/-- The all-ones vector belongs to $\{1, \dots, n\}^d$ whenever $n \ge 1$. -/
theorem ones_mem_intGridCube {d n : ℕ} (hn : 1 ≤ n) :
    (fun _ : Fin d ↦ (1 : ℤ)) ∈ intGridCube d n := by
  rw [mem_intGridCube]
  exact fun _ ↦ ⟨le_rfl, by exact_mod_cast hn⟩

/-- Canonical embedding of the integer lattice `Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intToEuclidean (d : ℕ) : (Fin d → ℤ) ↪ EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i : Fin d ↦ (x i : ℝ))
  inj' x y h := by
    ext i
    exact Int.cast_injective (congr_fun (congr_arg WithLp.ofLp h) i)

theorem intToEuclidean_apply (d : ℕ) (x : Fin d → ℤ) :
    intToEuclidean d x = WithLp.toLp 2 (fun i : Fin d ↦ (x i : ℝ)) := by
  rfl

@[simp, grind =]
theorem intToEuclidean_ofLp (d : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    (intToEuclidean d x).ofLp i = (x i : ℝ) := by
  rfl

/-- The embedding `intToEuclidean d` is injective. -/
theorem intToEuclidean_injective (d : ℕ) : Function.Injective (intToEuclidean d) :=
  (intToEuclidean d).injective

/-- Equality of embedded integer vectors reduces to equality in `Fin d → ℤ`. -/
theorem intToEuclidean_inj {d : ℕ} {x y : Fin d → ℤ} :
    intToEuclidean d x = intToEuclidean d y ↔ x = y :=
  (intToEuclidean d).injective.eq_iff

@[simp]
theorem intToEuclidean_zero (d : ℕ) : intToEuclidean d 0 = 0 := by
  ext i; simp

theorem intToEuclidean_add (d : ℕ) (x y : Fin d → ℤ) :
    intToEuclidean d (x + y) = intToEuclidean d x + intToEuclidean d y := by
  ext i; simp

theorem intToEuclidean_sub (d : ℕ) (x y : Fin d → ℤ) :
    intToEuclidean d (x - y) = intToEuclidean d x - intToEuclidean d y := by
  ext i; simp

/-- Squared Euclidean norm of an embedded integer vector as a sum of squared integer casts. -/
theorem norm_sq_intToEuclidean (d : ℕ) (x : Fin d → ℤ) :
    ‖intToEuclidean d x‖ ^ 2 = ∑ i : Fin d, ((x i : ℤ) : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Squared Euclidean distance between two embedded integer vectors in integer-difference cast
form. -/
theorem norm_sub_sq_intToEuclidean (d : ℕ) (x y : Fin d → ℤ) :
    ‖intToEuclidean d x - intToEuclidean d y‖ ^ 2 =
      ∑ i : Fin d, ((x i - y i : ℤ) : ℝ) ^ 2 := by
  rw [← intToEuclidean_sub, norm_sq_intToEuclidean]
  rfl

/-- Squared metric distance between two embedded integer vectors in integer-difference cast
form. -/
theorem dist_sq_intToEuclidean (d : ℕ) (x y : Fin d → ℤ) :
    dist (intToEuclidean d x) (intToEuclidean d y) ^ 2 =
      ∑ i : Fin d, ((x i - y i : ℤ) : ℝ) ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_intToEuclidean]

/-- The $d$-dimensional Euclidean lattice cube $[n]^d = \{1, \dots, n\}^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def latticeCube (d n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (intGridCube d n).map (intToEuclidean d)

theorem latticeCube_def (d n : ℕ) :
    latticeCube d n = (intGridCube d n).map (intToEuclidean d) := by
  rfl

@[simp, grind =]
theorem mem_latticeCube {d n : ℕ} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ latticeCube d n ↔ ∃ x ∈ intGridCube d n, intToEuclidean d x = p := by
  simp [latticeCube]

/-- An embedded integer vector lies in `latticeCube d n` iff it lies in `intGridCube d n`. -/
theorem intToEuclidean_mem_latticeCube {d n : ℕ} {x : Fin d → ℤ} :
    intToEuclidean d x ∈ latticeCube d n ↔ x ∈ intGridCube d n := by
  simp [latticeCube]

/-- Coordinate characterization of membership in the Euclidean lattice cube $[n]^d$. -/
theorem mem_latticeCube_iff_coords {d n : ℕ} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ latticeCube d n ↔
      ∃ x : Fin d → ℤ, (∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ)) ∧ intToEuclidean d x = p := by
  simp [mem_latticeCube, mem_intGridCube]

/-- The Euclidean lattice cube $[n]^d$ has cardinality $n^d$. -/
@[simp]
theorem card_latticeCube (d n : ℕ) : #(latticeCube d n) = n ^ d := by
  simp [latticeCube]

/-- When $d \ge 1$, the lattice cube $[0]^d$ is empty. -/
theorem latticeCube_zero {d : ℕ} (hd : 1 ≤ d) : latticeCube d 0 = ∅ := by
  simp [latticeCube, intGridCube_zero hd]

/-- Monotonicity of the Euclidean lattice cube $[n]^d$ in $n$. -/
theorem latticeCube_mono {d m n : ℕ} (h : m ≤ n) : latticeCube d m ⊆ latticeCube d n :=
  Finset.map_subset_map.mpr (intGridCube_mono h)

/-- The all-ones point $(1, \dots, 1)$ belongs to $[n]^d$ whenever $n \ge 1$. -/
theorem intToEuclidean_ones_mem {d n : ℕ} (hn : 1 ≤ n) :
    intToEuclidean d (fun _ ↦ 1) ∈ latticeCube d n :=
  intToEuclidean_mem_latticeCube.mpr (ones_mem_intGridCube hn)

/-- For $n \ge 1$, the lattice cube $[n]^d$ is nonempty. -/
theorem latticeCube_nonempty {d n : ℕ} (hn : 1 ≤ n) : (latticeCube d n).Nonempty :=
  ⟨intToEuclidean d (fun _ ↦ 1), intToEuclidean_ones_mem hn⟩

/-- Every point $p \in [n]^d$ has Euclidean norm at most $\sqrt{d}\,n$. -/
theorem norm_le_of_mem_latticeCube {d n : ℕ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ latticeCube d n) :
    ‖p‖ ≤ Real.sqrt d * n := by
  obtain ⟨x, hx, rfl⟩ := mem_latticeCube.mp hp
  rw [mem_intGridCube] at hx
  have hrhs : 0 ≤ Real.sqrt d * (n : ℝ) := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs, norm_sq_intToEuclidean, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    ∑ i : Fin d, ((x i : ℤ) : ℝ) ^ 2 ≤ ∑ _ : Fin d, (n : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : (0 : ℝ) ≤ (x i : ℝ) := by
        have := (hx i).1
        exact_mod_cast Int.le_trans (by omega) this
      have h2 : (x i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hx i).2
      exact pow_le_pow_left₀ h1 h2 2
    _ = (d : ℝ) * (n : ℝ) ^ 2 := by simp

/-- Every point $p \in [n]^d$ (for $d \ge 1$) has squared norm equal to some integer
$t \in \{1, \dots, d n^2\}$. -/
theorem exists_nat_norm_sq_of_mem_latticeCube {d n : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ latticeCube d n) :
    ∃ t ∈ Finset.Icc 1 (d * n ^ 2), ‖p‖ ^ 2 = (t : ℝ) := by
  obtain ⟨x, hx, rfl⟩ := mem_latticeCube.mp hp
  rw [mem_intGridCube] at hx
  let i₀ : Fin d := ⟨0, hd⟩
  let t : ℕ := ∑ i : Fin d, (x i).natAbs ^ 2
  refine ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have hpos : 1 ≤ (x i₀).natAbs ^ 2 := by
      have h1 : 1 ≤ (x i₀).natAbs := by have := (hx i₀).1; omega
      nlinarith
    exact hpos.trans (Finset.single_le_sum (f := fun i : Fin d ↦ (x i).natAbs ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  · calc
      t ≤ ∑ _ : Fin d, n ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left ?_ 2
        have := (hx i).1; have := (hx i).2; omega
      _ = d * n ^ 2 := by simp
  · rw [norm_sq_intToEuclidean, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnonneg : 0 ≤ x i := by have := (hx i).1; omega
    have habsZ : ((x i).natAbs : ℤ) = x i := Int.natAbs_of_nonneg hnonneg
    have habsR : ((x i).natAbs : ℝ) = ((x i : ℤ) : ℝ) := by rw [← Int.cast_natCast, habsZ]
    simp [habsR]

/-! ### Spheres, $k$-spheres, and hyperplanes in `EuclideanSpace ℝ (Fin d)` -/

/-- A $(d-1)$-dimensional sphere in `EuclideanSpace ℝ (Fin d)` is a metric sphere of strictly
positive radius. -/
def IsSphere (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ S = Metric.sphere c r

theorem isSphere_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsSphere d S = (∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ S = Metric.sphere c r) := by
  rfl

@[simp, grind =]
theorem isSphere_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsSphere d S ↔ ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ S = Metric.sphere c r := by
  rfl

/-- A $k$-dimensional sphere in `EuclideanSpace ℝ (Fin d)` is the intersection of a
$(k+1)$-dimensional affine subspace $W$ with a positive-radius metric sphere centered in $W$. -/
def IsKSphere (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    c ∈ W ∧ Module.finrank ℝ W.direction = k + 1 ∧ 0 < r ∧
      S = (W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere c r

theorem isKSphere_def (d k : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsKSphere d k S =
      (∃ (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
          (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        c ∈ W ∧ Module.finrank ℝ W.direction = k + 1 ∧ 0 < r ∧
          S = (W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere c r) := by
  rfl

@[simp, grind =]
theorem isKSphere_iff {d k : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsKSphere d k S ↔
      ∃ (W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        c ∈ W ∧ Module.finrank ℝ W.direction = k + 1 ∧ 0 < r ∧
          S = (W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere c r := by
  rfl

/-- A hyperplane in `EuclideanSpace ℝ (Fin d)` is a nonempty affine subspace whose direction has
dimension $d - 1$. -/
def IsHyperplane (d : ℕ) (H : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
    (A : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      Module.finrank ℝ A.direction = d - 1 ∧
      H = (A : Set (EuclideanSpace ℝ (Fin d)))

theorem isHyperplane_def (d : ℕ) (H : Set (EuclideanSpace ℝ (Fin d))) :
    IsHyperplane d H =
      (∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        (A : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
          Module.finrank ℝ A.direction = d - 1 ∧
          H = (A : Set (EuclideanSpace ℝ (Fin d)))) := by
  rfl

@[simp, grind =]
theorem isHyperplane_iff {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))} :
    IsHyperplane d H ↔
      ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        (A : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
          Module.finrank ℝ A.direction = d - 1 ∧
          H = (A : Set (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- For $d \ge 1$, a $(d-1)$-sphere in `EuclideanSpace ℝ (Fin d)` is the same as a sphere. -/
theorem isKSphere_pred_iff_isSphere {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsKSphere d (d - 1) S ↔ IsSphere d S := by
  rw [isKSphere_iff, isSphere_iff]
  constructor
  · rintro ⟨W, c, r, hcW, hdim, hr, rfl⟩
    have htop_dir : W.direction = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_euclideanSpace_fin, hdim]; omega
    have hW_univ : (W : Set (EuclideanSpace ℝ (Fin d))) = Set.univ := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hcW, htop_dir]
      trivial
    exact ⟨c, r, hr, by simp [hW_univ]⟩
  · rintro ⟨c, r, hr, rfl⟩
    refine ⟨⊤, c, r, AffineSubspace.mem_top ℝ _ c, ?_, hr, by simp⟩
    rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]; omega

/-- A $0$-sphere in `EuclideanSpace ℝ (Fin d)` is precisely an unordered pair of distinct
points. -/
theorem isKSphere_zero_iff_exists_pair {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsKSphere d 0 S ↔ ∃ p q : EuclideanSpace ℝ (Fin d), p ≠ q ∧ S = {p, q} := by
  rw [isKSphere_iff]
  constructor
  · rintro ⟨W, c, r, hcW, hdim, hr, rfl⟩
    have hne_bot : W.direction ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hdim; omega
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have huW : u ∈ W.direction := W.direction.smul_mem _ hvW
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hspan : Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))) = W.direction := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW)
      · rw [finrank_span_singleton hu0, hdim]
    refine ⟨c + r • u, c - r • u, ?_, ?_⟩
    · intro heq
      have hsub : (2 * r) • u = 0 := by
        have h1 : (c + r • u) - (c - r • u) = 0 := sub_eq_zero.mpr heq
        have h2 : (c + r • u) - (c - r • u) = (2 * r) • u := by module
        exact h2 ▸ h1
      rcases smul_eq_zero.mp hsub with h2r | hu
      · linarith
      · exact hu0 hu
    · ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_sphere, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxW, hdist⟩
        have hxc : x - c ∈ Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [hspan]; exact W.vsub_mem_direction hxW hcW
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hxc
        have habs : |t| = r := by
          rwa [dist_eq_norm, ← ht, norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at hdist
        rcases (abs_eq hr.le).mp habs with ht_eq | ht_eq
        · left
          rw [← ht_eq]
          calc x = c + (x - c) := by abel
            _ = c + t • u := by rw [← ht]
        · right
          calc x = c + (x - c) := by abel
            _ = c - r • u := by rw [← ht, ht_eq, neg_smul]; abel
      · rintro (rfl | rfl)
        · refine ⟨?_, ?_⟩
          · rw [add_comm]
            exact AffineSubspace.vadd_mem_of_mem_direction (W.direction.smul_mem r huW) hcW
          · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
              abs_of_pos hr]
        · refine ⟨?_, ?_⟩
          · have hmem : -(r • u) +ᵥ c ∈ W :=
              AffineSubspace.vadd_mem_of_mem_direction
                (W.direction.neg_mem (W.direction.smul_mem r huW)) hcW
            simpa [sub_eq_add_neg, add_comm] using hmem
          · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hu_norm,
              mul_one, abs_of_pos hr]
  · rintro ⟨p, q, hpq, rfl⟩
    let c : EuclideanSpace ℝ (Fin d) := (2⁻¹ : ℝ) • (p + q)
    let v : EuclideanSpace ℝ (Fin d) := (2⁻¹ : ℝ) • (p - q)
    have hpc : p - c = v := by simp only [c, v]; module
    have hqc : q - c = -v := by simp only [c, v]; module
    have hcp : c + v = p := by simp only [c, v]; module
    have hcq : c - v = q := by simp only [c, v]; module
    have hv0 : v ≠ 0 := by simp [v, sub_eq_zero, hpq]
    have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {v}
    let W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' c K
    refine ⟨W, c, ‖v‖, AffineSubspace.self_mem_mk' c K, ?_, hr, ?_⟩
    · rw [AffineSubspace.direction_mk', finrank_span_singleton hv0]
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff, SetLike.mem_coe,
        Metric.mem_sphere]
      constructor
      · rintro (hx | hx)
        · rw [hx, AffineSubspace.mem_mk']
          refine ⟨?_, by rw [dist_eq_norm, hpc]⟩
          change p - c ∈ K
          rw [hpc]
          exact Submodule.mem_span_singleton_self v
        · rw [hx, AffineSubspace.mem_mk']
          refine ⟨?_, by rw [dist_eq_norm, hqc, norm_neg]⟩
          change q - c ∈ K
          rw [hqc]
          exact K.neg_mem (Submodule.mem_span_singleton_self v)
      · rintro ⟨hxW, hdist⟩
        rw [AffineSubspace.mem_mk'] at hxW
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hxW
        have htv : x - c = t • v := ht.symm
        have habs : |t| = 1 := by
          rw [dist_eq_norm, htv, norm_smul, Real.norm_eq_abs] at hdist
          exact mul_right_cancel₀ hr.ne' (hdist.trans (one_mul ‖v‖).symm)
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with ht_eq | ht_eq
        · left
          calc x = c + (x - c) := by abel
            _ = p := by rw [htv, ht_eq, one_smul, hcp]
        · right
          calc x = c + (x - c) := by abel
            _ = q := by rw [htv, ht_eq, neg_one_smul, ← sub_eq_add_neg, hcq]

/-- For $d \ge 1$, a subset $H \subseteq \mathbb{R}^d$ is a hyperplane if and only if it is the
level set $\{x \mid \langle a, x \rangle = b\}$ of a nonzero normal vector $a$. -/
theorem isHyperplane_iff_exists_inner_eq {d : ℕ} (hd : 1 ≤ d)
    {H : Set (EuclideanSpace ℝ (Fin d))} :
    IsHyperplane d H ↔
      ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ H = {x | inner ℝ a x = b} := by
  rw [isHyperplane_iff]
  constructor
  · rintro ⟨A, ⟨p₀, hp₀⟩, hdim, rfl⟩
    have horth_dim : Module.finrank ℝ A.directionᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal A.direction
      rw [finrank_euclideanSpace_fin, hdim] at hsum; omega
    have horth_ne : A.directionᗮ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at horth_dim; omega
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hspan : Submodule.span ℝ ({a} : Set (EuclideanSpace ℝ (Fin d))) = A.directionᗮ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
      · rw [finrank_span_singleton ha_ne, horth_dim]
    have hdir : A.direction = (Submodule.span ℝ ({a} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
      rw [hspan, Submodule.orthogonal_orthogonal]
    refine ⟨a, inner ℝ a p₀, ha_ne, ?_⟩
    ext x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀, hdir,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ a (x - p₀) = 0 ↔ inner ℝ a x = inner ℝ a p₀
    rw [inner_sub_right, sub_eq_zero]
  · rintro ⟨a, b, ha, rfl⟩
    have hnorm_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    let p₀ : EuclideanSpace ℝ (Fin d) := (b / ‖a‖ ^ 2) • a
    have hp₀ : inner ℝ a p₀ = b := by
      simp only [p₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ b hnorm_sq
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Submodule.span ℝ ({a} : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' p₀ K
    refine ⟨A, ⟨p₀, AffineSubspace.self_mem_mk' p₀ K⟩, ?_, ?_⟩
    · rw [AffineSubspace.direction_mk']
      have hsum :=
        Submodule.finrank_add_finrank_orthogonal
          (Submodule.span ℝ ({a} : Set (EuclideanSpace ℝ (Fin d))))
      rw [finrank_span_singleton ha, finrank_euclideanSpace_fin] at hsum
      dsimp only [K]; omega
    · ext x
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, A, AffineSubspace.mem_mk', K,
        Submodule.mem_orthogonal_singleton_iff_inner_right]
      change inner ℝ a x = b ↔ inner ℝ a (x - p₀) = 0
      rw [inner_sub_right, hp₀, sub_eq_zero]

/-- For $d \ge 1$, every coordinate slice $\{x \in \mathbb{R}^d \mid x_i = t\}$ is a hyperplane. -/
theorem coordHyperplane_isHyperplane {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (t : ℝ) :
    IsHyperplane d {x : EuclideanSpace ℝ (Fin d) | x.ofLp i = t} := by
  rw [isHyperplane_iff_exists_inner_eq hd]
  let e : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ if j = i then (1 : ℝ) else 0)
  have he : e ≠ 0 := by
    intro h0
    have hi : e.ofLp i = 0 := congr_fun (congr_arg WithLp.ofLp h0) i
    simp [e] at hi
  refine ⟨e, t, he, ?_⟩
  ext x
  simp [e, PiLp.inner_apply]

/-! ### Affine slice, hyperplane slice, and sphere-sphere intersection dichotomies -/

/-- The intersection of a nonempty $(k+1)$-dimensional affine subspace $W$ with a sphere $S$ in
`EuclideanSpace ℝ (Fin d)` is either empty, a singleton, or a $k$-sphere. -/
theorem affineSubspace_inter_isSphere_dichotomy {d k : ℕ}
    {W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hdim : Module.finrank ℝ W.direction = k + 1)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSphere d S) :
    (W : Set (EuclideanSpace ℝ (Fin d))) ∩ S = ∅ ∨
      (∃ p, (W : Set (EuclideanSpace ℝ (Fin d))) ∩ S = {p}) ∨
      IsKSphere d k ((W : Set (EuclideanSpace ℝ (Fin d))) ∩ S) := by
  obtain ⟨c, r, hr, rfl⟩ := isSphere_iff.mp hS
  obtain ⟨p₀, hp₀⟩ := hW
  let c' : EuclideanSpace ℝ (Fin d) := W.direction.starProjection (c - p₀) + p₀
  have hc'W : c' ∈ W :=
    AffineSubspace.vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem _ _) hp₀
  have hcc'_orth : c - c' ∈ W.directionᗮ := by
    have hsub : c - c' = (c - p₀) - W.direction.starProjection (c - p₀) := by
      simp only [c']; abel
    rw [hsub]
    exact Submodule.sub_starProjection_mem_orthogonal (c - p₀)
  have hpyth : ∀ x ∈ W, dist x c ^ 2 = dist x c' ^ 2 + dist c c' ^ 2 := by
    intro x hx
    have hx_dir : x - c' ∈ W.direction := W.vsub_mem_direction hx hc'W
    have horth : inner ℝ (x - c') (c' - c) = 0 := by
      have hc'c : c' - c ∈ W.directionᗮ := by
        simpa using W.directionᗮ.neg_mem hcc'_orth
      exact Submodule.inner_right_of_mem_orthogonal hx_dir hc'c
    have hadd : (x - c') + (c' - c) = x - c := sub_add_sub_cancel x c' c
    rw [dist_eq_norm, dist_eq_norm, dist_comm c c', dist_eq_norm, ← hadd, sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  rcases lt_trichotomy (r ^ 2 - dist c c' ^ 2) 0 with hneg | hzero | hpos
  · left
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxW, hxS⟩
    rw [Metric.mem_sphere] at hxS
    have hsq := hpyth x hxW
    rw [hxS] at hsq
    linarith [sq_nonneg (dist x c')]
  · right; left
    refine ⟨c', ?_⟩
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_sphere, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxW, hxS⟩
      have hsq := hpyth x hxW
      rw [hxS] at hsq
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    · rintro rfl
      refine ⟨hc'W, ?_⟩
      have hsq : r ^ 2 = dist c c' ^ 2 := sub_eq_zero.mp hzero
      rw [dist_comm]
      nlinarith [dist_nonneg (x := c) (y := c'), hr]
  · right; right
    rw [isKSphere_iff]
    refine ⟨W, c', Real.sqrt (r ^ 2 - dist c c' ^ 2), hc'W, hdim, Real.sqrt_pos.mpr hpos, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_sphere]
    refine and_congr_right fun hxW ↦ ?_
    have hsq := hpyth x hxW
    rw [← sq_eq_sq₀ dist_nonneg hr.le, ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hpos.le, hsq]
    constructor <;> intro h <;> linarith

/-- For $d \ge 2$, the intersection of a hyperplane $H$ and a sphere $S$ in
`EuclideanSpace ℝ (Fin d)` is either empty, a singleton, or a $(d-2)$-sphere. -/
theorem hyperplane_inter_isSphere_dichotomy {d : ℕ} (hd : 2 ≤ d)
    {H S : Set (EuclideanSpace ℝ (Fin d))} (hH : IsHyperplane d H) (hS : IsSphere d S) :
    H ∩ S = ∅ ∨ (∃ p, H ∩ S = {p}) ∨ IsKSphere d (d - 2) (H ∩ S) := by
  obtain ⟨A, hAne, hAdim, rfl⟩ := isHyperplane_iff.mp hH
  exact affineSubspace_inter_isSphere_dichotomy hAne (by omega) hS

/-- For $d \ge 2$, the intersection of two distinct spheres in `EuclideanSpace ℝ (Fin d)` is
either empty, a singleton, or a $(d-2)$-sphere. -/
theorem isSphere_inter_isSphere_dichotomy {d : ℕ} (hd : 2 ≤ d)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsSphere d S₁) (h₂ : IsSphere d S₂) (hne : S₁ ≠ S₂) :
    S₁ ∩ S₂ = ∅ ∨ (∃ p, S₁ ∩ S₂ = {p}) ∨ IsKSphere d (d - 2) (S₁ ∩ S₂) := by
  obtain ⟨c₁, r₁, hr₁, hS₁⟩ := isSphere_iff.mp h₁
  obtain ⟨c₂, r₂, hr₂, hS₂⟩ := isSphere_iff.mp h₂
  by_cases hc : c₁ = c₂
  · left
    subst hc hS₁ hS₂
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx₁, hx₂⟩
    rw [Metric.mem_sphere] at hx₁ hx₂
    exact hne (by rw [← hx₁, ← hx₂])
  · let a : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • (c₂ - c₁)
    have ha : a ≠ 0 := by simp [a, sub_eq_zero, Ne.symm hc]
    let b : ℝ := r₁ ^ 2 - r₂ ^ 2 + ‖c₂‖ ^ 2 - ‖c₁‖ ^ 2
    let H : Set (EuclideanSpace ℝ (Fin d)) := {x | inner ℝ a x = b}
    have hH : IsHyperplane d H :=
      (isHyperplane_iff_exists_inner_eq (by omega)).mpr ⟨a, b, ha, rfl⟩
    have hinter : S₁ ∩ S₂ = H ∩ S₁ := by
      rw [hS₁, hS₂]
      ext x
      simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_ofPred_eq, H]
      have hdiff :
          ‖x - c₁‖ ^ 2 - ‖x - c₂‖ ^ 2 = inner ℝ a x + ‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real]
        simp only [a, real_inner_smul_left, inner_sub_left, real_inner_comm c₁ x,
          real_inner_comm c₂ x]
        ring
      constructor
      · rintro ⟨hx₁, hx₂⟩
        rw [dist_eq_norm] at hx₁ hx₂
        refine ⟨by linarith [congrArg (· ^ 2) hx₁, congrArg (· ^ 2) hx₂], by rwa [dist_eq_norm]⟩
      · rintro ⟨hxH, hx₁⟩
        refine ⟨hx₁, ?_⟩
        rw [dist_eq_norm] at hx₁ ⊢
        exact (sq_eq_sq₀ (norm_nonneg _) hr₂.le).mp (by linarith [congrArg (· ^ 2) hx₁])
    rw [hinter]
    exact hyperplane_inter_isSphere_dichotomy hd hH h₁

/-- Every $k$-sphere in `EuclideanSpace ℝ (Fin d)` with $k \ge 1$ admits a coordinate $i$ such
that every slice by a coordinate hyperplane $\{x \mid x_i = t\}$ is empty, a singleton, or a
$(k-1)$-sphere. -/
theorem exists_coord_slice_isKSphere_dichotomy {d k : ℕ} (hk : 1 ≤ k)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsKSphere d k S) :
    ∃ i : Fin d, ∀ t : ℝ,
      S ∩ {x : EuclideanSpace ℝ (Fin d) | x.ofLp i = t} = ∅ ∨
        (∃ p, S ∩ {x : EuclideanSpace ℝ (Fin d) | x.ofLp i = t} = {p}) ∨
        IsKSphere d (k - 1) (S ∩ {x : EuclideanSpace ℝ (Fin d) | x.ofLp i = t}) := by
  obtain ⟨W, c, r, hcW, hdim, hr, rfl⟩ := isKSphere_iff.mp hS
  have hne_bot : W.direction ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hex_i : ∃ i : Fin d, v.ofLp i ≠ 0 := by
    by_contra! hall; exact hv0 (PiLp.ext hall)
  obtain ⟨i, hvi⟩ := hex_i
  refine ⟨i, fun t ↦ ?_⟩
  let φ : W.direction →ₗ[ℝ] ℝ :=
    (PiLp.projₗ 2 (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) i).comp W.direction.subtype
  have hφ_surj : Function.Surjective φ := fun s ↦
    ⟨(s / v.ofLp i) • ⟨v, hvW⟩, by simp [φ, div_mul_cancel₀ s hvi]⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = (k - 1) + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, hdim] at hrn
    omega
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (LinearMap.ker φ).map W.direction.subtype
  have hK_dim : Module.finrank ℝ K = (k - 1) + 1 := by
    rw [Submodule.finrank_map_subtype_eq, hker_dim]
  let pt : EuclideanSpace ℝ (Fin d) := ((t - c.ofLp i) / v.ofLp i) • v + c
  have hpt_W : pt ∈ W :=
    AffineSubspace.vadd_mem_of_mem_direction (W.direction.smul_mem _ hvW) hcW
  have hpt_i : pt.ofLp i = t := by
    change ((t - c.ofLp i) / v.ofLp i) * v.ofLp i + c.ofLp i = t
    rw [div_mul_cancel₀ _ hvi, sub_add_cancel]
  let Wt : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' pt K
  have hWt_set :
      ((W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere c r) ∩
          {x : EuclideanSpace ℝ (Fin d) | x.ofLp i = t} =
        (Wt : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere c r := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Wt,
      AffineSubspace.mem_mk', K, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨hxW, hxS⟩, hxi⟩
      refine ⟨⟨⟨x - pt, W.vsub_mem_direction hxW hpt_W⟩, ?_, rfl⟩, hxS⟩
      change x.ofLp i - pt.ofLp i = 0
      rw [hxi, hpt_i, sub_self]
    · rintro ⟨⟨⟨u, huW⟩, hu0, hux⟩, hxS⟩
      have hx_eq : x = u + pt := eq_add_of_sub_eq hux.symm
      refine ⟨⟨hx_eq ▸ AffineSubspace.vadd_mem_of_mem_direction huW hpt_W, hxS⟩, ?_⟩
      have hui : u.ofLp i = 0 := hu0
      rw [hx_eq]
      change u.ofLp i + pt.ofLp i = t
      rw [hui, zero_add, hpt_i]
  rw [hWt_set]
  refine affineSubspace_inter_isSphere_dichotomy ⟨pt, AffineSubspace.self_mem_mk' pt K⟩ ?_
    (isSphere_iff.mpr ⟨c, r, hr, rfl⟩)
  rwa [AffineSubspace.direction_mk']

/-! ### 1-dimensional spheres, collinearity, and circumsphere uniqueness -/

/-- In `EuclideanSpace ℝ (Fin 1)`, a sphere is precisely an unordered pair of distinct points. -/
theorem isSphere_one_iff_exists_pair {S : Set (EuclideanSpace ℝ (Fin 1))} :
    IsSphere 1 S ↔ ∃ p q : EuclideanSpace ℝ (Fin 1), p ≠ q ∧ S = {p, q} := by
  rw [← isKSphere_pred_iff_isSphere (by decide : 1 ≤ 1), Nat.sub_self,
    isKSphere_zero_iff_exists_pair]

/-- Any finite subset of a $0$-sphere in `EuclideanSpace ℝ (Fin d)` has at most $2$ points. -/
theorem card_le_two_of_subset_isKSphere_zero {d : ℕ} {T : Finset (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsKSphere d 0 S)
    (hT : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S) :
    #T ≤ 2 := by
  classical
  obtain ⟨p, q, _, rfl⟩ := isKSphere_zero_iff_exists_pair.mp hS
  have hsub : T ⊆ ({p, q} : Finset (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ by simpa using hT hx
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le p {q})

/-- Any finite subset of a sphere in `EuclideanSpace ℝ (Fin 1)` has at most $2$ points. -/
theorem card_le_two_of_subset_isSphere_one {T : Finset (EuclideanSpace ℝ (Fin 1))}
    {S : Set (EuclideanSpace ℝ (Fin 1))} (hS : IsSphere 1 S)
    (hT : (T : Set (EuclideanSpace ℝ (Fin 1))) ⊆ S) :
    #T ≤ 2 :=
  card_le_two_of_subset_isKSphere_zero
    ((isKSphere_pred_iff_isSphere (by decide : 1 ≤ 1)).mpr hS) hT

/-- Three pairwise distinct points on a sphere in `EuclideanSpace ℝ (Fin d)` cannot be
collinear. -/
theorem not_collinear_of_mem_isSphere {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsSphere d S) {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin d)}
    (h₁ : p₁ ∈ S) (h₂ : p₂ ∈ S) (h₃ : p₃ ∈ S)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨c, r, _, rfl⟩ := isSphere_iff.mp hS
  have hcosph : EuclideanGeometry.Cospherical (Metric.sphere c r) := ⟨c, r, fun _ hp ↦ hp⟩
  have haff := hcosph.affineIndependent_of_mem_of_ne h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  rw [affineIndependent_iff_not_collinear] at haff
  have hrange :
      Set.range ![p₁, p₂, p₃] = ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x; simp only [Set.mem_range, Matrix.cons_val_fin_one, Fin.exists_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hrange] at haff

/-- A collinear finite subset of a sphere in `EuclideanSpace ℝ (Fin d)` has cardinality at most
$2$. -/
theorem card_le_two_of_collinear_of_subset_isSphere {d : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsSphere d S) (hT : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S)
    (hcol : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) :
    #T ≤ 2 := by
  by_contra hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card.mp (Nat.lt_of_not_ge hgt)
  have hsub : ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin d))) ⊆ (T : Set _) := by
    rintro x (rfl | rfl | rfl) <;> assumption
  exact not_collinear_of_mem_isSphere hS (hT hp₁) (hT hp₂) (hT hp₃) h₁₂ h₁₃ h₂₃
    (hcol.subset hsub)

/-- At most one sphere in `EuclideanSpace ℝ (Fin d)` can contain a nonempty set $T$ whose
`vectorSpan` is all of `EuclideanSpace ℝ (Fin d)`. -/
theorem eq_of_isSphere_of_subset_of_vectorSpan_eq_top {d : ℕ}
    {T S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty)
    (hspan : vectorSpan ℝ T = ⊤) (h₁ : IsSphere d S₁) (h₂ : IsSphere d S₂)
    (hTS₁ : T ⊆ S₁) (hTS₂ : T ⊆ S₂) :
    S₁ = S₂ := by
  obtain ⟨p₀, hp₀⟩ := hT
  obtain ⟨c₁, r₁, _, rfl⟩ := isSphere_iff.mp h₁
  obtain ⟨c₂, r₂, _, rfl⟩ := isSphere_iff.mp h₂
  let s₁ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)) := ⟨c₁, r₁⟩
  let s₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)) := ⟨c₂, r₂⟩
  have horth : vectorSpan ℝ T ≤
      (Submodule.span ℝ ({c₂ - c₁} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
    rintro v ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hp₁ : p ∈ s₁ := hTS₁ hp
    have hp₀₁ : p₀ ∈ s₁ := hTS₁ hp₀
    have hp₂ : p ∈ s₂ := hTS₂ hp
    have hp₀₂ : p₀ ∈ s₂ := hTS₂ hp₀
    simpa [s₁, s₂, real_inner_comm] using
      EuclideanGeometry.inner_vsub_vsub_of_mem_sphere_of_mem_sphere hp₀₁ hp₁ hp₀₂ hp₂
  rw [hspan, top_le_iff] at horth
  have hcc : c₁ = c₂ := by
    have hmem : c₂ - c₁ ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := trivial
    rw [← horth, Submodule.mem_orthogonal_singleton_iff_inner_left,
      inner_self_eq_zero, sub_eq_zero] at hmem
    exact hmem.symm
  subst hcc
  have hr_eq : r₁ = r₂ := (hTS₁ hp₀ : dist p₀ c₁ = r₁).symm.trans (hTS₂ hp₀)
  rw [hr_eq]

/-- Any $d + 1$ affinely independent points in `EuclideanSpace ℝ (Fin d)` lie on at most one
sphere. -/
theorem eq_of_isSphere_of_affineIndependent {d : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hcard : #T = d + 1) (haff : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)))
    (h₁ : IsSphere d S₁) (h₂ : IsSphere d S₂)
    (hTS₁ : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S₁)
    (hTS₂ : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S₂) :
    S₁ = S₂ := by
  have hne : (T : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos, hcard]; omega
  have hspan : vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hfr := haff.finrank_vectorSpan (n := d) (by simpa using hcard)
    have hset :
        Set.range ((↑) : T → EuclideanSpace ℝ (Fin d)) =
          (T : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x; simp
    have hcongr :=
      congr_arg (fun s : Set (EuclideanSpace ℝ (Fin d)) ↦ Module.finrank ℝ (vectorSpan ℝ s)) hset
    rw [finrank_euclideanSpace_fin, ← hcongr, hfr]
  exact eq_of_isSphere_of_subset_of_vectorSpan_eq_top hne hspan h₁ h₂ hTS₁ hTS₂

/-! ### Point-configuration predicates -/

/-- A finite point set $T \subseteq \mathbb{R}^d$ lies on a common sphere. -/
def LiesOnSphere (d : ℕ) (T : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ S, IsSphere d S ∧ (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S

theorem liesOnSphere_def (d : ℕ) (T : Finset (EuclideanSpace ℝ (Fin d))) :
    LiesOnSphere d T = (∃ S, IsSphere d S ∧ (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S) := by
  rfl

@[simp, grind =]
theorem liesOnSphere_iff {d : ℕ} {T : Finset (EuclideanSpace ℝ (Fin d))} :
    LiesOnSphere d T ↔ ∃ S, IsSphere d S ∧ (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
  rfl

/-- Subset monotonicity of `LiesOnSphere`. -/
theorem LiesOnSphere.mono {d : ℕ} {T₁ T₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (h : T₁ ⊆ T₂) (hT₂ : LiesOnSphere d T₂) :
    LiesOnSphere d T₁ := by
  obtain ⟨S, hS, hsub⟩ := hT₂
  exact ⟨S, hS, Set.Subset.trans (Finset.coe_subset.mpr h) hsub⟩

/-- A finite point set $T \subseteq \mathbb{R}^d$ lies on a common hyperplane. -/
def LiesOnHyperplane (d : ℕ) (T : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ H, IsHyperplane d H ∧ (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ H

theorem liesOnHyperplane_def (d : ℕ) (T : Finset (EuclideanSpace ℝ (Fin d))) :
    LiesOnHyperplane d T =
      (∃ H, IsHyperplane d H ∧ (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ H) := by
  rfl

@[simp, grind =]
theorem liesOnHyperplane_iff {d : ℕ} {T : Finset (EuclideanSpace ℝ (Fin d))} :
    LiesOnHyperplane d T ↔
      ∃ H, IsHyperplane d H ∧ (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ H := by
  rfl

/-- Subset monotonicity of `LiesOnHyperplane`. -/
theorem LiesOnHyperplane.mono {d : ℕ} {T₁ T₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (h : T₁ ⊆ T₂) (hT₂ : LiesOnHyperplane d T₂) :
    LiesOnHyperplane d T₁ := by
  obtain ⟨H, hH, hsub⟩ := hT₂
  exact ⟨H, hH, Set.Subset.trans (Finset.coe_subset.mpr h) hsub⟩

/-- No $m$-element subset of $P \subseteq \mathbb{R}^d$ lies on a common sphere. -/
def NoKOnSphere (d m : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ T ⊆ P, #T = m → ¬ LiesOnSphere d T

theorem noKOnSphere_def (d m : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) :
    NoKOnSphere d m P = (∀ T ⊆ P, #T = m → ¬ LiesOnSphere d T) := by
  rfl

@[simp, grind =]
theorem noKOnSphere_iff {d m : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))} :
    NoKOnSphere d m P ↔ ∀ T ⊆ P, #T = m → ¬ LiesOnSphere d T := by
  rfl

/-- Subset monotonicity of `NoKOnSphere`. -/
theorem NoKOnSphere.mono {d m : ℕ} {P₁ P₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (h : P₁ ⊆ P₂) (hP₂ : NoKOnSphere d m P₂) :
    NoKOnSphere d m P₁ :=
  fun T hT hm ↦ hP₂ T (hT.trans h) hm

/-- No $m$-element subset of $P \subseteq \mathbb{R}^d$ lies on a common hyperplane. -/
def NoKOnHyperplane (d m : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ T ⊆ P, #T = m → ¬ LiesOnHyperplane d T

theorem noKOnHyperplane_def (d m : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) :
    NoKOnHyperplane d m P = (∀ T ⊆ P, #T = m → ¬ LiesOnHyperplane d T) := by
  rfl

@[simp, grind =]
theorem noKOnHyperplane_iff {d m : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))} :
    NoKOnHyperplane d m P ↔ ∀ T ⊆ P, #T = m → ¬ LiesOnHyperplane d T := by
  rfl

/-- Subset monotonicity of `NoKOnHyperplane`. -/
theorem NoKOnHyperplane.mono {d m : ℕ} {P₁ P₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (h : P₁ ⊆ P₂) (hP₂ : NoKOnHyperplane d m P₂) :
    NoKOnHyperplane d m P₁ :=
  fun T hT hm ↦ hP₂ T (hT.trans h) hm

/-- No $m$-element subset of $P \subseteq \mathbb{R}^d$ lies on a common sphere or hyperplane. -/
def NoSphereOrHyperplane (d m : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  NoKOnSphere d m P ∧ NoKOnHyperplane d m P

theorem noSphereOrHyperplane_def (d m : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d))) :
    NoSphereOrHyperplane d m P = (NoKOnSphere d m P ∧ NoKOnHyperplane d m P) := by
  rfl

@[simp, grind =]
theorem noSphereOrHyperplane_iff {d m : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))} :
    NoSphereOrHyperplane d m P ↔ NoKOnSphere d m P ∧ NoKOnHyperplane d m P := by
  rfl

/-- Subset monotonicity of `NoSphereOrHyperplane`. -/
theorem NoSphereOrHyperplane.mono {d m : ℕ} {P₁ P₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (h : P₁ ⊆ P₂) (hP₂ : NoSphereOrHyperplane d m P₂) :
    NoSphereOrHyperplane d m P₁ :=
  ⟨hP₂.1.mono h, hP₂.2.mono h⟩

/-- Any point set of cardinality strictly smaller than $m$ vacuously satisfies `NoKOnSphere`. -/
theorem noKOnSphere_of_card_lt {d m : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))} (h : #P < m) :
    NoKOnSphere d m P := by
  intro T hT hm
  have := Finset.card_le_card hT
  omega

/-- Any point set of cardinality strictly smaller than $m$ vacuously satisfies
`NoKOnHyperplane`. -/
theorem noKOnHyperplane_of_card_lt {d m : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    (h : #P < m) :
    NoKOnHyperplane d m P := by
  intro T hT hm
  have := Finset.card_le_card hT
  omega

/-- Any point set of cardinality strictly smaller than $m$ vacuously satisfies
`NoSphereOrHyperplane`. -/
theorem noSphereOrHyperplane_of_card_lt {d m : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    (h : #P < m) :
    NoSphereOrHyperplane d m P :=
  ⟨noKOnSphere_of_card_lt h, noKOnHyperplane_of_card_lt h⟩

/-- For $d \ge 1$, a finite set $T \subseteq \mathbb{R}^d$ lies on a hyperplane if and only if
the dimension of its `vectorSpan` is at most $d - 1$. -/
theorem liesOnHyperplane_iff_finrank_vectorSpan_le {d : ℕ} (hd : 1 ≤ d)
    {T : Finset (EuclideanSpace ℝ (Fin d))} :
    LiesOnHyperplane d T ↔
      Module.finrank ℝ (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) ≤ d - 1 := by
  constructor
  · rintro ⟨H, hH, hTH⟩
    obtain ⟨A, _, hAdim, rfl⟩ := isHyperplane_iff.mp hH
    have hle : vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))) ≤ A.direction := by
      rw [← direction_affineSpan]
      exact AffineSubspace.direction_le (affineSpan_le.mpr hTH)
    exact (Submodule.finrank_mono hle).trans_eq hAdim
  · intro hfr
    rcases T.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · let i₀ : Fin d := ⟨0, hd⟩
      exact ⟨{x | x.ofLp i₀ = 0}, coordHyperplane_isHyperplane hd i₀ 0, by simp⟩
    · let V := vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d)))
      have horth_pos : 1 ≤ Module.finrank ℝ Vᗮ := by
        have hsum := Submodule.finrank_add_finrank_orthogonal V
        rw [finrank_euclideanSpace_fin] at hsum
        dsimp only [V] at hsum ⊢
        omega
      have horth_ne : Vᗮ ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at horth_pos; omega
      obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      refine ⟨{x | inner ℝ a x = inner ℝ a p₀},
        (isHyperplane_iff_exists_inner_eq hd).mpr ⟨a, inner ℝ a p₀, ha_ne, rfl⟩, ?_⟩
      intro x hx
      rw [Set.mem_ofPred_eq]
      have hxp₀ : x - p₀ ∈ V := vsub_mem_vectorSpan ℝ hx hp₀
      have h0 : inner ℝ a (x - p₀) = 0 :=
        Submodule.inner_left_of_mem_orthogonal hxp₀ ha_mem
      rwa [inner_sub_right, sub_eq_zero] at h0

/-- For $d \ge 1$, a $(d+1)$-element subset $T \subseteq \mathbb{R}^d$ fails to be affinely
independent if and only if it lies on a common hyperplane. -/
theorem not_affineIndependent_iff_liesOnHyperplane {d : ℕ} (hd : 1 ≤ d)
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hcard : #T = d + 1) :
    ¬ AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) ↔ LiesOnHyperplane d T := by
  have hset :
      Set.range ((↑) : T → EuclideanSpace ℝ (Fin d)) =
        (T : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x; simp
  have hcongr :=
    congr_arg (fun s : Set (EuclideanSpace ℝ (Fin d)) ↦ Module.finrank ℝ (vectorSpan ℝ s)) hset
  rw [liesOnHyperplane_iff_finrank_vectorSpan_le hd,
    affineIndependent_iff_finrank_vectorSpan_eq ℝ ((↑) : T → EuclideanSpace ℝ (Fin d))
      (n := d) (by simpa using hcard), hcongr]
  have hle : Module.finrank ℝ (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) ≤ d := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))))
  omega

/-! ### Elementary upper bounds on $[n]^d$ -/

/-- Any subset $P \subseteq [n]^d$ ($d \ge 1$) with no $d + 2$ points on a hyperplane has
cardinality at most $(d + 1) n$, proved by covering $[n]^d$ with $n$ coordinate hyperplanes. -/
theorem card_le_of_noKOnHyperplane_latticeCube {d n : ℕ} (hd : 1 ≤ d)
    {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : P ⊆ latticeCube d n) (hno : NoKOnHyperplane d (d + 2) P) :
    #P ≤ (d + 1) * n := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let slice : ℤ → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ P.filter fun p ↦ p.ofLp i₀ = (k : ℝ)
  have hcov : P ⊆ (Finset.Icc (1 : ℤ) (n : ℤ)).biUnion slice := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_latticeCube.mp (hP hp)
    exact Finset.mem_biUnion.mpr
      ⟨x i₀, Finset.mem_Icc.mpr (mem_intGridCube.mp hx i₀), by simp [slice, hp]⟩
  have hslice_le : ∀ k ∈ Finset.Icc (1 : ℤ) (n : ℤ), #(slice k) ≤ d + 1 := by
    intro k _
    by_contra hgt
    obtain ⟨T, hTslice, hTcard⟩ :=
      Finset.exists_subset_card_eq (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
    refine hno T (hTslice.trans (Finset.filter_subset _ P)) hTcard
      ⟨{x | x.ofLp i₀ = (k : ℝ)}, coordHyperplane_isHyperplane hd i₀ (k : ℝ), ?_⟩
    exact fun x hx ↦ (Finset.mem_filter.mp (hTslice hx)).2
  calc
    #P ≤ #((Finset.Icc (1 : ℤ) (n : ℤ)).biUnion slice) := Finset.card_le_card hcov
    _ ≤ ∑ k ∈ Finset.Icc (1 : ℤ) (n : ℤ), #(slice k) := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.Icc (1 : ℤ) (n : ℤ), (d + 1) := Finset.sum_le_sum hslice_le
    _ = #(Finset.Icc (1 : ℤ) (n : ℤ)) * (d + 1) := by simp
    _ = (d + 1) * n := by
      rw [Int.card_Icc]
      have : ((n : ℤ) + 1 - 1).toNat = n := by omega
      rw [this, mul_comm]

/-- Any subset $P \subseteq [n]^d$ ($d \ge 1$) with no $d + 2$ points on a sphere has cardinality
at most $d (d + 1) n^2$, proved by partitioning $P$ across the $d n^2$ origin-centered spheres of
radii $\sqrt{t}$ for $1 \le t \le d n^2$. -/
theorem card_le_of_noKOnSphere_latticeCube {d n : ℕ} (hd : 1 ≤ d)
    {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : P ⊆ latticeCube d n) (hno : NoKOnSphere d (d + 2) P) :
    #P ≤ d * (d + 1) * n ^ 2 := by
  classical
  let shell : ℕ → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ P.filter fun p ↦ ‖p‖ ^ 2 = (t : ℝ)
  have hcov : P ⊆ (Finset.Icc 1 (d * n ^ 2)).biUnion shell := by
    intro p hp
    obtain ⟨t, ht, hnorm⟩ := exists_nat_norm_sq_of_mem_latticeCube hd (hP hp)
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hp, hnorm⟩⟩
  have hshell_le : ∀ t ∈ Finset.Icc 1 (d * n ^ 2), #(shell t) ≤ d + 1 := by
    intro t ht
    have ht_pos : (0 : ℝ) < Real.sqrt t :=
      Real.sqrt_pos.mpr (by exact_mod_cast (Finset.mem_Icc.mp ht).1)
    by_contra hgt
    obtain ⟨T, hTshell, hTcard⟩ :=
      Finset.exists_subset_card_eq (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
    refine hno T (hTshell.trans (Finset.filter_subset _ P)) hTcard
      ⟨Metric.sphere 0 (Real.sqrt t), ⟨0, Real.sqrt t, ht_pos, rfl⟩, ?_⟩
    intro p hp
    rw [Metric.mem_sphere, dist_zero_right,
      ← sq_eq_sq₀ (norm_nonneg p) (Real.sqrt_nonneg t),
      Real.sq_sqrt (Nat.cast_nonneg t)]
    exact (Finset.mem_filter.mp (hTshell hp)).2
  calc
    #P ≤ #((Finset.Icc 1 (d * n ^ 2)).biUnion shell) := Finset.card_le_card hcov
    _ ≤ ∑ t ∈ Finset.Icc 1 (d * n ^ 2), #(shell t) := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.Icc 1 (d * n ^ 2), (d + 1) := Finset.sum_le_sum hshell_le
    _ = #(Finset.Icc 1 (d * n ^ 2)) * (d + 1) := by simp
    _ = d * (d + 1) * n ^ 2 := by rw [Nat.card_Icc, Nat.add_sub_cancel]; ring

/-! ### Suk--White Sphere Conjecture -/

/-- For a fixed ambient dimension $d$, the Suk--White sphere conjecture asserts the existence of
a constant $c > 0$ such that for every integer $n \ge 1$, the lattice cube $[n]^d$ contains a
subset of cardinality at least $c n^{d/(d+1)}$ with no $d + 2$ points on a sphere or a
hyperplane. -/
def SukWhiteSphereConjectureAt (d : ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    ∃ P ⊆ latticeCube d n,
      c * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ (#P : ℝ) ∧
        NoSphereOrHyperplane d (d + 2) P

theorem sukWhiteSphereConjectureAt_def (d : ℕ) :
    SukWhiteSphereConjectureAt d =
      (∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        ∃ P ⊆ latticeCube d n,
          c * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ (#P : ℝ) ∧
            NoSphereOrHyperplane d (d + 2) P) := by
  rfl

@[simp, grind =]
theorem sukWhiteSphereConjectureAt_iff {d : ℕ} :
    SukWhiteSphereConjectureAt d ↔
      ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        ∃ P ⊆ latticeCube d n,
          c * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ (#P : ℝ) ∧
            NoSphereOrHyperplane d (d + 2) P := by
  rfl

/-- The Suk--White sphere conjecture across all dimensions $d \ge 3$: for every integer $d \ge 3$,
the lattice cube $[n]^d$ contains a subset of size $\Omega(n^{d/(d+1)})$ with no $d + 2$ points on
a sphere or a hyperplane. -/
def SukWhiteSphereConjecture : Prop :=
  ∀ d : ℕ, 3 ≤ d → SukWhiteSphereConjectureAt d

theorem sukWhiteSphereConjecture_def :
    SukWhiteSphereConjecture = (∀ d : ℕ, 3 ≤ d → SukWhiteSphereConjectureAt d) := by
  rfl

@[simp, grind =]
theorem sukWhiteSphereConjecture_iff :
    SukWhiteSphereConjecture ↔ ∀ d : ℕ, 3 ≤ d → SukWhiteSphereConjectureAt d := by
  rfl

/-! ### Concrete $3$-dimensional benchmark configurations -/

/-- The four-vertex standard corner simplex $\{(1,1,1), (2,1,1), (1,2,1), (1,1,2)\}$ inside
$[2]^3$. -/
noncomputable def cornerSimplex3 : Finset (EuclideanSpace ℝ (Fin 3)) :=
  {intToEuclidean 3 ![1, 1, 1],
   intToEuclidean 3 ![2, 1, 1],
   intToEuclidean 3 ![1, 2, 1],
   intToEuclidean 3 ![1, 1, 2]}

private lemma intToEuclidean_vec3_ne {x y : Fin 3 → ℤ} (h : ∃ i : Fin 3, x i ≠ y i) :
    intToEuclidean 3 x ≠ intToEuclidean 3 y := by
  obtain ⟨i, hi⟩ := h
  exact fun heq ↦ hi (congr_fun (intToEuclidean_injective 3 heq) i)

/-- The corner simplex `cornerSimplex3` is contained in `[2]^3`. -/
theorem cornerSimplex3_subset_latticeCube : cornerSimplex3 ⊆ latticeCube 3 2 := by
  intro p hp
  simp only [cornerSimplex3, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    · rw [intToEuclidean_mem_latticeCube, mem_intGridCube]
      intro i; fin_cases i <;> decide

/-- The corner simplex `cornerSimplex3` consists of exactly $4$ distinct points. -/
theorem card_cornerSimplex3 : #cornerSimplex3 = 4 := by
  have h01 := intToEuclidean_vec3_ne (x := ![1, 1, 1]) (y := ![2, 1, 1]) ⟨0, by decide⟩
  have h02 := intToEuclidean_vec3_ne (x := ![1, 1, 1]) (y := ![1, 2, 1]) ⟨1, by decide⟩
  have h03 := intToEuclidean_vec3_ne (x := ![1, 1, 1]) (y := ![1, 1, 2]) ⟨2, by decide⟩
  have h12 := intToEuclidean_vec3_ne (x := ![2, 1, 1]) (y := ![1, 2, 1]) ⟨0, by decide⟩
  have h13 := intToEuclidean_vec3_ne (x := ![2, 1, 1]) (y := ![1, 1, 2]) ⟨0, by decide⟩
  have h23 := intToEuclidean_vec3_ne (x := ![1, 2, 1]) (y := ![1, 1, 2]) ⟨1, by decide⟩
  simp [cornerSimplex3, h01, h02, h03, h12, h13, h23]

/-- The $4$ vertices of `cornerSimplex3` do not lie on any common hyperplane in $\mathbb{R}^3$. -/
theorem not_liesOnHyperplane_cornerSimplex3 : ¬ LiesOnHyperplane 3 cornerSimplex3 := by
  rintro ⟨H, hH, hsub⟩
  obtain ⟨a, b, ha, rfl⟩ := (isHyperplane_iff_exists_inner_eq (by decide : 1 ≤ 3)).mp hH
  have hinner : ∀ x : Fin 3 → ℤ,
      inner ℝ a (intToEuclidean 3 x) =
        (x 0 : ℝ) * a.ofLp 0 + (x 1 : ℝ) * a.ofLp 1 + (x 2 : ℝ) * a.ofLp 2 := by
    intro x
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hp0 : inner ℝ a (intToEuclidean 3 ![1, 1, 1]) = b := hsub (by simp [cornerSimplex3])
  have hp1 : inner ℝ a (intToEuclidean 3 ![2, 1, 1]) = b := hsub (by simp [cornerSimplex3])
  have hp2 : inner ℝ a (intToEuclidean 3 ![1, 2, 1]) = b := hsub (by simp [cornerSimplex3])
  have hp3 : inner ℝ a (intToEuclidean 3 ![1, 1, 2]) = b := hsub (by simp [cornerSimplex3])
  rw [hinner] at hp0 hp1 hp2 hp3
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hp0 hp1 hp2 hp3
  apply ha
  ext i
  fin_cases i <;> dsimp <;> linarith

/-- The $4$ vertices of `cornerSimplex3` are affinely independent in $\mathbb{R}^3$, hence no $4$
points of `cornerSimplex3` lie on a hyperplane. -/
theorem affineIndependent_cornerSimplex3 :
    AffineIndependent ℝ ((↑) : cornerSimplex3 → EuclideanSpace ℝ (Fin 3)) := by
  by_contra hnot
  exact not_liesOnHyperplane_cornerSimplex3
    ((not_affineIndependent_iff_liesOnHyperplane (by decide : 1 ≤ 3) card_cornerSimplex3).mp hnot)

/-- `cornerSimplex3` satisfies `NoKOnHyperplane 3 4`. -/
theorem noKOnHyperplane_cornerSimplex3 : NoKOnHyperplane 3 4 cornerSimplex3 := by
  intro T hT hcard
  have hTeq : T = cornerSimplex3 :=
    Finset.eq_of_subset_of_card_le hT (by rw [card_cornerSimplex3, hcard])
  rw [hTeq]
  exact not_liesOnHyperplane_cornerSimplex3

private noncomputable def cubeSphereCenter3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun _ : Fin 3 ↦ (3 / 2 : ℝ))

private lemma subset_cubeSphere3 :
    (latticeCube 3 2 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.sphere cubeSphereCenter3 (Real.sqrt (3 / 4)) := by
  have hr : (0 : ℝ) < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_latticeCube.mp hp
  rw [mem_intGridCube] at hx
  rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr.le,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  have hsq : ∀ i : Fin 3, ((intToEuclidean 3 x - cubeSphereCenter3).ofLp i) ^ 2 = 1 / 4 := by
    intro i
    have hi := hx i
    have hcases : x i = 1 ∨ x i = 2 := by omega
    rcases hcases with h1 | h2
    · change ((x i : ℝ) - 3 / 2) ^ 2 = 1 / 4
      rw [h1]; norm_num
    · change ((x i : ℝ) - 3 / 2) ^ 2 = 1 / 4
      rw [h2]; norm_num
  have h0 := hsq 0
  have h1 := hsq 1
  have h2 := hsq 2
  change ((intToEuclidean 3 x - cubeSphereCenter3).ofLp 0) ^ 2 +
      ((intToEuclidean 3 x - cubeSphereCenter3).ofLp 1) ^ 2 +
      ((intToEuclidean 3 x - cubeSphereCenter3).ofLp 2) ^ 2 = 3 / 4
  linarith

/-- Every point of `[2]^3` lies on the sphere centered at $(3/2, 3/2, 3/2)$ of radius
$\sqrt{3}/2$. -/
theorem liesOnSphere_latticeCube_three_two : LiesOnSphere 3 (latticeCube 3 2) :=
  ⟨Metric.sphere cubeSphereCenter3 (Real.sqrt (3 / 4)),
    ⟨cubeSphereCenter3, Real.sqrt (3 / 4), Real.sqrt_pos.mpr (by norm_num), rfl⟩,
    subset_cubeSphere3⟩

/-- The $4$-point simplex `cornerSimplex3` lies on a sphere in $\mathbb{R}^3$, so
`NoKOnSphere 3 4 cornerSimplex3` is false. -/
theorem liesOnSphere_cornerSimplex3 : LiesOnSphere 3 cornerSimplex3 :=
  liesOnSphere_latticeCube_three_two.mono cornerSimplex3_subset_latticeCube

/-- Negative benchmark: `[2]^3` fails `NoSphereOrHyperplane 3 5` because all $8$ of its points lie
on a single sphere. -/
theorem not_noSphereOrHyperplane_latticeCube_three_two :
    ¬ NoSphereOrHyperplane 3 5 (latticeCube 3 2) := by
  rintro ⟨hnoS, _⟩
  have hcard8 : 5 ≤ #(latticeCube 3 2) := by simp
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hcard8
  exact hnoS T hT hTcard (liesOnSphere_latticeCube_three_two.mono hT)

/-- Five-point configuration in `[3]^3` obtained by adjoining $(3, 3, 3)$ to `cornerSimplex3`. -/
noncomputable def fivePointConfig3 : Finset (EuclideanSpace ℝ (Fin 3)) :=
  insert (intToEuclidean 3 ![3, 3, 3]) cornerSimplex3

/-- `fivePointConfig3` is a $5$-element subset of `[3]^3` satisfying
`NoSphereOrHyperplane 3 5`, witnessing non-vacuous satisfiability at $d = 3$ and $\#P = d + 2$. -/
theorem noSphereOrHyperplane_fivePointConfig3 :
    fivePointConfig3 ⊆ latticeCube 3 3 ∧
      #fivePointConfig3 = 5 ∧
      NoSphereOrHyperplane 3 5 fivePointConfig3 := by
  have hnot_mem : intToEuclidean 3 ![3, 3, 3] ∉ cornerSimplex3 := by
    simp only [cornerSimplex3, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h)
    · exact intToEuclidean_vec3_ne ⟨0, by decide⟩ h.symm
    · exact intToEuclidean_vec3_ne ⟨1, by decide⟩ h.symm
    · exact intToEuclidean_vec3_ne ⟨0, by decide⟩ h.symm
    · exact intToEuclidean_vec3_ne ⟨0, by decide⟩ h.symm
  have hcard5 : #fivePointConfig3 = 5 := by
    rw [fivePointConfig3, Finset.card_insert_of_notMem hnot_mem, card_cornerSimplex3]
  have hsub : fivePointConfig3 ⊆ latticeCube 3 3 := by
    intro p hp
    rw [fivePointConfig3, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · rw [intToEuclidean_mem_latticeCube, mem_intGridCube]
      intro i; fin_cases i <;> decide
    · exact latticeCube_mono (by decide : 2 ≤ 3) (cornerSimplex3_subset_latticeCube hp)
  refine ⟨hsub, hcard5, ?_, ?_⟩
  · intro T hT hTcard ⟨S, hS, hTS⟩
    have hTeq : T = fivePointConfig3 :=
      Finset.eq_of_subset_of_card_le hT (by rw [hcard5, hTcard])
    subst hTeq
    have hr₀ : (0 : ℝ) < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
    have hcs_S : (cornerSimplex3 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S :=
      Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hTS
    have hcs_S₀ :
        (cornerSimplex3 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          Metric.sphere cubeSphereCenter3 (Real.sqrt (3 / 4)) :=
      Set.Subset.trans (Finset.coe_subset.mpr cornerSimplex3_subset_latticeCube) subset_cubeSphere3
    have hSeq : S = Metric.sphere cubeSphereCenter3 (Real.sqrt (3 / 4)) :=
      eq_of_isSphere_of_affineIndependent card_cornerSimplex3 affineIndependent_cornerSimplex3
        hS ⟨cubeSphereCenter3, Real.sqrt (3 / 4), hr₀, rfl⟩ hcs_S hcs_S₀
    have hp3_mem :
        intToEuclidean 3 ![3, 3, 3] ∈ Metric.sphere cubeSphereCenter3 (Real.sqrt (3 / 4)) := by
      rw [← hSeq]
      exact hTS (Finset.mem_insert_self _ _)
    rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr₀.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three] at hp3_mem
    simp [cubeSphereCenter3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hp3_mem
    norm_num at hp3_mem
  · intro T hT hTcard hTH
    have hTeq : T = fivePointConfig3 :=
      Finset.eq_of_subset_of_card_le hT (by rw [hcard5, hTcard])
    subst hTeq
    exact not_liesOnHyperplane_cornerSimplex3 (hTH.mono (Finset.subset_insert _ _))

end Papers.arxiv_2412_02866
