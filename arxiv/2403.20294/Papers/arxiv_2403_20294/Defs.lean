module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Poe, Enrique Mallada, Rene Vidal,
   "Invertibility of Discrete-Time Linear Systems with Sparse Inputs", arXiv:2403.20294,
   https://arxiv.org/abs/2403.20294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.StdBasis

/-!
# Core Notation, Sparse Supports, and Discrete-Time Linear Systems

This module formalizes sequence/tuple slicing and shifting operators, coordinate subspaces and
sparsity sets, finite-horizon system block matrices, infinite-horizon rollout trajectories,
classical invariant subspaces, the Rosenbrock system pencil, and left/sparse invertibility
predicates for discrete-time linear time-invariant systems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_20294.seqSlice`, `seqShift`, `tupleShift`: finite-horizon slicing
  `[ω]_k^N` and forward shift operators `σ` on sequences and tuples.
* `Papers.arxiv_2403_20294.flattenTuple`, `unflattenTuple`, `flattenTupleLinearEquiv`:
  identification between `N`-tuples of `d`-vectors and stacked vectors in `Fin N × Fin d → R`.
* `Papers.arxiv_2403_20294.coordExtend`, `coordSubspace`: zero-extension from `S ⊆ Fin m` and
  the canonical coordinate subspace `⟨S⟩ = \mathrm{span}\{e_i\}_{i ∈ S}`.
* `Papers.arxiv_2403_20294.sparseSupports`, `sparseVectors`, `supportUnion`, `colSubmatrix`:
  `s`-sparse supports `Δ_s`, `s`-sparse vectors `⟨Δ_s⟩`, pointwise support unions, and column
  submatrices `M_S`.
* `Papers.arxiv_2403_20294.LinearSystem`: discrete-time state-space quadruple `(A, B, C, D)`
  with `obsMatrix`, `respMatrix`, `ctrbMatrix`, `ctrbSubmatrix`, `respSubmatrix`, `stateTraj`,
  `infResponse`, `zeroResponse`, `weaklyUnobsSubspace`, `stronglyReachSubspace`,
  `rosenbrockMatrix`, `IsLeftInvertible`, `IsLeftSetInvertible`, `sparseInputSeqs`, and
  `IsLeftSparseInvertible`.

## Source correspondence

* Section II.A (`cdc2024_kpoe_sparse-inversion.tex`, lines 110–117) and Section II.C (lines
  199–202): `seqSlice`, `seqShift`, `tupleShift`, `flattenTuple`, `coordExtend`, `coordSubspace`,
  `sparseSupports`, `sparseVectors`, `supportUnion`, `colSubmatrix`.
* Section II.B (lines 118–194): `LinearSystem`, `obsMatrix`, `respMatrix`, `ctrbMatrix`,
  `tupleExtend`, `ctrbSubmatrix`, `respSubmatrix`, Eq. (1) block decompositions, Eqs. (2)–(3)
  response rollout and shift identities, Definitions 1–3, and Kalman subspace remarks (line 164).
* Section III opening, Definition 7 (`\label{def:leftsp}`, lines 225–230): `IsLeftSetInvertible`,
  `sparseInputSeqs`, `IsLeftSparseInvertible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_20294

open scoped Matrix

/-! ### Slices, shifts, and tuple flattenings -/

/-- The finite-horizon slice `[ω]_k^N` extracting `N` consecutive elements starting at `k`. -/
def seqSlice {Ω : Type*} (ω : ℕ → Ω) (k N : ℕ) : Fin N → Ω := fun i ↦ ω (k + i)
/-- Unfolding equation for `seqSlice`. -/
theorem seqSlice_def {Ω : Type*} (ω : ℕ → Ω) (k N : ℕ) :
    seqSlice ω k N = fun (i : Fin N) ↦ ω (k + i) := rfl
/-- Evaluation of `seqSlice` at index `i`. -/
@[simp, grind =] theorem seqSlice_apply {Ω : Type*} (ω : ℕ → Ω) (k N : ℕ) (i : Fin N) :
    seqSlice ω k N i = ω (k + i) := rfl
/-- Slicing the zero sequence yields the zero tuple. -/
@[simp] theorem seqSlice_zero {Ω : Type*} [Zero Ω] (k N : ℕ) : seqSlice (0 : ℕ → Ω) k N = 0 := rfl
/-- Slicing preserves pointwise addition. -/
@[simp] theorem seqSlice_add {Ω : Type*} [Add Ω] (ω₁ ω₂ : ℕ → Ω) (k N : ℕ) :
    seqSlice (ω₁ + ω₂) k N = seqSlice ω₁ k N + seqSlice ω₂ k N := rfl
/-- Slicing preserves pointwise subtraction. -/
@[simp] theorem seqSlice_sub {Ω : Type*} [Sub Ω] (ω₁ ω₂ : ℕ → Ω) (k N : ℕ) :
    seqSlice (ω₁ - ω₂) k N = seqSlice ω₁ k N - seqSlice ω₂ k N := rfl
/-- Slicing preserves pointwise negation. -/
@[simp] theorem seqSlice_neg {Ω : Type*} [Neg Ω] (ω : ℕ → Ω) (k N : ℕ) :
    seqSlice (-ω) k N = -seqSlice ω k N := rfl
/-- Slicing preserves scalar multiplication. -/
@[simp] theorem seqSlice_smul {R Ω : Type*} [SMul R Ω] (c : R) (ω : ℕ → Ω) (k N : ℕ) :
    seqSlice (c • ω) k N = c • seqSlice ω k N := rfl

/-- Forward unit shift operator `σ` on infinite sequences. -/
def seqShift {Ω : Type*} (ω : ℕ → Ω) : ℕ → Ω := fun k ↦ ω (k + 1)
/-- Unfolding equation for `seqShift`. -/
theorem seqShift_def {Ω : Type*} (ω : ℕ → Ω) : seqShift ω = fun k ↦ ω (k + 1) := rfl
/-- Evaluation of `seqShift` at time `k`. -/
@[simp, grind =] theorem seqShift_apply {Ω : Type*} (ω : ℕ → Ω) (k : ℕ) :
    seqShift ω k = ω (k + 1) := rfl
/-- Evaluation of the `r`-fold iterated sequence shift `σ^r`. -/
@[simp] theorem iterate_seqShift_apply {Ω : Type*} (r : ℕ) (ω : ℕ → Ω) (k : ℕ) :
    (seqShift^[r] ω) k = ω (k + r) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', seqShift_apply, ih, Nat.add_right_comm, Nat.add_assoc]
/-- Slicing a shifted sequence shifts the starting index by `1`. -/
@[simp] theorem seqShift_seqSlice {Ω : Type*} (ω : ℕ → Ω) (k N : ℕ) :
    seqSlice (seqShift ω) k N = seqSlice ω (k + 1) N := by
  ext i; simp [Nat.add_right_comm, Nat.add_assoc]
/-- Slicing an `r`-fold shifted sequence shifts the starting index by `r`. -/
@[simp] theorem iterate_seqShift_seqSlice {Ω : Type*} (r : ℕ) (ω : ℕ → Ω) (k N : ℕ) :
    seqSlice (seqShift^[r] ω) k N = seqSlice ω (k + r) N := by
  ext i; simp [Nat.add_right_comm, Nat.add_assoc]
/-- Shifting the zero sequence yields the zero sequence. -/
@[simp] theorem seqShift_zero {Ω : Type*} [Zero Ω] : seqShift (0 : ℕ → Ω) = 0 := rfl
/-- `seqShift` preserves pointwise addition. -/
@[simp] theorem seqShift_add {Ω : Type*} [Add Ω] (ω₁ ω₂ : ℕ → Ω) :
    seqShift (ω₁ + ω₂) = seqShift ω₁ + seqShift ω₂ := rfl
/-- `seqShift` preserves pointwise subtraction. -/
@[simp] theorem seqShift_sub {Ω : Type*} [Sub Ω] (ω₁ ω₂ : ℕ → Ω) :
    seqShift (ω₁ - ω₂) = seqShift ω₁ - seqShift ω₂ := rfl
/-- `seqShift` preserves pointwise negation. -/
@[simp] theorem seqShift_neg {Ω : Type*} [Neg Ω] (ω : ℕ → Ω) : seqShift (-ω) = -seqShift ω := rfl
/-- `seqShift` preserves scalar multiplication. -/
@[simp] theorem seqShift_smul {R Ω : Type*} [SMul R Ω] (c : R) (ω : ℕ → Ω) :
    seqShift (c • ω) = c • seqShift ω := rfl
/-- Iterated `seqShift` preserves the zero sequence. -/
@[simp] theorem iterate_seqShift_zero {Ω : Type*} [Zero Ω] (r : ℕ) :
    (seqShift^[r] (0 : ℕ → Ω)) = 0 := by ext k; simp
/-- Iterated `seqShift` preserves pointwise addition. -/
@[simp] theorem iterate_seqShift_add {Ω : Type*} [Add Ω] (r : ℕ) (ω₁ ω₂ : ℕ → Ω) :
    seqShift^[r] (ω₁ + ω₂) = seqShift^[r] ω₁ + seqShift^[r] ω₂ := by ext k; simp
/-- Iterated `seqShift` preserves pointwise subtraction. -/
@[simp] theorem iterate_seqShift_sub {Ω : Type*} [Sub Ω] (r : ℕ) (ω₁ ω₂ : ℕ → Ω) :
    seqShift^[r] (ω₁ - ω₂) = seqShift^[r] ω₁ - seqShift^[r] ω₂ := by ext k; simp
/-- Iterated `seqShift` preserves pointwise negation. -/
@[simp] theorem iterate_seqShift_neg {Ω : Type*} [Neg Ω] (r : ℕ) (ω : ℕ → Ω) :
    seqShift^[r] (-ω) = -seqShift^[r] ω := by ext k; simp
/-- Iterated `seqShift` preserves scalar multiplication. -/
@[simp] theorem iterate_seqShift_smul {R Ω : Type*} [SMul R Ω] (r : ℕ) (c : R) (ω : ℕ → Ω) :
    seqShift^[r] (c • ω) = c • seqShift^[r] ω := by ext k; simp

/-- Forward shift operator `σ` on `(N + 1)`-tuples, dropping the initial entry. -/
def tupleShift {Ω : Type*} {N : ℕ} (ω : Fin (N + 1) → Ω) : Fin N → Ω := Fin.tail ω
/-- Unfolding equation for `tupleShift`. -/
theorem tupleShift_def {Ω : Type*} {N : ℕ} (ω : Fin (N + 1) → Ω) : tupleShift ω = Fin.tail ω := rfl
/-- Evaluation of `tupleShift` at index `i`. -/
@[simp, grind =] theorem tupleShift_apply {Ω : Type*} {N : ℕ} (ω : Fin (N + 1) → Ω) (i : Fin N) :
    tupleShift ω i = ω i.succ := rfl
/-- Compatibility between `tupleShift` and `seqSlice`. -/
@[simp] theorem tupleShift_seqSlice {Ω : Type*} (ω : ℕ → Ω) (k N : ℕ) :
    tupleShift (seqSlice ω k (N + 1)) = seqSlice ω (k + 1) N := by
  ext i; simp [Nat.add_right_comm, Nat.add_assoc]

/-- Flattens an `N`-tuple of `d`-vectors into a stacked vector indexed by `Fin N × Fin d`. -/
def flattenTuple {R : Type*} {N d : ℕ} (u : Fin N → Fin d → R) : Fin N × Fin d → R :=
  fun p ↦ u p.1 p.2
/-- Unflattens a stacked vector indexed by `Fin N × Fin d` into an `N`-tuple of `d`-vectors. -/
def unflattenTuple {R : Type*} {N d : ℕ} (v : Fin N × Fin d → R) : Fin N → Fin d → R :=
  fun i j ↦ v (i, j)
/-- Unfolding equation for `flattenTuple`. -/
theorem flattenTuple_def {R : Type*} {N d : ℕ} (u : Fin N → Fin d → R) :
    flattenTuple u = fun p ↦ u p.1 p.2 := rfl
/-- Evaluation of `flattenTuple` at `(p.1, p.2)`. -/
@[simp, grind =] theorem flattenTuple_apply {R : Type*} {N d : ℕ} (u : Fin N → Fin d → R)
    (p : Fin N × Fin d) : flattenTuple u p = u p.1 p.2 := rfl
/-- Evaluation of `unflattenTuple` at `(i, j)`. -/
@[simp, grind =] theorem unflattenTuple_apply {R : Type*} {N d : ℕ} (v : Fin N × Fin d → R)
    (i : Fin N) (j : Fin d) : unflattenTuple v i j = v (i, j) := rfl
/-- `unflattenTuple` is a left inverse to `flattenTuple`. -/
@[simp] theorem unflattenTuple_flattenTuple {R : Type*} {N d : ℕ} (u : Fin N → Fin d → R) :
    unflattenTuple (flattenTuple u) = u := rfl
/-- `flattenTuple` is a left inverse to `unflattenTuple`. -/
@[simp] theorem flattenTuple_unflattenTuple {R : Type*} {N d : ℕ} (v : Fin N × Fin d → R) :
    flattenTuple (unflattenTuple v) = v := by ext ⟨_, _⟩; rfl
/-- `flattenTuple` preserves zero. -/
@[simp] theorem flattenTuple_zero {R : Type*} [Zero R] {N d : ℕ} :
    flattenTuple (0 : Fin N → Fin d → R) = 0 := rfl
/-- `flattenTuple` preserves addition. -/
@[simp] theorem flattenTuple_add {R : Type*} [Add R] {N d : ℕ} (u₁ u₂ : Fin N → Fin d → R) :
    flattenTuple (u₁ + u₂) = flattenTuple u₁ + flattenTuple u₂ := rfl
/-- `flattenTuple` preserves subtraction. -/
@[simp] theorem flattenTuple_sub {R : Type*} [Sub R] {N d : ℕ} (u₁ u₂ : Fin N → Fin d → R) :
    flattenTuple (u₁ - u₂) = flattenTuple u₁ - flattenTuple u₂ := rfl
/-- `flattenTuple` preserves negation. -/
@[simp] theorem flattenTuple_neg {R : Type*} [Neg R] {N d : ℕ} (u : Fin N → Fin d → R) :
    flattenTuple (-u) = -flattenTuple u := rfl
/-- `flattenTuple` preserves scalar multiplication. -/
@[simp] theorem flattenTuple_smul {S R : Type*} [SMul S R] {N d : ℕ} (c : S)
    (u : Fin N → Fin d → R) : flattenTuple (c • u) = c • flattenTuple u := rfl
/-- `R`-linear equivalence between `N`-tuples of `d`-vectors and stacked vectors. -/
def flattenTupleLinearEquiv (R : Type*) [Semiring R] (N d : ℕ) :
    (Fin N → Fin d → R) ≃ₗ[R] (Fin N × Fin d → R) where
  toFun := flattenTuple
  invFun := unflattenTuple
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv v := by ext ⟨_, _⟩; rfl
/-- Forward evaluation of `flattenTupleLinearEquiv`. -/
@[simp] theorem flattenTupleLinearEquiv_apply (R : Type*) [Semiring R] (N d : ℕ)
    (u : Fin N → Fin d → R) : flattenTupleLinearEquiv R N d u = flattenTuple u := rfl
/-- Inverse evaluation of `flattenTupleLinearEquiv`. -/
@[simp] theorem flattenTupleLinearEquiv_symm_apply (R : Type*) [Semiring R] (N d : ℕ)
    (v : Fin N × Fin d → R) : (flattenTupleLinearEquiv R N d).symm v = unflattenTuple v := rfl

/-! ### Coordinate subspaces, sparse supports, and column submatrices -/

/-- Extends a vector indexed by `S : Finset (Fin m)` to `Fin m → R` by zero outside `S`. -/
def coordExtend {R : Type*} [Zero R] {m : ℕ} (S : Finset (Fin m)) (v : S → R) : Fin m → R :=
  fun j ↦ if h : j ∈ S then v ⟨j, h⟩ else 0
/-- Unfolding equation for `coordExtend`. -/
theorem coordExtend_def {R : Type*} [Zero R] {m : ℕ} (S : Finset (Fin m)) (v : S → R) :
    coordExtend S v = fun j ↦ if h : j ∈ S then v ⟨j, h⟩ else 0 := rfl
/-- Evaluation of `coordExtend` at an element `j ∈ S`. -/
theorem coordExtend_apply_of_mem {R : Type*} [Zero R] {m : ℕ} (S : Finset (Fin m))
    (v : S → R) {j : Fin m} (hj : j ∈ S) : coordExtend S v j = v ⟨j, hj⟩ := by
  simp [coordExtend, hj]
/-- Evaluation of `coordExtend` at a subtype element `i : S`. -/
@[simp, grind =] theorem coordExtend_apply_coe {R : Type*} [Zero R] {m : ℕ} (S : Finset (Fin m))
    (v : S → R) (i : S) : coordExtend S v i.1 = v i := by simp [coordExtend, i.2]
/-- Evaluation of `coordExtend` outside `S`. -/
@[simp, grind =] theorem coordExtend_apply_of_notMem {R : Type*} [Zero R] {m : ℕ}
    (S : Finset (Fin m)) (v : S → R) {j : Fin m} (hj : j ∉ S) : coordExtend S v j = 0 := by
  simp [coordExtend, hj]
/-- Zero-extending the zero vector gives zero. -/
@[simp] theorem coordExtend_zero {R : Type*} [Zero R] {m : ℕ} (S : Finset (Fin m)) :
    coordExtend S (0 : S → R) = 0 := by ext j; by_cases hj : j ∈ S <;> simp [coordExtend, hj]
/-- `coordExtend` preserves addition. -/
@[simp] theorem coordExtend_add {R : Type*} [AddZeroClass R] {m : ℕ} (S : Finset (Fin m))
    (v₁ v₂ : S → R) : coordExtend S (v₁ + v₂) = coordExtend S v₁ + coordExtend S v₂ := by
  ext j; by_cases hj : j ∈ S <;> simp [coordExtend, hj]
/-- `coordExtend` preserves subtraction. -/
@[simp] theorem coordExtend_sub {R : Type*} [SubNegZeroMonoid R] {m : ℕ} (S : Finset (Fin m))
    (v₁ v₂ : S → R) : coordExtend S (v₁ - v₂) = coordExtend S v₁ - coordExtend S v₂ := by
  ext j; by_cases hj : j ∈ S <;> simp [coordExtend, hj]
/-- `coordExtend` preserves negation. -/
@[simp] theorem coordExtend_neg {R : Type*} [NegZeroClass R] {m : ℕ} (S : Finset (Fin m))
    (v : S → R) : coordExtend S (-v) = -coordExtend S v := by
  ext j; by_cases hj : j ∈ S <;> simp [coordExtend, hj]
/-- `coordExtend` preserves scalar multiplication. -/
@[simp] theorem coordExtend_smul {K R : Type*} [Zero R] [SMulZeroClass K R] {m : ℕ}
    (S : Finset (Fin m)) (c : K) (v : S → R) : coordExtend S (c • v) = c • coordExtend S v := by
  ext j; by_cases hj : j ∈ S <;> simp [coordExtend, hj]
/-- `coordExtend S` is injective. -/
theorem coordExtend_injective {R : Type*} [Zero R] {m : ℕ} (S : Finset (Fin m)) :
    Function.Injective (coordExtend S : (S → R) → Fin m → R) := by
  intro v₁ v₂ h; ext i; simpa using congrFun h i.1
/-- `coordExtend S v = 0` if and only if `v = 0`. -/
@[simp] theorem coordExtend_eq_zero_iff {R : Type*} [Zero R] {m : ℕ} {S : Finset (Fin m)}
    {v : S → R} : coordExtend S v = 0 ↔ v = 0 :=
  ⟨fun h ↦ coordExtend_injective S (h.trans (coordExtend_zero S).symm),
    fun h ↦ h ▸ coordExtend_zero S⟩

/-- The canonical coordinate subspace `⟨S⟩ = \mathrm{span}\{e_i\}_{i ∈ S} ≤ ℝ^m`. -/
noncomputable def coordSubspace {m : ℕ} (S : Finset (Fin m)) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ ((fun i : Fin m ↦ (Pi.single i (1 : ℝ) : Fin m → ℝ)) '' (S : Set (Fin m)))

/-- Unfolding equation for `coordSubspace`. -/
theorem coordSubspace_def {m : ℕ} (S : Finset (Fin m)) :
    coordSubspace S =
      Submodule.span ℝ ((fun i : Fin m ↦ (Pi.single i (1 : ℝ) : Fin m → ℝ)) '' (S : Set (Fin m))) :=
  rfl

/-- Membership in `coordSubspace S` is equivalent to vanishing outside `S`. -/
@[simp, grind =] theorem mem_coordSubspace_iff {m : ℕ} {S : Finset (Fin m)} {u : Fin m → ℝ} :
    u ∈ coordSubspace S ↔ ∀ i : Fin m, i ∉ S → u i = 0 := by
  constructor
  · intro hu i hi
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun _ _ _ hx ↦ by simp [hx]) hu
    rintro v ⟨j, hj, rfl⟩; simp [Pi.single_eq_of_ne (fun h : i = j ↦ hi (h ▸ hj))]
  · intro hu
    have hdecomp : u = ∑ j ∈ S, u j • (Pi.single j (1 : ℝ) : Fin m → ℝ) := by
      ext i; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ S
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
        · intro hi'; exact absurd hi hi'
      · rw [hu i hi, eq_comm]
        exact Finset.sum_eq_zero fun j hj ↦ by
          simp [Pi.single_eq_of_ne (fun h : i = j ↦ hi (h ▸ hj))]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ (u j) (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Any zero-extended vector from `S` belongs to `coordSubspace S`. -/
theorem coordExtend_mem_coordSubspace {m : ℕ} (S : Finset (Fin m)) (v : S → ℝ) :
    coordExtend S v ∈ coordSubspace S := by rw [mem_coordSubspace_iff]; intro i hi; simp [hi]
/-- Monotonicity of `coordSubspace` with respect to support inclusion. -/
theorem coordSubspace_mono {m : ℕ} {S T : Finset (Fin m)} (hST : S ⊆ T) :
    coordSubspace S ≤ coordSubspace T := by
  intro u hu; rw [mem_coordSubspace_iff] at hu ⊢; exact fun i hi ↦ hu i (fun hS ↦ hi (hST hS))
/-- The coordinate subspace of the empty support is trivial. -/
@[simp] theorem coordSubspace_empty {m : ℕ} : coordSubspace (∅ : Finset (Fin m)) = ⊥ := by
  ext u; simp [funext_iff]
/-- The coordinate subspace of the full support `Finset.univ` is the whole space. -/
@[simp] theorem coordSubspace_univ {m : ℕ} : coordSubspace (Finset.univ : Finset (Fin m)) = ⊤ := by
  ext u; simp

/-- Supremum containment `coordSubspace S ⊔ coordSubspace T ≤ coordSubspace (S ∪ T)`. -/
theorem coordSubspace_sup_le_union {m : ℕ} (S T : Finset (Fin m)) :
    coordSubspace S ⊔ coordSubspace T ≤ coordSubspace (S ∪ T) :=
  sup_le (coordSubspace_mono Finset.subset_union_left)
    (coordSubspace_mono Finset.subset_union_right)

/-- Every vector in `coordSubspace (S ∪ T)` splits as `v - w` with `v ∈ coordSubspace S` and
`w ∈ coordSubspace T`. -/
theorem exists_sub_of_mem_coordSubspace_union {m : ℕ} {S T : Finset (Fin m)} {u : Fin m → ℝ}
    (hu : u ∈ coordSubspace (S ∪ T)) :
    ∃ v ∈ coordSubspace S, ∃ w ∈ coordSubspace T, u = v - w := by
  refine ⟨fun i ↦ if i ∈ S then u i else 0, ?_, fun i ↦ if i ∈ S then 0 else -u i, ?_, ?_⟩
  · rw [mem_coordSubspace_iff]; intro i hi; simp [hi]
  · rw [mem_coordSubspace_iff]; intro i hiT
    by_cases hiS : i ∈ S
    · simp [hiS]
    · have hiST : i ∉ S ∪ T := by simp [hiS, hiT]
      simp [hiS, mem_coordSubspace_iff.mp hu i hiST]
  · ext i; by_cases hiS : i ∈ S <;> simp [hiS]

/-- Linear equivalence `(S → ℝ) ≃ₗ[ℝ] coordSubspace S` extending by zero outside `S`. -/
noncomputable def coordSubspaceLinearEquiv {m : ℕ} (S : Finset (Fin m)) :
    (S → ℝ) ≃ₗ[ℝ] coordSubspace S where
  toFun v := ⟨coordExtend S v, coordExtend_mem_coordSubspace S v⟩
  invFun u i := u.1 i.1
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp
  left_inv _ := by ext i; simp
  right_inv u := by
    ext j; by_cases hj : j ∈ S
    · simp [coordExtend_apply_of_mem S _ hj]
    · simp [hj, mem_coordSubspace_iff.mp u.2 j hj]

/-- Underlying vector of `coordSubspaceLinearEquiv S v`. -/
@[simp] theorem coe_coordSubspaceLinearEquiv_apply {m : ℕ} (S : Finset (Fin m)) (v : S → ℝ) :
    (coordSubspaceLinearEquiv S v : Fin m → ℝ) = coordExtend S v := rfl
/-- Inverse evaluation of `coordSubspaceLinearEquiv S`. -/
@[simp] theorem coordSubspaceLinearEquiv_symm_apply {m : ℕ} (S : Finset (Fin m))
    (u : coordSubspace S) (i : S) : (coordSubspaceLinearEquiv S).symm u i = u.1 i.1 := rfl
/-- Dimension of `coordSubspace S` equals `S.card`. -/
@[simp] theorem finrank_coordSubspace {m : ℕ} (S : Finset (Fin m)) :
    Module.finrank ℝ (coordSubspace S) = S.card := by
  rw [← (coordSubspaceLinearEquiv S).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- The family `Δ_s` of coordinate supports in `Fin m` of cardinality at most `s`. -/
def sparseSupports (m s : ℕ) : Finset (Finset (Fin m)) := Finset.univ.filter (fun S ↦ S.card ≤ s)
/-- Unfolding equation for `sparseSupports`. -/
theorem sparseSupports_def (m s : ℕ) :
    sparseSupports m s = Finset.univ.filter (fun S ↦ S.card ≤ s) := rfl
/-- Membership in `sparseSupports m s` is `S.card ≤ s`. -/
@[simp, grind =] theorem mem_sparseSupports_iff {m s : ℕ} {S : Finset (Fin m)} :
    S ∈ sparseSupports m s ↔ S.card ≤ s := by simp [sparseSupports]
/-- The empty support belongs to `sparseSupports m s`. -/
theorem empty_mem_sparseSupports (m s : ℕ) : (∅ : Finset (Fin m)) ∈ sparseSupports m s := by
  simp
/-- Monotonicity of `sparseSupports` in the sparsity level `s`. -/
theorem sparseSupports_mono {m s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    sparseSupports m s₁ ⊆ sparseSupports m s₂ := by
  intro S hS; rw [mem_sparseSupports_iff] at hS ⊢; exact hS.trans hs
/-- Pairwise union maps `sparseSupports m s₁ × sparseSupports m s₂` into
`sparseSupports m (s₁ + s₂)`. -/
theorem union_mem_sparseSupports {m s₁ s₂ : ℕ} {S T : Finset (Fin m)}
    (hS : S ∈ sparseSupports m s₁) (hT : T ∈ sparseSupports m s₂) :
    S ∪ T ∈ sparseSupports m (s₁ + s₂) := by
  rw [mem_sparseSupports_iff] at hS hT ⊢
  exact (Finset.card_union_le S T).trans (Nat.add_le_add hS hT)
/-- Every `2s`-sparse support decomposes as a union of two `s`-sparse supports. -/
theorem exists_union_eq_of_mem_sparseSupports_two_mul {m s : ℕ} {S : Finset (Fin m)}
    (hS : S ∈ sparseSupports m (2 * s)) :
    ∃ T ∈ sparseSupports m s, ∃ T' ∈ sparseSupports m s, T ∪ T' = S := by
  rw [mem_sparseSupports_iff] at hS
  by_cases hle : S.card ≤ s
  · exact ⟨S, mem_sparseSupports_iff.mpr hle, ∅, empty_mem_sparseSupports m s,
      Finset.union_empty S⟩
  · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_le hle)
    refine ⟨T, mem_sparseSupports_iff.mpr hTcard.le, S \ T, ?_, Finset.union_sdiff_of_subset hTS⟩
    rw [mem_sparseSupports_iff]; have hadd := Finset.card_sdiff_add_card_eq_card hTS; omega

/-- The set `⟨Δ_s⟩ = ⋃_{S ∈ Δ_s} ⟨S⟩` of `s`-sparse vectors in `ℝ^m`. -/
noncomputable def sparseVectors (m s : ℕ) : Set (Fin m → ℝ) :=
  ⋃ S ∈ sparseSupports m s, (coordSubspace S : Set (Fin m → ℝ))
/-- Unfolding equation for `sparseVectors`. -/
theorem sparseVectors_def (m s : ℕ) :
    sparseVectors m s = ⋃ S ∈ sparseSupports m s, (coordSubspace S : Set (Fin m → ℝ)) := rfl
/-- Membership in `sparseVectors m s` via an explicit `s`-sparse support. -/
theorem mem_sparseVectors_iff {m s : ℕ} {u : Fin m → ℝ} :
    u ∈ sparseVectors m s ↔ ∃ S ∈ sparseSupports m s, u ∈ coordSubspace S := by
  simp [sparseVectors]
/-- Membership in `sparseVectors m s` via cardinality of the nonzero support. -/
theorem mem_sparseVectors_iff_card_support {m s : ℕ} {u : Fin m → ℝ} :
    u ∈ sparseVectors m s ↔ (Finset.univ.filter (fun i ↦ u i ≠ 0)).card ≤ s := by
  rw [mem_sparseVectors_iff]; constructor
  · rintro ⟨S, hS, hu⟩; rw [mem_sparseSupports_iff] at hS; refine (Finset.card_le_card ?_).trans hS
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hiS; exact hi (mem_coordSubspace_iff.mp hu i hiS)
  · intro hcard
    refine ⟨Finset.univ.filter (fun i ↦ u i ≠ 0), mem_sparseSupports_iff.mpr hcard, ?_⟩
    rw [mem_coordSubspace_iff]; intro i hi; by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
/-- The zero vector is `s`-sparse for every `m` and `s`. -/
@[simp] theorem zero_mem_sparseVectors (m s : ℕ) : (0 : Fin m → ℝ) ∈ sparseVectors m s :=
  mem_sparseVectors_iff.mpr ⟨∅, empty_mem_sparseSupports m s, Submodule.zero_mem _⟩
/-- `sparseVectors m s` is closed under negation. -/
theorem neg_mem_sparseVectors {m s : ℕ} {u : Fin m → ℝ} (hu : u ∈ sparseVectors m s) :
    -u ∈ sparseVectors m s := by
  obtain ⟨S, hS, huS⟩ := mem_sparseVectors_iff.mp hu
  exact mem_sparseVectors_iff.mpr ⟨S, hS, Submodule.neg_mem _ huS⟩
/-- `sparseVectors m s` is closed under scalar multiplication. -/
theorem smul_mem_sparseVectors {m s : ℕ} (c : ℝ) {u : Fin m → ℝ} (hu : u ∈ sparseVectors m s) :
    c • u ∈ sparseVectors m s := by
  obtain ⟨S, hS, huS⟩ := mem_sparseVectors_iff.mp hu
  exact mem_sparseVectors_iff.mpr ⟨S, hS, Submodule.smul_mem _ c huS⟩
/-- At sparsity `0`, only the zero vector is `0`-sparse. -/
@[simp] theorem sparseVectors_zero (m : ℕ) : sparseVectors m 0 = {0} := by
  ext u; rw [mem_sparseVectors_iff_card_support, Set.mem_singleton_iff, Nat.le_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp [funext_iff]
/-- When `m ≤ s`, every vector in `ℝ^m` is `s`-sparse. -/
theorem sparseVectors_of_le {m s : ℕ} (hms : m ≤ s) : sparseVectors m s = Set.univ := by
  ext u; simp only [Set.mem_univ, iff_true, mem_sparseVectors_iff]
  exact ⟨Finset.univ, by simpa using hms, by simp⟩
/-- Monotonicity of `sparseVectors` in the sparsity level `s`. -/
theorem sparseVectors_mono {m s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    sparseVectors m s₁ ⊆ sparseVectors m s₂ := by
  intro u hu; obtain ⟨S, hS, huS⟩ := mem_sparseVectors_iff.mp hu
  exact mem_sparseVectors_iff.mpr ⟨S, sparseSupports_mono hs hS, huS⟩
/-- Differences of `s`-sparse vectors are `2s`-sparse. -/
theorem sub_mem_sparseVectors_two_mul {m s : ℕ} {v w : Fin m → ℝ}
    (hv : v ∈ sparseVectors m s) (hw : w ∈ sparseVectors m s) :
    v - w ∈ sparseVectors m (2 * s) := by
  obtain ⟨S, hS, hvS⟩ := mem_sparseVectors_iff.mp hv
  obtain ⟨T, hT, hwT⟩ := mem_sparseVectors_iff.mp hw
  refine mem_sparseVectors_iff.mpr ⟨S ∪ T, ?_, ?_⟩
  · have hST := union_mem_sparseSupports hS hT; rwa [← Nat.two_mul] at hST
  · exact Submodule.sub_mem _
      (coordSubspace_mono Finset.subset_union_left hvS)
      (coordSubspace_mono Finset.subset_union_right hwT)
/-- Exact difference decomposition `⟨Δ_{2s}⟩ = ⟨Δ_s⟩ - ⟨Δ_s⟩`. -/
theorem mem_sparseVectors_two_mul_iff_exists_sub {m s : ℕ} {u : Fin m → ℝ} :
    u ∈ sparseVectors m (2 * s) ↔
      ∃ v ∈ sparseVectors m s, ∃ w ∈ sparseVectors m s, u = v - w := by
  constructor
  · intro hu
    obtain ⟨S, hS, huS⟩ := mem_sparseVectors_iff.mp hu
    obtain ⟨T, hT, T', hT', hTT'⟩ := exists_union_eq_of_mem_sparseSupports_two_mul hS
    rw [← hTT'] at huS
    obtain ⟨v, hv, w, hw, rfl⟩ := exists_sub_of_mem_coordSubspace_union huS
    exact ⟨v, mem_sparseVectors_iff.mpr ⟨T, hT, hv⟩,
      w, mem_sparseVectors_iff.mpr ⟨T', hT', hw⟩, rfl⟩
  · rintro ⟨v, hv, w, hw, rfl⟩; exact sub_mem_sparseVectors_two_mul hv hw

/-- Pointwise union `(S ∪ T)_k = S_k ∪ T_k` of indexed support families. -/
def supportUnion {ι : Type*} {m : ℕ} (S T : ι → Finset (Fin m)) : ι → Finset (Fin m) :=
  fun k ↦ S k ∪ T k
/-- Unfolding equation for `supportUnion`. -/
theorem supportUnion_def {ι : Type*} {m : ℕ} (S T : ι → Finset (Fin m)) :
    supportUnion S T = fun k ↦ S k ∪ T k := rfl
/-- Evaluation of `supportUnion` at index `k`. -/
@[simp, grind =] theorem supportUnion_apply {ι : Type*} {m : ℕ} (S T : ι → Finset (Fin m))
    (k : ι) : supportUnion S T k = S k ∪ T k := rfl

/-- Column-restricted submatrix `M_S` retaining columns indexed by `S : Finset (Fin m)`. -/
def colSubmatrix {R : Type*} {r m : ℕ} (M : Matrix (Fin r) (Fin m) R) (S : Finset (Fin m)) :
    Matrix (Fin r) S R := M.submatrix id Subtype.val
/-- Unfolding equation for `colSubmatrix`. -/
theorem colSubmatrix_def {R : Type*} {r m : ℕ} (M : Matrix (Fin r) (Fin m) R)
    (S : Finset (Fin m)) : colSubmatrix M S = M.submatrix id Subtype.val := rfl
/-- Entrywise evaluation of `colSubmatrix`. -/
@[simp, grind =] theorem colSubmatrix_apply {R : Type*} {r m : ℕ} (M : Matrix (Fin r) (Fin m) R)
    (S : Finset (Fin m)) (i : Fin r) (j : S) : colSubmatrix M S i j = M i j.1 := rfl
/-- Multiplying `colSubmatrix M S` by `v : S → R` equals multiplying `M` by `coordExtend S v`. -/
theorem colSubmatrix_mulVec_eq_mulVec_coordExtend {R : Type*} [NonAssocSemiring R] {r m : ℕ}
    (M : Matrix (Fin r) (Fin m) R) (S : Finset (Fin m)) (v : S → R) :
    colSubmatrix M S *ᵥ v = M *ᵥ coordExtend S v := by
  ext i; simp only [Matrix.mulVec, dotProduct, colSubmatrix_apply]
  have h1 : ∑ j : S, M i j.1 * v j = ∑ j ∈ S, M i j * coordExtend S v j := by
    refine (Finset.sum_congr rfl fun (j : S) _ ↦ ?_).trans
      (Finset.sum_attach S fun j ↦ M i j * coordExtend S v j)
    rw [coordExtend_apply_of_mem S v j.2]
  exact h1.trans (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hj])

/-! ### Discrete-time linear systems, block matrices, and support submatrices -/

/-- A finite-dimensional discrete-time linear time-invariant system `Σ = (A, B, C, D)` with state
dimension `n`, input dimension `m`, and output dimension `p`. -/
@[ext]
structure LinearSystem (n m p : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix `B ∈ ℝ^{n × m}`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- State observation matrix `C ∈ ℝ^{p × n}`. -/
  C : Matrix (Fin p) (Fin n) ℝ
  /-- Direct feedthrough matrix `D ∈ ℝ^{p × m}`. -/
  D : Matrix (Fin p) (Fin m) ℝ

/-- Extends a dependent support-indexed vector `w : (Σ i : Fin N, S i) → R` to `Fin N × Fin m → R`
by zero outside `S i` in each block `i`. -/
def tupleExtend {R : Type*} [Zero R] {N m : ℕ} (S : Fin N → Finset (Fin m))
    (w : (Σ i : Fin N, S i) → R) : Fin N × Fin m → R :=
  fun r ↦ if h : r.2 ∈ S r.1 then w ⟨r.1, ⟨r.2, h⟩⟩ else 0
/-- Unfolding equation for `tupleExtend`. -/
theorem tupleExtend_def {R : Type*} [Zero R] {N m : ℕ} (S : Fin N → Finset (Fin m))
    (w : (Σ i : Fin N, S i) → R) :
    tupleExtend S w = fun r ↦ if h : r.2 ∈ S r.1 then w ⟨r.1, ⟨r.2, h⟩⟩ else 0 := rfl
/-- Evaluation of `tupleExtend` when `r.2 ∈ S r.1`. -/
theorem tupleExtend_apply_of_mem {R : Type*} [Zero R] {N m : ℕ} (S : Fin N → Finset (Fin m))
    (w : (Σ i : Fin N, S i) → R) {r : Fin N × Fin m} (hr : r.2 ∈ S r.1) :
    tupleExtend S w r = w ⟨r.1, ⟨r.2, hr⟩⟩ := by simp [tupleExtend, hr]
/-- Evaluation of `tupleExtend` on a dependent pair `q : Σ i : Fin N, S i`. -/
@[simp, grind =] theorem tupleExtend_apply_coe {R : Type*} [Zero R] {N m : ℕ}
    (S : Fin N → Finset (Fin m)) (w : (Σ i : Fin N, S i) → R) (q : Σ i : Fin N, S i) :
    tupleExtend S w (q.1, q.2.1) = w q := by simp [tupleExtend, q.2.2]
/-- Evaluation of `tupleExtend` outside `S r.1`. -/
@[simp, grind =] theorem tupleExtend_apply_of_notMem {R : Type*} [Zero R] {N m : ℕ}
    (S : Fin N → Finset (Fin m)) (w : (Σ i : Fin N, S i) → R) {r : Fin N × Fin m}
    (hr : r.2 ∉ S r.1) : tupleExtend S w r = 0 := by simp [tupleExtend, hr]
/-- `tupleExtend` maps zero to zero. -/
@[simp] theorem tupleExtend_zero {R : Type*} [Zero R] {N m : ℕ} (S : Fin N → Finset (Fin m)) :
    tupleExtend S (0 : (Σ i : Fin N, S i) → R) = 0 := by
  ext r; by_cases hr : r.2 ∈ S r.1 <;> simp [tupleExtend, hr]
/-- `tupleExtend` preserves addition. -/
@[simp] theorem tupleExtend_add {R : Type*} [AddZeroClass R] {N m : ℕ}
    (S : Fin N → Finset (Fin m)) (w₁ w₂ : (Σ i : Fin N, S i) → R) :
    tupleExtend S (w₁ + w₂) = tupleExtend S w₁ + tupleExtend S w₂ := by
  ext r; by_cases hr : r.2 ∈ S r.1 <;> simp [tupleExtend, hr]
/-- `tupleExtend` preserves subtraction. -/
@[simp] theorem tupleExtend_sub {R : Type*} [SubNegZeroMonoid R] {N m : ℕ}
    (S : Fin N → Finset (Fin m)) (w₁ w₂ : (Σ i : Fin N, S i) → R) :
    tupleExtend S (w₁ - w₂) = tupleExtend S w₁ - tupleExtend S w₂ := by
  ext r; by_cases hr : r.2 ∈ S r.1 <;> simp [tupleExtend, hr]
/-- `tupleExtend` preserves negation. -/
@[simp] theorem tupleExtend_neg {R : Type*} [NegZeroClass R] {N m : ℕ}
    (S : Fin N → Finset (Fin m)) (w : (Σ i : Fin N, S i) → R) :
    tupleExtend S (-w) = -tupleExtend S w := by
  ext r; by_cases hr : r.2 ∈ S r.1 <;> simp [tupleExtend, hr]
/-- `tupleExtend` preserves scalar multiplication. -/
@[simp] theorem tupleExtend_smul {K R : Type*} [Zero R] [SMulZeroClass K R] {N m : ℕ}
    (S : Fin N → Finset (Fin m)) (c : K) (w : (Σ i : Fin N, S i) → R) :
    tupleExtend S (c • w) = c • tupleExtend S w := by
  ext r; by_cases hr : r.2 ∈ S r.1 <;> simp [tupleExtend, hr]
/-- `tupleExtend S` is injective. -/
theorem tupleExtend_injective {R : Type*} [Zero R] {N m : ℕ} (S : Fin N → Finset (Fin m)) :
    Function.Injective (tupleExtend S : ((Σ i : Fin N, S i) → R) → Fin N × Fin m → R) := by
  intro w₁ w₂ h; ext q; simpa using congrFun h (q.1, q.2.1)
/-- An `N`-tuple `u` satisfies `∀ i, u i ∈ coordSubspace (S i)` if and only if its flattening is of
the form `tupleExtend S w`. -/
theorem forall_mem_coordSubspace_iff_exists_tupleExtend {N m : ℕ}
    {S : Fin N → Finset (Fin m)} {u : Fin N → Fin m → ℝ} :
    (∀ i : Fin N, u i ∈ coordSubspace (S i)) ↔
      ∃ w : (Σ i : Fin N, S i) → ℝ, flattenTuple u = tupleExtend S w := by
  constructor
  · intro hu; refine ⟨fun q ↦ u q.1 q.2.1, ?_⟩; ext ⟨i, j⟩
    by_cases hj : j ∈ S i
    · simp [tupleExtend, hj]
    · simp [tupleExtend, hj, mem_coordSubspace_iff.mp (hu i) j hj]
  · rintro ⟨w, hw⟩ i; rw [mem_coordSubspace_iff]; intro j hj
    simpa [tupleExtend, hj] using congrFun hw (i, j)

private theorem submatrix_sigma_mulVec_eq_mulVec_tupleExtend {R ι : Type*} [NonAssocSemiring R]
    {N m : ℕ} (M : Matrix ι (Fin N × Fin m) R) (S : Fin N → Finset (Fin m))
    (w : (Σ i : Fin N, S i) → R) :
    M.submatrix id (fun (q : Σ i : Fin N, S i) ↦ (q.1, q.2.1)) *ᵥ w = M *ᵥ tupleExtend S w := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ∑ b : S a, M i (a, b.1) * w ⟨a, b⟩ =
      ∑ b ∈ S a, M i (a, b) * tupleExtend S w (a, b) := by
    refine (Finset.sum_congr rfl fun (b : S a) _ ↦ ?_).trans
      (Finset.sum_attach (S a) fun b ↦ M i (a, b) * tupleExtend S w (a, b))
    rw [tupleExtend_apply_of_mem S w b.2]
  refine h1.trans (Finset.sum_subset (Finset.subset_univ (S a)) fun b _ hb ↦ ?_)
  have hnot : ((a, b) : Fin N × Fin m).2 ∉ S ((a, b) : Fin N × Fin m).1 := hb
  simp [tupleExtend_apply_of_notMem S w hnot]

/-- Block-splitting equivalence `(Fin N₁ × Fin d) ⊕ (Fin N₂ × Fin d) ≃ Fin (N₁ + N₂) × Fin d`. -/
def blockSplitEquiv (N₁ N₂ d : ℕ) :
    (Fin N₁ × Fin d) ⊕ (Fin N₂ × Fin d) ≃ Fin (N₁ + N₂) × Fin d :=
  (Equiv.sumProdDistrib (Fin N₁) (Fin N₂) (Fin d)).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin d)))
/-- Evaluation of `blockSplitEquiv` on `Sum.inl (i, j)`. -/
@[simp] theorem blockSplitEquiv_inl (N₁ N₂ d : ℕ) (i : Fin N₁) (j : Fin d) :
    blockSplitEquiv N₁ N₂ d (Sum.inl (i, j)) = (Fin.castAdd N₂ i, j) := rfl
/-- Evaluation of `blockSplitEquiv` on `Sum.inr (i, j)`. -/
@[simp] theorem blockSplitEquiv_inr (N₁ N₂ d : ℕ) (i : Fin N₂) (j : Fin d) :
    blockSplitEquiv N₁ N₂ d (Sum.inr (i, j)) = (Fin.natAdd N₁ i, j) := rfl
/-- Block-splitting equivalence splitting `Fin N × Fin d` into `N - M` and `M` blocks (`M ≤ N`). -/
def blockSplitSubEquiv {M N : ℕ} (hMN : M ≤ N) (d : ℕ) :
    (Fin (N - M) × Fin d) ⊕ (Fin M × Fin d) ≃ Fin N × Fin d :=
  (blockSplitEquiv (N - M) M d).trans
    (Equiv.prodCongr (finCongr (Nat.sub_add_cancel hMN)) (Equiv.refl (Fin d)))
/-- Head-tail block-splitting equivalence `Fin d ⊕ (Fin N × Fin d) ≃ Fin (N + 1) × Fin d`. -/
def oneBlockSplitEquiv (N d : ℕ) : Fin d ⊕ (Fin N × Fin d) ≃ Fin (N + 1) × Fin d where
  toFun := Sum.elim (fun j ↦ (0, j)) (fun q ↦ (q.1.succ, q.2))
  invFun q := Fin.cases (Sum.inl q.2) (fun i ↦ Sum.inr (i, q.2)) q.1
  left_inv x := by rcases x with j | ⟨i, j⟩ <;> rfl
  right_inv q := by rcases q with ⟨i, j⟩; exact Fin.cases rfl (fun _ ↦ rfl) i
/-- Evaluation of `oneBlockSplitEquiv` on `Sum.inl j`. -/
@[simp] theorem oneBlockSplitEquiv_inl (N d : ℕ) (j : Fin d) :
    oneBlockSplitEquiv N d (Sum.inl j) = (0, j) := rfl
/-- Evaluation of `oneBlockSplitEquiv` on `Sum.inr (i, j)`. -/
@[simp] theorem oneBlockSplitEquiv_inr (N d : ℕ) (i : Fin N) (j : Fin d) :
    oneBlockSplitEquiv N d (Sum.inr (i, j)) = (i.succ, j) := rfl
/-- Init-last block-splitting equivalence `(Fin k × Fin d) ⊕ Fin d ≃ Fin (k + 1) × Fin d`. -/
def lastBlockSplitEquiv (k d : ℕ) : (Fin k × Fin d) ⊕ Fin d ≃ Fin (k + 1) × Fin d where
  toFun := Sum.elim (fun q ↦ (q.1.castSucc, q.2)) (fun j ↦ (Fin.last k, j))
  invFun q := Fin.lastCases (Sum.inr q.2) (fun i ↦ Sum.inl (i, q.2)) q.1
  left_inv x := by rcases x with ⟨i, j⟩ | j <;> simp
  right_inv q := by rcases q with ⟨i, j⟩; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
/-- Evaluation of `lastBlockSplitEquiv` on `Sum.inl (i, j)`. -/
@[simp] theorem lastBlockSplitEquiv_inl (k d : ℕ) (i : Fin k) (j : Fin d) :
    lastBlockSplitEquiv k d (Sum.inl (i, j)) = (i.castSucc, j) := rfl
/-- Evaluation of `lastBlockSplitEquiv` on `Sum.inr j`. -/
@[simp] theorem lastBlockSplitEquiv_inr (k d : ℕ) (j : Fin d) :
    lastBlockSplitEquiv k d (Sum.inr j) = (Fin.last k, j) := rfl
/-- Single-block index equivalence `Fin d ≃ Fin 1 × Fin d`. -/
def oneProdEquiv (d : ℕ) : Fin d ≃ Fin 1 × Fin d where
  toFun j := (0, j)
  invFun q := q.2
  left_inv _ := by rfl
  right_inv q := by rcases q with ⟨i, j⟩; exact Prod.ext (Subsingleton.elim 0 i) rfl
/-- Evaluation of `oneProdEquiv`. -/
@[simp] theorem oneProdEquiv_apply (d : ℕ) (j : Fin d) : oneProdEquiv d j = (0, j) := rfl
/-- Head-tail decomposition equivalence for support-indexed dependent pairs over `Fin (N + 1)`. -/
def sigmaSuccSplitEquiv {N m : ℕ} (S : Fin (N + 1) → Finset (Fin m)) :
    (S 0) ⊕ (Σ i : Fin N, ↥(tupleShift S i)) ≃ (Σ i : Fin (N + 1), S i) where
  toFun := Sum.elim (fun j ↦ ⟨0, j⟩) (fun q ↦ ⟨q.1.succ, q.2⟩)
  invFun q := Fin.cases (motive := fun i ↦ S i → (S 0) ⊕ (Σ i : Fin N, ↥(tupleShift S i)))
    (fun j ↦ Sum.inl j) (fun i j ↦ Sum.inr ⟨i, j⟩) q.1 q.2
  left_inv x := by rcases x with j | ⟨i, j⟩ <;> rfl
  right_inv := fun ⟨i, _⟩ ↦ by cases i using Fin.cases <;> rfl
/-- Evaluation of `sigmaSuccSplitEquiv` on `Sum.inl j`. -/
theorem sigmaSuccSplitEquiv_inl {N m : ℕ} (S : Fin (N + 1) → Finset (Fin m)) (j : S 0) :
    sigmaSuccSplitEquiv S (Sum.inl j) = ⟨0, j⟩ := rfl
/-- Evaluation of `sigmaSuccSplitEquiv` on `Sum.inr q`. -/
theorem sigmaSuccSplitEquiv_inr {N m : ℕ} (S : Fin (N + 1) → Finset (Fin m))
    (q : Σ i : Fin N, ↥(tupleShift S i)) :
    sigmaSuccSplitEquiv S (Sum.inr q) = ⟨q.1.succ, q.2⟩ := rfl

namespace LinearSystem

variable {n m p : ℕ}

/-- Finite-horizon observability block matrix `O_N` with `q`-th block row `C A^q`. -/
noncomputable def obsMatrix (sys : LinearSystem n m p) (N : ℕ) :
    Matrix (Fin N × Fin p) (Fin n) ℝ := Matrix.of fun q j ↦ (sys.C * sys.A ^ (q.1 : ℕ)) q.2 j
/-- Unfolding equation for `obsMatrix`. -/
theorem obsMatrix_def (sys : LinearSystem n m p) (N : ℕ) :
    sys.obsMatrix N = Matrix.of fun q j ↦ (sys.C * sys.A ^ (q.1 : ℕ)) q.2 j := rfl
/-- Entrywise evaluation of `obsMatrix`. -/
@[simp, grind =] theorem obsMatrix_apply (sys : LinearSystem n m p) (N : ℕ) (q : Fin N × Fin p)
    (j : Fin n) : sys.obsMatrix N q j = (sys.C * sys.A ^ (q.1 : ℕ)) q.2 j := rfl
/-- Evaluation of `obsMatrix N *ᵥ x` at `(q.1, q.2)`. -/
@[simp] theorem obsMatrix_mulVec_apply (sys : LinearSystem n m p) (N : ℕ) (x : Fin n → ℝ)
    (q : Fin N × Fin p) : (sys.obsMatrix N *ᵥ x) q = ((sys.C * sys.A ^ (q.1 : ℕ)) *ᵥ x) q.2 := by
  simp [Matrix.mulVec, dotProduct]

/-- Finite-horizon lower-block-triangular Markov response matrix `Γ_N`. -/
noncomputable def respMatrix (sys : LinearSystem n m p) (N : ℕ) :
    Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ :=
  Matrix.of fun q r ↦
    if (r.1 : ℕ) = (q.1 : ℕ) then sys.D q.2 r.2
    else if (r.1 : ℕ) < (q.1 : ℕ) then
      (sys.C * sys.A ^ ((q.1 : ℕ) - 1 - (r.1 : ℕ)) * sys.B) q.2 r.2
    else 0
/-- Unfolding equation for `respMatrix`. -/
theorem respMatrix_def (sys : LinearSystem n m p) (N : ℕ) :
    sys.respMatrix N = Matrix.of fun q r ↦
      if (r.1 : ℕ) = (q.1 : ℕ) then sys.D q.2 r.2
      else if (r.1 : ℕ) < (q.1 : ℕ) then
        (sys.C * sys.A ^ ((q.1 : ℕ) - 1 - (r.1 : ℕ)) * sys.B) q.2 r.2
      else 0 := rfl
/-- Entrywise evaluation of `respMatrix`. -/
@[simp, grind =] theorem respMatrix_apply (sys : LinearSystem n m p) (N : ℕ)
    (q : Fin N × Fin p) (r : Fin N × Fin m) :
    sys.respMatrix N q r =
      if (r.1 : ℕ) = (q.1 : ℕ) then sys.D q.2 r.2
      else if (r.1 : ℕ) < (q.1 : ℕ) then
        (sys.C * sys.A ^ ((q.1 : ℕ) - 1 - (r.1 : ℕ)) * sys.B) q.2 r.2
      else 0 := rfl

/-- Finite-horizon controllability matrix `C_N = [A^{N-1}B, …, AB, B]` in reversed power order. -/
noncomputable def ctrbMatrix (sys : LinearSystem n m p) (N : ℕ) :
    Matrix (Fin n) (Fin N × Fin m) ℝ :=
  Matrix.of fun i r ↦ (sys.A ^ (N - 1 - (r.1 : ℕ)) * sys.B) i r.2
/-- Unfolding equation for `ctrbMatrix`. -/
theorem ctrbMatrix_def (sys : LinearSystem n m p) (N : ℕ) :
    sys.ctrbMatrix N = Matrix.of fun i r ↦ (sys.A ^ (N - 1 - (r.1 : ℕ)) * sys.B) i r.2 := rfl
/-- Entrywise evaluation of `ctrbMatrix`. -/
@[simp, grind =] theorem ctrbMatrix_apply (sys : LinearSystem n m p) (N : ℕ) (i : Fin n)
    (r : Fin N × Fin m) : sys.ctrbMatrix N i r = (sys.A ^ (N - 1 - (r.1 : ℕ)) * sys.B) i r.2 := rfl

/-- Support-tuple controllability submatrix `C_S` retaining columns `S i` in block `i`. -/
noncomputable def ctrbSubmatrix (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin N → Finset (Fin m)) : Matrix (Fin n) (Σ i : Fin N, S i) ℝ :=
  (sys.ctrbMatrix N).submatrix id (fun q ↦ (q.1, q.2.1))
/-- Unfolding equation for `ctrbSubmatrix`. -/
theorem ctrbSubmatrix_def (sys : LinearSystem n m p) {N : ℕ} (S : Fin N → Finset (Fin m)) :
    sys.ctrbSubmatrix S = (sys.ctrbMatrix N).submatrix id (fun q ↦ (q.1, q.2.1)) := rfl
/-- Entrywise evaluation of `ctrbSubmatrix`. -/
@[simp, grind =] theorem ctrbSubmatrix_apply (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin N → Finset (Fin m)) (i : Fin n) (q : Σ j : Fin N, S j) :
    sys.ctrbSubmatrix S i q = sys.ctrbMatrix N i (q.1, q.2.1) := rfl

/-- Support-tuple response submatrix `Γ_S` retaining columns `S i` in block `i`. -/
noncomputable def respSubmatrix (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin N → Finset (Fin m)) : Matrix (Fin N × Fin p) (Σ i : Fin N, S i) ℝ :=
  (sys.respMatrix N).submatrix id (fun q ↦ (q.1, q.2.1))
/-- Unfolding equation for `respSubmatrix`. -/
theorem respSubmatrix_def (sys : LinearSystem n m p) {N : ℕ} (S : Fin N → Finset (Fin m)) :
    sys.respSubmatrix S = (sys.respMatrix N).submatrix id (fun q ↦ (q.1, q.2.1)) := rfl
/-- Entrywise evaluation of `respSubmatrix`. -/
@[simp, grind =] theorem respSubmatrix_apply (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin N → Finset (Fin m)) (q : Fin N × Fin p) (r : Σ j : Fin N, S j) :
    sys.respSubmatrix S q r = sys.respMatrix N q (r.1, r.2.1) := rfl
/-- Multiplying `ctrbSubmatrix S` by `w` equals multiplying `ctrbMatrix N` by `tupleExtend S w`. -/
theorem ctrbSubmatrix_mulVec_eq (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin N → Finset (Fin m)) (w : (Σ i : Fin N, S i) → ℝ) :
    sys.ctrbSubmatrix S *ᵥ w = sys.ctrbMatrix N *ᵥ tupleExtend S w :=
  submatrix_sigma_mulVec_eq_mulVec_tupleExtend (sys.ctrbMatrix N) S w
/-- Multiplying `respSubmatrix S` by `w` equals multiplying `respMatrix N` by `tupleExtend S w`. -/
theorem respSubmatrix_mulVec_eq (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin N → Finset (Fin m)) (w : (Σ i : Fin N, S i) → ℝ) :
    sys.respSubmatrix S *ᵥ w = sys.respMatrix N *ᵥ tupleExtend S w :=
  submatrix_sigma_mulVec_eq_mulVec_tupleExtend (sys.respMatrix N) S w
/-- Complexified `ctrbSubmatrix` action via `tupleExtend`. -/
theorem ctrbSubmatrix_map_ofReal_mulVec_eq (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin N → Finset (Fin m)) (w : (Σ i : Fin N, S i) → ℂ) :
    (sys.ctrbSubmatrix S).map Complex.ofReal *ᵥ w =
      (sys.ctrbMatrix N).map Complex.ofReal *ᵥ tupleExtend S w :=
  submatrix_sigma_mulVec_eq_mulVec_tupleExtend ((sys.ctrbMatrix N).map Complex.ofReal) S w
/-- Complexified `respSubmatrix` action via `tupleExtend`. -/
theorem respSubmatrix_map_ofReal_mulVec_eq (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin N → Finset (Fin m)) (w : (Σ i : Fin N, S i) → ℂ) :
    (sys.respSubmatrix S).map Complex.ofReal *ᵥ w =
      (sys.respMatrix N).map Complex.ofReal *ᵥ tupleExtend S w :=
  submatrix_sigma_mulVec_eq_mulVec_tupleExtend ((sys.respMatrix N).map Complex.ofReal) S w

/-! ### Block decomposition identities and rank monotonicity -/

/-- Horizon-`1` observability matrix reduces to `C`. -/
@[simp] theorem obsMatrix_one (sys : LinearSystem n m p) :
    (sys.obsMatrix 1).submatrix (oneProdEquiv p) id = sys.C := by ext j l; simp
/-- Block-row decomposition `O_{N₁ + N₂} = [O_{N₁}; O_{N₂} A^{N₁}]`. -/
theorem obsMatrix_add_blocks (sys : LinearSystem n m p) (N₁ N₂ : ℕ) :
    (sys.obsMatrix (N₁ + N₂)).submatrix (blockSplitEquiv N₁ N₂ p) id =
      Matrix.fromRows (sys.obsMatrix N₁) (sys.obsMatrix N₂ * sys.A ^ N₁) := by
  ext (⟨q₁, j⟩ | ⟨q₂, j⟩) l
  · simp
  · simp only [blockSplitEquiv_inr, Matrix.submatrix_apply, id_eq, obsMatrix_apply, Fin.val_natAdd,
      Nat.add_comm N₁ (q₂ : ℕ), pow_add, ← Matrix.mul_assoc, Matrix.fromRows_apply_inr]
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl

/-- Block-column decomposition `C_{N₁ + N₂} = [A^{N₂} C_{N₁}, C_{N₂}]`. -/
theorem ctrbMatrix_add_blocks (sys : LinearSystem n m p) (N₁ N₂ : ℕ) :
    (sys.ctrbMatrix (N₁ + N₂)).submatrix id (blockSplitEquiv N₁ N₂ m) =
      Matrix.fromCols (sys.A ^ N₂ * sys.ctrbMatrix N₁) (sys.ctrbMatrix N₂) := by
  ext i (⟨r₁, l⟩ | ⟨r₂, l⟩)
  · have hexp : N₁ + N₂ - 1 - (r₁ : ℕ) = N₂ + (N₁ - 1 - (r₁ : ℕ)) := by omega
    simp only [blockSplitEquiv_inl, Matrix.submatrix_apply, id_eq, ctrbMatrix_apply,
      Fin.val_castAdd, hexp, pow_add, Matrix.mul_assoc, Matrix.fromCols_apply_inl]
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  · have hexp : N₁ + N₂ - 1 - (N₁ + (r₂ : ℕ)) = N₂ - 1 - (r₂ : ℕ) := by omega
    simp [hexp]

private theorem ctrbMatrix_succ_blocks (sys : LinearSystem n m p) (k : ℕ) :
    (sys.ctrbMatrix (k + 1)).submatrix id (lastBlockSplitEquiv k m) =
      Matrix.fromCols (sys.A * sys.ctrbMatrix k) sys.B := by
  ext i (⟨r, l⟩ | l)
  · have hexp : k - (r : ℕ) = 1 + (k - 1 - (r : ℕ)) := by omega
    simp only [lastBlockSplitEquiv_inl, Matrix.submatrix_apply, id_eq, ctrbMatrix_apply,
      Fin.val_castSucc, Nat.add_sub_cancel, hexp, pow_add, pow_one, Matrix.mul_assoc,
      Matrix.fromCols_apply_inl]
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  · simp

private theorem ctrbMatrix_one_add_blocks (sys : LinearSystem n m p) (k : ℕ) :
    (sys.ctrbMatrix (k + 1)).submatrix id (oneBlockSplitEquiv k m) =
      Matrix.fromCols (sys.A ^ k * sys.B) (sys.ctrbMatrix k) := by
  ext i (l | ⟨r, l⟩); · simp
  · simp [Nat.sub_sub, Nat.add_comm]

/-- Explicit block sum expansion of `ctrbMatrix N *ᵥ w`. -/
theorem ctrbMatrix_mulVec_eq_sum (sys : LinearSystem n m p) (N : ℕ) (w : Fin N × Fin m → ℝ) :
    sys.ctrbMatrix N *ᵥ w =
      ∑ r : Fin N, sys.A ^ (N - 1 - (r : ℕ)) *ᵥ (sys.B *ᵥ fun l ↦ w (r, l)) := by
  have h1 : sys.ctrbMatrix N *ᵥ w =
      ∑ r : Fin N, (sys.A ^ (N - 1 - (r : ℕ)) * sys.B) *ᵥ fun l ↦ w (r, l) := by
    ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [h1]; exact Finset.sum_congr rfl fun r _ ↦ (Matrix.mulVec_mulVec _ _ _).symm

/-- Action of `ctrbMatrix (k + 1)` on `(w_init, u_k)`. -/
theorem ctrbMatrix_succ (sys : LinearSystem n m p) (k : ℕ)
    (w_init : Fin k × Fin m → ℝ) (u_k : Fin m → ℝ) :
    sys.ctrbMatrix (k + 1) *ᵥ (Sum.elim w_init u_k ∘ (lastBlockSplitEquiv k m).symm) =
      sys.A *ᵥ (sys.ctrbMatrix k *ᵥ w_init) + sys.B *ᵥ u_k := by
  have h := congrArg (fun M ↦ M *ᵥ Sum.elim w_init u_k) (sys.ctrbMatrix_succ_blocks k)
  simpa [Matrix.submatrix_mulVec_equiv, Matrix.fromCols_mulVec, Matrix.mulVec_mulVec] using h
/-- Action of `ctrbMatrix (k + 1)` on `(u₀, w_tail)`. -/
theorem ctrbMatrix_one_add_mulVec (sys : LinearSystem n m p) (k : ℕ)
    (u₀ : Fin m → ℝ) (w_tail : Fin k × Fin m → ℝ) :
    sys.ctrbMatrix (k + 1) *ᵥ (Sum.elim u₀ w_tail ∘ (oneBlockSplitEquiv k m).symm) =
      sys.A ^ k *ᵥ (sys.B *ᵥ u₀) + sys.ctrbMatrix k *ᵥ w_tail := by
  have h := congrArg (fun M ↦ M *ᵥ Sum.elim u₀ w_tail) (sys.ctrbMatrix_one_add_blocks k)
  simpa [Matrix.submatrix_mulVec_equiv, Matrix.fromCols_mulVec, Matrix.mulVec_mulVec] using h
/-- Action of `ctrbMatrix (k + 1)` on `flattenTuple (seqSlice u j (k + 1))` splitting at the end. -/
theorem ctrbMatrix_succ_mulVec_seqSlice (sys : LinearSystem n m p) (u : ℕ → Fin m → ℝ) (j k : ℕ) :
    sys.ctrbMatrix (k + 1) *ᵥ flattenTuple (seqSlice u j (k + 1)) =
      sys.A *ᵥ (sys.ctrbMatrix k *ᵥ flattenTuple (seqSlice u j k)) + sys.B *ᵥ u (j + k) := by
  rw [← sys.ctrbMatrix_succ k (flattenTuple (seqSlice u j k)) (u (j + k))]
  congr 1; refine (Equiv.eq_comp_symm (lastBlockSplitEquiv k m) _ _).mpr ?_
  ext (⟨i, l⟩ | l) <;> simp

/-- Two-block decomposition of `respMatrix (N₁ + N₂)` into `respMatrix N₁`, `0`,
`obsMatrix N₂ * ctrbMatrix N₁`, and `respMatrix N₂`. -/
theorem respMatrix_add_blocks (sys : LinearSystem n m p) (N₁ N₂ : ℕ) :
    (sys.respMatrix (N₁ + N₂)).submatrix (blockSplitEquiv N₁ N₂ p) (blockSplitEquiv N₁ N₂ m) =
      Matrix.fromBlocks (sys.respMatrix N₁) 0
        (sys.obsMatrix N₂ * sys.ctrbMatrix N₁) (sys.respMatrix N₂) := by
  ext (⟨q₁, j⟩ | ⟨q₂, j⟩) (⟨r₁, l⟩ | ⟨r₂, l⟩)
  · simp
  · have hne : N₁ + (r₂ : ℕ) ≠ (q₁ : ℕ) := by omega
    have hlt : ¬ N₁ + (r₂ : ℕ) < (q₁ : ℕ) := by omega
    simp [hne, hlt]
  · have hne : (r₁ : ℕ) ≠ N₁ + (q₂ : ℕ) := by omega
    have hlt : (r₁ : ℕ) < N₁ + (q₂ : ℕ) := by omega
    have hexp : N₁ + (q₂ : ℕ) - 1 - (r₁ : ℕ) = (q₂ : ℕ) + (N₁ - 1 - (r₁ : ℕ)) := by omega
    simp only [blockSplitEquiv_inr, blockSplitEquiv_inl, Matrix.submatrix_apply, respMatrix_apply,
      Fin.val_natAdd, Fin.val_castAdd, hne, ↓reduceIte, hlt, hexp, pow_add,
      Matrix.fromBlocks_apply₂₁]
    have hmul : sys.C * (sys.A ^ (q₂ : ℕ) * sys.A ^ (N₁ - 1 - (r₁ : ℕ))) * sys.B =
        (sys.C * sys.A ^ (q₂ : ℕ)) * (sys.A ^ (N₁ - 1 - (r₁ : ℕ)) * sys.B) := by
      simp [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_apply, Matrix.mul_apply]; rfl
  · by_cases heq : (r₂ : ℕ) = (q₂ : ℕ)
    · simp [heq]
    · by_cases hlt : (r₂ : ℕ) < (q₂ : ℕ)
      · have hexp : N₁ + (q₂ : ℕ) - 1 - (N₁ + (r₂ : ℕ)) = (q₂ : ℕ) - 1 - (r₂ : ℕ) := by omega
        simp [heq, hlt, hexp]
      · simp [heq, hlt]
/-- Block decomposition of `respMatrix N` into `(N - M)` and `M` blocks for `M ≤ N`. -/
theorem respMatrix_sub_add_blocks (sys : LinearSystem n m p) {M N : ℕ} (hMN : M ≤ N) :
    (sys.respMatrix N).submatrix (blockSplitSubEquiv hMN p) (blockSplitSubEquiv hMN m) =
      Matrix.fromBlocks (sys.respMatrix (N - M)) 0
        (sys.obsMatrix M * sys.ctrbMatrix (N - M)) (sys.respMatrix M) := by
  rw [← sys.respMatrix_add_blocks (N - M) M]; ext q r; simp [blockSplitSubEquiv]
/-- One-step block decomposition `Γ_{N + 1} = [[D, 0], [O_N B, Γ_N]]`. -/
theorem respMatrix_succ_blocks (sys : LinearSystem n m p) (N : ℕ) :
    (sys.respMatrix (N + 1)).submatrix (oneBlockSplitEquiv N p) (oneBlockSplitEquiv N m) =
      Matrix.fromBlocks sys.D 0 (sys.obsMatrix N * sys.B) (sys.respMatrix N) := by
  ext (j | ⟨q, j⟩) (l | ⟨r, l⟩)
  · simp
  · simp
  · have hmul : (sys.C * sys.A ^ (q : ℕ) * sys.B) j l = (sys.obsMatrix N * sys.B) (q, j) l := by
      simp [Matrix.mul_apply]
    simpa [Nat.succ_ne_zero] using hmul
  · by_cases heq : (r : ℕ) = (q : ℕ)
    · simp [heq]
    · by_cases hlt : (r : ℕ) < (q : ℕ) <;> simp [heq, hlt, Nat.sub_sub, Nat.add_comm]

/-- Head-tail block decomposition of `respSubmatrix S` for `S : Fin (N + 1) → Finset (Fin m)`. -/
theorem respSubmatrix_succ_blocks (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin (N + 1) → Finset (Fin m)) :
    (sys.respSubmatrix S).submatrix (oneBlockSplitEquiv N p) (sigmaSuccSplitEquiv S) =
      Matrix.fromBlocks (colSubmatrix sys.D (S 0)) 0
        (sys.obsMatrix N * colSubmatrix sys.B (S 0)) (sys.respSubmatrix (tupleShift S)) := by
  ext (j | ⟨q, j⟩) (l | r)
  · dsimp only [Matrix.submatrix_apply, oneBlockSplitEquiv_inl, sigmaSuccSplitEquiv_inl,
      Matrix.fromBlocks_apply₁₁, respSubmatrix_apply, id_eq]; simp
  · dsimp only [Matrix.submatrix_apply, oneBlockSplitEquiv_inl, sigmaSuccSplitEquiv_inr,
      Matrix.fromBlocks_apply₁₂, respSubmatrix_apply, id_eq]; simp
  · dsimp only [Matrix.submatrix_apply, oneBlockSplitEquiv_inr, sigmaSuccSplitEquiv_inl,
      Matrix.fromBlocks_apply₂₁, respSubmatrix_apply, id_eq]
    have hmul : (sys.C * sys.A ^ (q : ℕ) * sys.B) j l.1 =
        (sys.obsMatrix N * colSubmatrix sys.B (S 0)) (q, j) l := by simp [Matrix.mul_apply]
    simpa [Nat.succ_ne_zero] using hmul
  · dsimp only [Matrix.submatrix_apply, oneBlockSplitEquiv_inr, sigmaSuccSplitEquiv_inr,
      Matrix.fromBlocks_apply₂₂, respSubmatrix_apply, id_eq]
    by_cases heq : (r.1 : ℕ) = (q : ℕ)
    · simp [heq]
    · by_cases hlt : (r.1 : ℕ) < (q : ℕ) <;> simp [heq, hlt, Nat.sub_sub, Nat.add_comm]

/-- Top block of `respSubmatrix S *ᵥ w` at time `0`. -/
theorem respSubmatrix_succ_mulVec_zero (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin (N + 1) → Finset (Fin m)) (w : (Σ i : Fin (N + 1), S i) → ℝ) :
    (fun j : Fin p ↦ (sys.respSubmatrix S *ᵥ w) (0, j)) =
      colSubmatrix sys.D (S 0) *ᵥ (fun l : S 0 ↦ w ⟨0, l⟩) := by
  let v := Sum.elim (fun l : S 0 ↦ w ⟨0, l⟩)
    (fun r : Σ i : Fin N, ↥(tupleShift S i) ↦ w ⟨r.1.succ, r.2⟩)
  have hw : w = v ∘ (sigmaSuccSplitEquiv S).symm :=
    (Equiv.eq_comp_symm (sigmaSuccSplitEquiv S) _ _).mpr (by ext (l | r) <;> rfl)
  have h := congrArg (fun M ↦ M *ᵥ v) (sys.respSubmatrix_succ_blocks S)
  ext j; conv_lhs => rw [hw]
  simpa only [v, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Function.comp_apply,
    oneBlockSplitEquiv_inl, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    add_zero] using congrFun h (Sum.inl j)
/-- Bottom block of `respSubmatrix S *ᵥ w` on indices `1, …, N`. -/
theorem respSubmatrix_succ_mulVec_succ (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin (N + 1) → Finset (Fin m)) (w : (Σ i : Fin (N + 1), S i) → ℝ) :
    (fun q : Fin N × Fin p ↦ (sys.respSubmatrix S *ᵥ w) (q.1.succ, q.2)) =
      (sys.obsMatrix N * colSubmatrix sys.B (S 0)) *ᵥ (fun l : S 0 ↦ w ⟨0, l⟩) +
        sys.respSubmatrix (tupleShift S) *ᵥ
          (fun r : Σ i : Fin N, ↥(tupleShift S i) ↦ w ⟨r.1.succ, r.2⟩) := by
  let v := Sum.elim (fun l : S 0 ↦ w ⟨0, l⟩)
    (fun r : Σ i : Fin N, ↥(tupleShift S i) ↦ w ⟨r.1.succ, r.2⟩)
  have hw : w = v ∘ (sigmaSuccSplitEquiv S).symm :=
    (Equiv.eq_comp_symm (sigmaSuccSplitEquiv S) _ _).mpr (by ext (l | r) <;> rfl)
  have h := congrArg (fun M ↦ M *ᵥ v) (sys.respSubmatrix_succ_blocks S)
  ext ⟨q₁, q₂⟩; conv_lhs => rw [hw]
  simpa only [v, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Function.comp_apply,
    oneBlockSplitEquiv_inr, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr] using
    congrFun h (Sum.inr (q₁, q₂))
/-- Rank identity for `respSubmatrix S` in block-triangular head-tail form. -/
theorem rank_respSubmatrix_succ (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin (N + 1) → Finset (Fin m)) :
    (sys.respSubmatrix S).rank =
      (Matrix.fromBlocks (colSubmatrix sys.D (S 0)) 0
        (sys.obsMatrix N * colSubmatrix sys.B (S 0)) (sys.respSubmatrix (tupleShift S))).rank := by
  rw [← sys.respSubmatrix_succ_blocks S, Matrix.rank_submatrix]
/-- Rank monotonicity `(sys.respMatrix N).rank ≤ (sys.respMatrix (N + 1)).rank`. -/
theorem rank_respMatrix_le_succ (sys : LinearSystem n m p) (N : ℕ) :
    (sys.respMatrix N).rank ≤ (sys.respMatrix (N + 1)).rank := by
  have hsub : (sys.respMatrix (N + 1)).submatrix
      (fun q : Fin N × Fin p ↦ (q.1.succ, q.2))
      (fun r : Fin N × Fin m ↦ (r.1.succ, r.2)) = sys.respMatrix N := by
    ext ⟨q, j⟩ ⟨r, l⟩
    by_cases heq : (r : ℕ) = (q : ℕ)
    · simp [heq]
    · by_cases hlt : (r : ℕ) < (q : ℕ) <;> simp [heq, hlt, Nat.sub_sub, Nat.add_comm]
  rw [← hsub]; exact Matrix.rank_submatrix_le _ _ _
/-- Rank monotonicity `(sys.respSubmatrix (tupleShift S)).rank ≤ (sys.respSubmatrix S).rank`. -/
theorem rank_respSubmatrix_tupleShift_le (sys : LinearSystem n m p) {N : ℕ}
    (S : Fin (N + 1) → Finset (Fin m)) :
    (sys.respSubmatrix (tupleShift S)).rank ≤ (sys.respSubmatrix S).rank := by
  have hsub : (sys.respSubmatrix S).submatrix
      (fun q : Fin N × Fin p ↦ (q.1.succ, q.2))
      (fun r : Σ i : Fin N, ↥(tupleShift S i) ↦ ⟨r.1.succ, r.2⟩) =
      sys.respSubmatrix (tupleShift S) := by
    ext ⟨q, j⟩ r; dsimp only [Matrix.submatrix_apply, respSubmatrix_apply, id_eq]
    by_cases heq : (r.1 : ℕ) = (q : ℕ)
    · simp [heq]
    · by_cases hlt : (r.1 : ℕ) < (q : ℕ) <;> simp [heq, hlt, Nat.sub_sub, Nat.add_comm]
  rw [← hsub]; exact Matrix.rank_submatrix_le _ _ _

/-! ### State trajectory and infinite-horizon response -/

/-- State trajectory `x_k` of `sys` from initial state `x₀` driven by input sequence `u`. -/
noncomputable def stateTraj (sys : LinearSystem n m p) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => sys.A *ᵥ stateTraj sys x₀ u k + sys.B *ᵥ u k
/-- Recursive characterization of `stateTraj`. -/
theorem stateTraj_def (sys : LinearSystem n m p) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    sys.stateTraj x₀ u k =
      match k with
      | 0 => x₀
      | k + 1 => sys.A *ᵥ sys.stateTraj x₀ u k + sys.B *ᵥ u k := by cases k <;> rfl
/-- Initial state `stateTraj x₀ u 0 = x₀`. -/
@[simp, grind =] theorem stateTraj_zero (sys : LinearSystem n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) : sys.stateTraj x₀ u 0 = x₀ := rfl
/-- One-step recursion `stateTraj x₀ u (k + 1) = A x_k + B u_k`. -/
@[simp, grind =] theorem stateTraj_succ (sys : LinearSystem n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) :
    sys.stateTraj x₀ u (k + 1) = sys.A *ᵥ sys.stateTraj x₀ u k + sys.B *ᵥ u k := rfl
/-- Zero initial state and zero input produce the zero state trajectory. -/
@[simp] theorem stateTraj_zero_zero (sys : LinearSystem n m p) : sys.stateTraj 0 0 = 0 := by
  ext k i; induction k generalizing i with
  | zero => simp
  | succ k ih => have hk : sys.stateTraj 0 0 k = 0 := funext ih; simp [hk]
/-- `stateTraj` is additive in `(x₀, u)`. -/
theorem stateTraj_add_inputs (sys : LinearSystem n m p) (x₀ x₀' : Fin n → ℝ)
    (u u' : ℕ → Fin m → ℝ) :
    sys.stateTraj (x₀ + x₀') (u + u') = sys.stateTraj x₀ u + sys.stateTraj x₀' u' := by
  ext k i; induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hk : sys.stateTraj (x₀ + x₀') (u + u') k =
        sys.stateTraj x₀ u k + sys.stateTraj x₀' u' k := funext ih
    simp only [stateTraj_succ, hk, Pi.add_apply, Matrix.mulVec_add]; abel
/-- `stateTraj` commutes with scalar multiplication. -/
theorem stateTraj_smul (sys : LinearSystem n m p) (c : ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    sys.stateTraj (c • x₀) (c • u) = c • sys.stateTraj x₀ u := by
  ext k i; induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hk := funext ih
    simp only [stateTraj_succ, hk, Pi.smul_apply, Matrix.mulVec_smul]
    rw [← smul_add, Pi.smul_apply]
/-- `stateTraj` commutes with negation. -/
theorem stateTraj_neg (sys : LinearSystem n m p) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    sys.stateTraj (-x₀) (-u) = -sys.stateTraj x₀ u := by
  simpa using sys.stateTraj_smul (-1 : ℝ) x₀ u
/-- `stateTraj` preserves subtraction in `(x₀, u)`. -/
theorem stateTraj_sub_inputs (sys : LinearSystem n m p) (x₀ x₀' : Fin n → ℝ)
    (u u' : ℕ → Fin m → ℝ) :
    sys.stateTraj (x₀ - x₀') (u - u') = sys.stateTraj x₀ u - sys.stateTraj x₀' u' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sys.stateTraj_add_inputs, sys.stateTraj_neg, sub_eq_add_neg]
/-- Causality of `stateTraj`: `x_k` depends only on `u 0, …, u (k - 1)`. -/
theorem stateTraj_congr (sys : LinearSystem n m p) (x₀ : Fin n → ℝ)
    {u u' : ℕ → Fin m → ℝ} {k : ℕ} (hu : ∀ j < k, u j = u' j) :
    sys.stateTraj x₀ u k = sys.stateTraj x₀ u' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stateTraj_succ, stateTraj_succ, ih (fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)),
      hu k (Nat.lt_succ_self k)]
/-- Semigroup property `x_{k + j} = stateTraj x_k (σ^k u) j`. -/
theorem stateTraj_add (sys : LinearSystem n m p) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (k j : ℕ) :
    sys.stateTraj x₀ u (k + j) = sys.stateTraj (sys.stateTraj x₀ u k) (seqShift^[k] u) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, stateTraj_succ, stateTraj_succ, ih, iterate_seqShift_apply, Nat.add_comm j k]
/-- Explicit rollout formula `stateTraj x₀ u k = A^k x₀ + C_k [u]_0^k`. -/
theorem stateTraj_eq_pow_add_ctrbMatrix (sys : LinearSystem n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) :
    sys.stateTraj x₀ u k =
      sys.A ^ k *ᵥ x₀ + sys.ctrbMatrix k *ᵥ flattenTuple (seqSlice u 0 k) := by
  induction k with
  | zero => ext i; simp [Matrix.mulVec, dotProduct]
  | succ k ih =>
    rw [stateTraj_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      sys.ctrbMatrix_succ_mulVec_seqSlice u 0 k, Nat.zero_add, add_assoc]

/-- Infinite-horizon output response `γ(x₀, u)_k = C x_k + D u_k`. -/
noncomputable def infResponse (sys : LinearSystem n m p) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    ℕ → Fin p → ℝ := fun k ↦ sys.C *ᵥ sys.stateTraj x₀ u k + sys.D *ᵥ u k
/-- Unfolding equation for `infResponse`. -/
theorem infResponse_def (sys : LinearSystem n m p) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    sys.infResponse x₀ u = fun k ↦ sys.C *ᵥ sys.stateTraj x₀ u k + sys.D *ᵥ u k := rfl
/-- Pointwise evaluation of `infResponse` at time `k`. -/
@[simp, grind =] theorem infResponse_apply (sys : LinearSystem n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) :
    sys.infResponse x₀ u k = sys.C *ᵥ sys.stateTraj x₀ u k + sys.D *ᵥ u k := rfl
/-- Zero-state infinite-horizon output response `γ₀(u) = γ(0, u)`. -/
noncomputable def zeroResponse (sys : LinearSystem n m p) (u : ℕ → Fin m → ℝ) : ℕ → Fin p → ℝ :=
  sys.infResponse 0 u
/-- Unfolding equation for `zeroResponse`. -/
theorem zeroResponse_def (sys : LinearSystem n m p) (u : ℕ → Fin m → ℝ) :
    sys.zeroResponse u = sys.infResponse 0 u := rfl
/-- Pointwise evaluation of `zeroResponse` at time `k`. -/
@[simp] theorem zeroResponse_apply (sys : LinearSystem n m p) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    sys.zeroResponse u k = sys.C *ᵥ sys.stateTraj 0 u k + sys.D *ᵥ u k := rfl
/-- Zero initial state and zero input yield zero output response. -/
@[simp] theorem infResponse_zero_zero (sys : LinearSystem n m p) : sys.infResponse 0 0 = 0 := by
  ext k j; simp
/-- Zero input yields zero zero-state response. -/
@[simp] theorem zeroResponse_zero (sys : LinearSystem n m p) : sys.zeroResponse 0 = 0 :=
  sys.infResponse_zero_zero
/-- Joint linearity of `infResponse` in initial state and input sequence. -/
theorem infResponse_linear (sys : LinearSystem n m p) (α β : ℝ) (x₀ x₀' : Fin n → ℝ)
    (u u' : ℕ → Fin m → ℝ) :
    sys.infResponse (α • x₀ + β • x₀') (α • u + β • u') =
      α • sys.infResponse x₀ u + β • sys.infResponse x₀' u' := by
  ext k j
  simp only [infResponse_apply, sys.stateTraj_add_inputs, sys.stateTraj_smul, Pi.add_apply,
    Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul]; ring
/-- Additivity of `infResponse`. -/
@[simp] theorem infResponse_add (sys : LinearSystem n m p) (x₀ x₀' : Fin n → ℝ)
    (u u' : ℕ → Fin m → ℝ) :
    sys.infResponse (x₀ + x₀') (u + u') = sys.infResponse x₀ u + sys.infResponse x₀' u' := by
  simpa using sys.infResponse_linear 1 1 x₀ x₀' u u'
/-- Scalar homogeneity of `infResponse`. -/
@[simp] theorem infResponse_smul (sys : LinearSystem n m p) (c : ℝ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) :
    sys.infResponse (c • x₀) (c • u) = c • sys.infResponse x₀ u := by
  simpa using sys.infResponse_linear c 0 x₀ 0 u 0
/-- Negation equivariance of `infResponse`. -/
@[simp] theorem infResponse_neg (sys : LinearSystem n m p) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    sys.infResponse (-x₀) (-u) = -sys.infResponse x₀ u := by
  simpa using sys.infResponse_smul (-1 : ℝ) x₀ u
/-- Subtraction preservation of `infResponse`. -/
@[simp] theorem infResponse_sub (sys : LinearSystem n m p) (x₀ x₀' : Fin n → ℝ)
    (u u' : ℕ → Fin m → ℝ) :
    sys.infResponse (x₀ - x₀') (u - u') = sys.infResponse x₀ u - sys.infResponse x₀' u' := by
  simp [sub_eq_add_neg]
/-- Additivity of `zeroResponse`. -/
@[simp] theorem zeroResponse_add (sys : LinearSystem n m p) (u u' : ℕ → Fin m → ℝ) :
    sys.zeroResponse (u + u') = sys.zeroResponse u + sys.zeroResponse u' := by
  simpa [zeroResponse_def] using sys.infResponse_add 0 0 u u'
/-- Subtraction preservation of `zeroResponse`. -/
@[simp] theorem zeroResponse_sub (sys : LinearSystem n m p) (u u' : ℕ → Fin m → ℝ) :
    sys.zeroResponse (u - u') = sys.zeroResponse u - sys.zeroResponse u' := by
  simpa [zeroResponse_def] using sys.infResponse_sub 0 0 u u'
/-- Negation preservation of `zeroResponse`. -/
@[simp] theorem zeroResponse_neg (sys : LinearSystem n m p) (u : ℕ → Fin m → ℝ) :
    sys.zeroResponse (-u) = -sys.zeroResponse u := by
  simpa [zeroResponse_def] using sys.infResponse_neg 0 u
/-- Scalar homogeneity of `zeroResponse`. -/
@[simp] theorem zeroResponse_smul (sys : LinearSystem n m p) (c : ℝ) (u : ℕ → Fin m → ℝ) :
    sys.zeroResponse (c • u) = c • sys.zeroResponse u := by
  simpa [zeroResponse_def] using sys.infResponse_smul c 0 u

/-- Finite-horizon window rollout `[γ(x₀, u)]_k^N = O_N x_k + Γ_N [u]_k^N`. -/
theorem flattenTuple_seqSlice_infResponse (sys : LinearSystem n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k N : ℕ) :
    flattenTuple (seqSlice (sys.infResponse x₀ u) k N) =
      sys.obsMatrix N *ᵥ sys.stateTraj x₀ u k +
        sys.respMatrix N *ᵥ flattenTuple (seqSlice u k N) := by
  induction N generalizing k with
  | zero => ext ⟨q, _⟩; exact q.elim0
  | succ N ih =>
    have hw : flattenTuple (seqSlice u k (N + 1)) =
        Sum.elim (u k) (flattenTuple (seqSlice u (k + 1) N)) ∘
          (oneBlockSplitEquiv N m).symm := by
      refine (Equiv.eq_comp_symm (oneBlockSplitEquiv N m) _ _).mpr ?_
      ext (l | ⟨r, l⟩)
      · simp
      · simp [Nat.add_right_comm, Nat.add_assoc]
    have hresp := congrArg
      (fun M ↦ M *ᵥ Sum.elim (u k) (flattenTuple (seqSlice u (k + 1) N)))
      (sys.respMatrix_succ_blocks N)
    ext ⟨i, j⟩
    refine Fin.cases (motive := fun i : Fin (N + 1) ↦
      flattenTuple (seqSlice (sys.infResponse x₀ u) k (N + 1)) (i, j) =
        (sys.obsMatrix (N + 1) *ᵥ sys.stateTraj x₀ u k +
          sys.respMatrix (N + 1) *ᵥ flattenTuple (seqSlice u k (N + 1))) (i, j)) ?_ ?_ i
    · rw [hw]
      have hresp0 : (sys.respMatrix (N + 1) *ᵥ
          (Sum.elim (u k) (flattenTuple (seqSlice u (k + 1) N)) ∘
            (oneBlockSplitEquiv N m).symm)) (0, j) = (sys.D *ᵥ u k) j := by
        simpa [Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec] using
          congrFun hresp (Sum.inl j)
      simp [hresp0]
    · intro q
      rw [hw]
      have hobs1 : (sys.obsMatrix (N + 1) *ᵥ sys.stateTraj x₀ u k) (q.succ, j) =
          (sys.obsMatrix N *ᵥ (sys.A *ᵥ sys.stateTraj x₀ u k)) (q, j) := by
        simp [pow_succ, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]
      have hresp1_raw : (sys.respMatrix (N + 1) *ᵥ
          (Sum.elim (u k) (flattenTuple (seqSlice u (k + 1) N)) ∘
            (oneBlockSplitEquiv N m).symm)) (q.succ, j) =
          ((sys.obsMatrix N * sys.B) *ᵥ u k) (q, j) +
            (sys.respMatrix N *ᵥ flattenTuple (seqSlice u (k + 1) N)) (q, j) := by
        simpa only [Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Function.comp_apply,
          oneBlockSplitEquiv_inr, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
          Pi.add_apply] using congrFun hresp (Sum.inr (q, j))
      have hlhs : flattenTuple (seqSlice (sys.infResponse x₀ u) k (N + 1)) (q.succ, j) =
          flattenTuple (seqSlice (sys.infResponse x₀ u) (k + 1) N) (q, j) := by
        simp [Nat.add_right_comm, Nat.add_assoc]
      have ih_val := congrFun (ih (k + 1)) (q, j)
      simp only [stateTraj_succ, Matrix.mulVec_add, Pi.add_apply] at ih_val ⊢
      rw [hlhs, ih_val, hobs1, hresp1_raw, ← Matrix.mulVec_mulVec, add_assoc]

/-- Shift equivariance `σ^k(γ(x₀, u)) = γ(A^k x₀ + C_k [u]_0^k, σ^k u)`. -/
theorem iterate_seqShift_infResponse (sys : LinearSystem n m p) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) :
    seqShift^[k] (sys.infResponse x₀ u) =
      sys.infResponse (sys.A ^ k *ᵥ x₀ + sys.ctrbMatrix k *ᵥ flattenTuple (seqSlice u 0 k))
        (seqShift^[k] u) := by
  ext j l
  rw [iterate_seqShift_apply, infResponse_apply, infResponse_apply, iterate_seqShift_apply,
    Nat.add_comm j k, sys.stateTraj_add x₀ u k j, sys.stateTraj_eq_pow_add_ctrbMatrix x₀ u k]

/-- One-step shift identity for the zero-state response `σ(γ₀(u)) = γ(B u_0, σ u)`. -/
theorem seqShift_zeroResponse (sys : LinearSystem n m p) (u : ℕ → Fin m → ℝ) :
    seqShift (sys.zeroResponse u) = sys.infResponse (sys.B *ᵥ u 0) (seqShift u) := by
  have h := sys.iterate_seqShift_infResponse 0 u 1
  have h1 : sys.A ^ 1 *ᵥ (0 : Fin n → ℝ) + sys.ctrbMatrix 1 *ᵥ flattenTuple (seqSlice u 0 1) =
      sys.B *ᵥ u 0 := by
    rw [Matrix.mulVec_zero, zero_add, sys.ctrbMatrix_succ_mulVec_seqSlice u 0 0]
    have hz : sys.ctrbMatrix 0 *ᵥ flattenTuple (seqSlice u 0 0) = 0 := by
      ext i; simp [Matrix.mulVec, dotProduct]
    simp [hz]
  rw [zeroResponse_def, ← h1]; exact h

/-! ### Invariant subspaces, Kalman containments, and the Rosenbrock pencil -/

/-- Classical weakly unobservable subspace `V(m) = {x ∈ ℝ^n | ∃ u, γ(x, u) = 0}`. -/
noncomputable def weaklyUnobsSubspace (sys : LinearSystem n m p) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∃ u : ℕ → Fin m → ℝ, sys.infResponse x u = 0}
  zero_mem' := by exact ⟨0, sys.infResponse_zero_zero⟩
  add_mem' := by
    rintro x₁ x₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    exact ⟨u₁ + u₂, by rw [sys.infResponse_add, hu₁, hu₂, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨u, hu⟩
    exact ⟨c • u, by rw [sys.infResponse_smul, hu, smul_zero]⟩

/-- Membership characterization for `weaklyUnobsSubspace`. -/
@[simp, grind =] theorem mem_weaklyUnobsSubspace_iff (sys : LinearSystem n m p) {x : Fin n → ℝ} :
    x ∈ sys.weaklyUnobsSubspace ↔ ∃ u : ℕ → Fin m → ℝ, sys.infResponse x u = 0 := Iff.rfl

private theorem padZeroLeft_rollout (sys : LinearSystem n m p) (u : ℕ → Fin m → ℝ) (k N : ℕ) :
    let u' : ℕ → Fin m → ℝ := fun t ↦ if t < k then 0 else u (t - k)
    sys.respMatrix (k + N) *ᵥ flattenTuple (seqSlice u' 0 (k + N)) =
        (Sum.elim (0 : Fin k × Fin p → ℝ) (sys.respMatrix N *ᵥ flattenTuple (seqSlice u 0 N))) ∘
          (blockSplitEquiv k N p).symm ∧
      sys.ctrbMatrix (k + N) *ᵥ flattenTuple (seqSlice u' 0 (k + N)) =
        sys.ctrbMatrix N *ᵥ flattenTuple (seqSlice u 0 N) := by
  intro u'
  have hw : flattenTuple (seqSlice u' 0 (k + N)) =
      Sum.elim (0 : Fin k × Fin m → ℝ) (flattenTuple (seqSlice u 0 N)) ∘
        (blockSplitEquiv k N m).symm := by
    refine (Equiv.eq_comp_symm (blockSplitEquiv k N m) _ _).mpr ?_
    ext (⟨r₁, l⟩ | ⟨r₂, l⟩)
    · simp [u', r₁.isLt]
    · have hlt : ¬ k + (r₂ : ℕ) < k := by omega
      simp [u', hlt]
  constructor
  · have hresp := congrArg
      (fun M ↦ M *ᵥ Sum.elim (0 : Fin k × Fin m → ℝ) (flattenTuple (seqSlice u 0 N)))
      (sys.respMatrix_add_blocks k N)
    rw [hw]
    refine (Equiv.eq_comp_symm (blockSplitEquiv k N p) _ _).mpr ?_
    ext (q₁ | q₂)
    · simpa [Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec] using
        congrFun hresp (Sum.inl q₁)
    · simpa [Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec] using
        congrFun hresp (Sum.inr q₂)
  · have hctrb := congrArg
      (fun M ↦ M *ᵥ Sum.elim (0 : Fin k × Fin m → ℝ) (flattenTuple (seqSlice u 0 N)))
      (sys.ctrbMatrix_add_blocks k N)
    rw [hw]
    simpa [Matrix.submatrix_mulVec_equiv, Matrix.fromCols_mulVec] using hctrb

/-- Classical strongly reachable subspace
`T(m) = {x ∈ ℝ^n | ∃ u N, Γ_N [u]_0^N = 0 ∧ C_N [u]_0^N = x}`. -/
noncomputable def stronglyReachSubspace (sys : LinearSystem n m p) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∃ (u : ℕ → Fin m → ℝ) (N : ℕ),
    sys.respMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = 0 ∧
      sys.ctrbMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = x}
  zero_mem' := by refine ⟨0, 0, ?_, ?_⟩ <;> { ext q; simp [Matrix.mulVec, dotProduct] }
  add_mem' := by
    rintro x₁ x₂ ⟨u₁, N₁, hresp₁, hctrb₁⟩ ⟨u₂, N₂, hresp₂, hctrb₂⟩
    let M := max N₁ N₂
    let u₁' : ℕ → Fin m → ℝ := fun t ↦ if t < M - N₁ then 0 else u₁ (t - (M - N₁))
    let u₂' : ℕ → Fin m → ℝ := fun t ↦ if t < M - N₂ then 0 else u₂ (t - (M - N₂))
    have hM₁ : M - N₁ + N₁ = M := Nat.sub_add_cancel (Nat.le_max_left N₁ N₂)
    have hM₂ : M - N₂ + N₂ = M := Nat.sub_add_cancel (Nat.le_max_right N₁ N₂)
    obtain ⟨hr₁, hc₁⟩ := sys.padZeroLeft_rollout u₁ (M - N₁) N₁
    obtain ⟨hr₂, hc₂⟩ := sys.padZeroLeft_rollout u₂ (M - N₂) N₂
    have hr₁' : sys.respMatrix M *ᵥ flattenTuple (seqSlice u₁' 0 M) = 0 := by
      rw [← hM₁, hr₁, hresp₁]; ext q; simp only [Function.comp_apply, Pi.zero_apply]
      rcases (blockSplitEquiv (M - N₁) N₁ p).symm q with _ | _ <;> rfl
    have hc₁' : sys.ctrbMatrix M *ᵥ flattenTuple (seqSlice u₁' 0 M) = x₁ := by
      rw [← hM₁]; exact hc₁.trans hctrb₁
    have hr₂' : sys.respMatrix M *ᵥ flattenTuple (seqSlice u₂' 0 M) = 0 := by
      rw [← hM₂, hr₂, hresp₂]; ext q; simp only [Function.comp_apply, Pi.zero_apply]
      rcases (blockSplitEquiv (M - N₂) N₂ p).symm q with _ | _ <;> rfl
    have hc₂' : sys.ctrbMatrix M *ᵥ flattenTuple (seqSlice u₂' 0 M) = x₂ := by
      rw [← hM₂]; exact hc₂.trans hctrb₂
    refine ⟨u₁' + u₂', M, ?_, ?_⟩
    · rw [seqSlice_add, flattenTuple_add, Matrix.mulVec_add, hr₁', hr₂', add_zero]
    · rw [seqSlice_add, flattenTuple_add, Matrix.mulVec_add, hc₁', hc₂']
  smul_mem' := by
    rintro c x ⟨u, N, hresp, hctrb⟩
    refine ⟨c • u, N, ?_, ?_⟩
    · rw [seqSlice_smul, flattenTuple_smul, Matrix.mulVec_smul, hresp, smul_zero]
    · rw [seqSlice_smul, flattenTuple_smul, Matrix.mulVec_smul, hctrb]

/-- Membership characterization for `stronglyReachSubspace`. -/
@[simp, grind =] theorem mem_stronglyReachSubspace_iff (sys : LinearSystem n m p) {x : Fin n → ℝ} :
    x ∈ sys.stronglyReachSubspace ↔
      ∃ (u : ℕ → Fin m → ℝ) (N : ℕ),
        sys.respMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = 0 ∧
          sys.ctrbMatrix N *ᵥ flattenTuple (seqSlice u 0 N) = x := Iff.rfl

private theorem matrix_pow_eq_sum_fin (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∃ c : Fin n → ℝ, A ^ k = ∑ i : Fin n, c i • A ^ (i : ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by ext i; exact i.elim0⟩
  · refine ⟨fun i ↦ (Polynomial.X ^ k %ₘ A.charpoly).coeff i, ?_⟩
    have hdeg_char : A.charpoly.natDegree = n := by simp
    have hlt_nat : (Polynomial.X ^ k %ₘ A.charpoly).natDegree < n := by
      by_cases h0 : Polynomial.X ^ k %ₘ A.charpoly = 0
      · rw [h0, Polynomial.natDegree_zero]; exact hn
      · have hlt := Polynomial.natDegree_lt_natDegree h0
          (Polynomial.degree_modByMonic_lt _ A.charpoly_monic)
        omega
    have hp := Polynomial.as_sum_range' (Polynomial.X ^ k %ₘ A.charpoly) n hlt_nat
    conv_lhs => rw [Matrix.pow_eq_aeval_mod_charpoly A k, hp]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- The unobservable subspace `ker O_n` is contained in `weaklyUnobsSubspace`. -/
theorem ker_obsMatrix_le_weaklyUnobsSubspace (sys : LinearSystem n m p) :
    LinearMap.ker (sys.obsMatrix n).mulVecLin ≤ sys.weaklyUnobsSubspace := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  have hx_lt : ∀ i : Fin n, (sys.C * sys.A ^ (i : ℕ)) *ᵥ x = 0 := fun i ↦ by
    ext j; simpa using congrFun hx (i, j)
  refine ⟨0, ?_⟩; ext k j
  have htraj : sys.stateTraj x 0 k = sys.A ^ k *ᵥ x := by
    rw [sys.stateTraj_eq_pow_add_ctrbMatrix]; simp
  obtain ⟨c, hc⟩ := matrix_pow_eq_sum_fin sys.A k
  have hCAk : (sys.C * sys.A ^ k) *ᵥ x = 0 := by
    rw [hc, Matrix.mul_sum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mulVec, hx_lt i, smul_zero]
  simpa [infResponse_apply, htraj, Matrix.mulVec_mulVec] using congrFun hCAk j

/-- Any finite-horizon reachable subspace `range C_N` is contained in `range C_n`. -/
theorem range_ctrbMatrix_le_range_ctrbMatrix_dim (sys : LinearSystem n m p) (N : ℕ) :
    LinearMap.range (sys.ctrbMatrix N).mulVecLin ≤
      LinearMap.range (sys.ctrbMatrix n).mulVecLin := by
  rintro y ⟨w, rfl⟩
  simp only [Matrix.mulVecLin_apply, sys.ctrbMatrix_mulVec_eq_sum N w]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  obtain ⟨c, hc⟩ := matrix_pow_eq_sum_fin sys.A (N - 1 - (r : ℕ))
  rw [hc, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Matrix.smul_mulVec]; refine Submodule.smul_mem _ (c i) ?_
  let q : Fin n := ⟨n - 1 - (i : ℕ), by omega⟩
  have hq : n - 1 - (q : ℕ) = (i : ℕ) := by dsimp [q]; omega
  refine ⟨fun s ↦ if s.1 = q then w (r, s.2) else 0, ?_⟩
  simp only [Matrix.mulVecLin_apply, sys.ctrbMatrix_mulVec_eq_sum n]
  rw [Finset.sum_eq_single q]
  · simp [hq]
  · intro q' _ hq'
    have hz : (fun l : Fin m ↦ if q' = q then w (r, l) else 0) = 0 := by ext l; simp [hq']
    simp [hz]
  · intro hmem; exact absurd (Finset.mem_univ q) hmem

/-- The strongly reachable subspace `T(m)` is contained in the Kalman reachable subspace
`range C_n`. -/
theorem stronglyReachSubspace_le_range_ctrbMatrix (sys : LinearSystem n m p) :
    sys.stronglyReachSubspace ≤ LinearMap.range (sys.ctrbMatrix n).mulVecLin := by
  rintro x ⟨u, N, _, rfl⟩
  exact sys.range_ctrbMatrix_le_range_ctrbMatrix_dim N ⟨flattenTuple (seqSlice u 0 N), rfl⟩

/-- Rosenbrock system matrix pencil `R(z) = [[A - z I, B], [C, D]]` over `ℂ`. -/
noncomputable def rosenbrockMatrix (sys : LinearSystem n m p) (z : ℂ) :
    Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin m) ℂ :=
  Matrix.fromBlocks (sys.A.map Complex.ofReal - z • 1) (sys.B.map Complex.ofReal)
    (sys.C.map Complex.ofReal) (sys.D.map Complex.ofReal)

/-- Unfolding equation for `rosenbrockMatrix`. -/
theorem rosenbrockMatrix_def (sys : LinearSystem n m p) (z : ℂ) :
    sys.rosenbrockMatrix z =
      Matrix.fromBlocks (sys.A.map Complex.ofReal - z • 1) (sys.B.map Complex.ofReal)
        (sys.C.map Complex.ofReal) (sys.D.map Complex.ofReal) := rfl
/-- Top-left block of `rosenbrockMatrix`. -/
@[simp] theorem rosenbrockMatrix_inl_inl (sys : LinearSystem n m p) (z : ℂ) (i j : Fin n) :
    sys.rosenbrockMatrix z (Sum.inl i) (Sum.inl j) =
      (sys.A.map Complex.ofReal - z • (1 : Matrix (Fin n) (Fin n) ℂ)) i j := rfl
/-- Top-right block of `rosenbrockMatrix`. -/
@[simp] theorem rosenbrockMatrix_inl_inr (sys : LinearSystem n m p) (z : ℂ) (i : Fin n)
    (j : Fin m) : sys.rosenbrockMatrix z (Sum.inl i) (Sum.inr j) = Complex.ofReal (sys.B i j) := rfl
/-- Bottom-left block of `rosenbrockMatrix`. -/
@[simp] theorem rosenbrockMatrix_inr_inl (sys : LinearSystem n m p) (z : ℂ) (i : Fin p)
    (j : Fin n) : sys.rosenbrockMatrix z (Sum.inr i) (Sum.inl j) = Complex.ofReal (sys.C i j) := rfl
/-- Bottom-right block of `rosenbrockMatrix`. -/
@[simp] theorem rosenbrockMatrix_inr_inr (sys : LinearSystem n m p) (z : ℂ) (i : Fin p)
    (j : Fin m) : sys.rosenbrockMatrix z (Sum.inr i) (Sum.inr j) = Complex.ofReal (sys.D i j) := rfl

/-- Block-vector action of `rosenbrockMatrix z` on `Sum.elim x u`. -/
@[simp] theorem rosenbrockMatrix_mulVec (sys : LinearSystem n m p) (z : ℂ)
    (x : Fin n → ℂ) (u : Fin m → ℂ) :
    sys.rosenbrockMatrix z *ᵥ Sum.elim x u =
      Sum.elim ((sys.A.map Complex.ofReal - z • 1) *ᵥ x + sys.B.map Complex.ofReal *ᵥ u)
        (sys.C.map Complex.ofReal *ᵥ x + sys.D.map Complex.ofReal *ᵥ u) := by
  simp [rosenbrockMatrix_def, Matrix.fromBlocks_mulVec]

/-! ### Left invertibility, input-set invertibility, and sparse invertibility -/

/-- Classical left invertibility of `sys`: injectivity of the zero-state response `γ₀`. -/
def IsLeftInvertible (sys : LinearSystem n m p) : Prop :=
  ∀ u u' : ℕ → Fin m → ℝ, sys.zeroResponse u = sys.zeroResponse u' → u = u'

/-- Unfolding equation for `IsLeftInvertible`. -/
theorem isLeftInvertible_def (sys : LinearSystem n m p) :
    sys.IsLeftInvertible =
      (∀ u u' : ℕ → Fin m → ℝ, sys.zeroResponse u = sys.zeroResponse u' → u = u') := rfl

/-- By linearity, `IsLeftInvertible` is equivalent to triviality of the kernel of `γ₀`. -/
theorem isLeftInvertible_iff_eq_zero (sys : LinearSystem n m p) :
    sys.IsLeftInvertible ↔ ∀ u : ℕ → Fin m → ℝ, sys.zeroResponse u = 0 → u = 0 := by
  constructor
  · intro h u hu; exact h u 0 (hu.trans sys.zeroResponse_zero.symm)
  · intro h u u' huu'
    have hsub : sys.zeroResponse (u - u') = 0 := by rw [sys.zeroResponse_sub, huu', sub_self]
    exact sub_eq_zero.mp (h (u - u') hsub)

/-- Left `U`-invertibility of `sys`: injectivity of `γ₀` restricted to an input set `U`. -/
def IsLeftSetInvertible (sys : LinearSystem n m p) (U : Set (ℕ → Fin m → ℝ)) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U, sys.zeroResponse u = sys.zeroResponse u' → u = u'

/-- Unfolding equation for `IsLeftSetInvertible`. -/
theorem isLeftSetInvertible_def (sys : LinearSystem n m p) (U : Set (ℕ → Fin m → ℝ)) :
    sys.IsLeftSetInvertible U =
      (∀ u ∈ U, ∀ u' ∈ U, sys.zeroResponse u = sys.zeroResponse u' → u = u') := rfl
/-- Logical equivalence form of `IsLeftSetInvertible`. -/
theorem isLeftSetInvertible_iff (sys : LinearSystem n m p) (U : Set (ℕ → Fin m → ℝ)) :
    sys.IsLeftSetInvertible U ↔
      ∀ u ∈ U, ∀ u' ∈ U, sys.zeroResponse u = sys.zeroResponse u' → u = u' := Iff.rfl

/-- Antitonicity of `IsLeftSetInvertible` with respect to the input class `U`. -/
theorem isLeftSetInvertible_anti (sys : LinearSystem n m p)
    {U₁ U₂ : Set (ℕ → Fin m → ℝ)} (hU : U₁ ⊆ U₂) (h : sys.IsLeftSetInvertible U₂) :
    sys.IsLeftSetInvertible U₁ :=
  fun u hu u' hu' hresp ↦ h u (hU hu) u' (hU hu') hresp

end LinearSystem

/-- The set `{u : ℕ → ℝ^m | ∀ k, u_k ∈ ⟨Δ_s⟩}` of pointwise `s`-sparse input sequences. -/
noncomputable def sparseInputSeqs (m s : ℕ) : Set (ℕ → Fin m → ℝ) :=
  {u | ∀ k, u k ∈ sparseVectors m s}

/-- Unfolding equation for `sparseInputSeqs`. -/
theorem sparseInputSeqs_def (m s : ℕ) :
    sparseInputSeqs m s = {u | ∀ k, u k ∈ sparseVectors m s} := rfl
/-- Membership characterization for `sparseInputSeqs`. -/
@[simp, grind =] theorem mem_sparseInputSeqs_iff {m s : ℕ} {u : ℕ → Fin m → ℝ} :
    u ∈ sparseInputSeqs m s ↔ ∀ k, u k ∈ sparseVectors m s := Iff.rfl
/-- `sparseInputSeqs m s` is invariant under iterated `seqShift`. -/
theorem iterate_seqShift_mem_sparseInputSeqs {m s : ℕ} (r : ℕ) {u : ℕ → Fin m → ℝ}
    (hu : u ∈ sparseInputSeqs m s) : seqShift^[r] u ∈ sparseInputSeqs m s := by
  intro k; rw [iterate_seqShift_apply]; exact hu (k + r)
/-- Monotonicity of `sparseInputSeqs` in `s`. -/
theorem sparseInputSeqs_mono {m s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    sparseInputSeqs m s₁ ⊆ sparseInputSeqs m s₂ := fun _ hu k ↦ sparseVectors_mono hs (hu k)
/-- When `m ≤ s`, every input sequence is pointwise `s`-sparse. -/
theorem sparseInputSeqs_of_le {m s : ℕ} (hms : m ≤ s) : sparseInputSeqs m s = Set.univ := by
  ext u; simp [sparseVectors_of_le hms]

/-- Differences of pointwise `s`-sparse sequences are pointwise `2s`-sparse. -/
theorem sub_mem_sparseInputSeqs_two_mul {m s : ℕ} {u u' : ℕ → Fin m → ℝ}
    (hu : u ∈ sparseInputSeqs m s) (hu' : u' ∈ sparseInputSeqs m s) :
    u - u' ∈ sparseInputSeqs m (2 * s) :=
  fun k ↦ sub_mem_sparseVectors_two_mul (hu k) (hu' k)

/-- Exact sequence difference decomposition: `w ∈ sparseInputSeqs m (2 * s)` iff `w = u - u'` for
`u, u' ∈ sparseInputSeqs m s`. -/
theorem mem_sparseInputSeqs_two_mul_iff_exists_sub {m s : ℕ} {w : ℕ → Fin m → ℝ} :
    w ∈ sparseInputSeqs m (2 * s) ↔
      ∃ u ∈ sparseInputSeqs m s, ∃ u' ∈ sparseInputSeqs m s, w = u - u' := by
  constructor
  · intro hw
    have hsplit : ∀ k, ∃ v ∈ sparseVectors m s, ∃ v' ∈ sparseVectors m s, w k = v - v' :=
      fun k ↦ mem_sparseVectors_two_mul_iff_exists_sub.mp (hw k)
    choose u hu hrest using hsplit
    choose u' hu' hsub using hrest
    refine ⟨u, hu, u', hu', ?_⟩; ext k j; exact congrFun (hsub k) j
  · rintro ⟨u, hu, u', hu', rfl⟩; exact sub_mem_sparseInputSeqs_two_mul hu hu'

namespace LinearSystem

variable {n m p : ℕ}

/-- Left `s`-sparse invertibility of `sys`: injectivity of `γ₀` on `sparseInputSeqs m s`. -/
def IsLeftSparseInvertible (sys : LinearSystem n m p) (s : ℕ) : Prop :=
  sys.IsLeftSetInvertible (sparseInputSeqs m s)

/-- Unfolding equation for `IsLeftSparseInvertible`. -/
theorem isLeftSparseInvertible_def (sys : LinearSystem n m p) (s : ℕ) :
    sys.IsLeftSparseInvertible s = sys.IsLeftSetInvertible (sparseInputSeqs m s) := rfl
/-- Explicit quantifier characterization of `IsLeftSparseInvertible`. -/
theorem isLeftSparseInvertible_iff (sys : LinearSystem n m p) (s : ℕ) :
    sys.IsLeftSparseInvertible s ↔
      ∀ u ∈ sparseInputSeqs m s, ∀ u' ∈ sparseInputSeqs m s,
        sys.zeroResponse u = sys.zeroResponse u' → u = u' := Iff.rfl

/-- Left `s`-sparse invertibility is equivalent to `γ₀(w) = 0 → w = 0` for all pointwise
`2s`-sparse sequences `w`. -/
theorem isLeftSparseInvertible_iff_zeroResponse_eq_zero (sys : LinearSystem n m p) (s : ℕ) :
    sys.IsLeftSparseInvertible s ↔
      ∀ w ∈ sparseInputSeqs m (2 * s), sys.zeroResponse w = 0 → w = 0 := by
  rw [isLeftSparseInvertible_iff]
  constructor
  · intro h w hw hw0
    obtain ⟨u, hu, u', hu', rfl⟩ := mem_sparseInputSeqs_two_mul_iff_exists_sub.mp hw
    have heq : sys.zeroResponse u = sys.zeroResponse u' := by
      rw [sys.zeroResponse_sub, sub_eq_zero] at hw0; exact hw0
    rw [h u hu u' hu' heq, sub_self]
  · intro h u hu u' hu' heq
    have hw0 : sys.zeroResponse (u - u') = 0 := by rw [sys.zeroResponse_sub, heq, sub_self]
    exact sub_eq_zero.mp (h (u - u') (sub_mem_sparseInputSeqs_two_mul hu hu') hw0)

/-- Antitonicity of `IsLeftSparseInvertible` in the sparsity level `s`. -/
theorem isLeftSparseInvertible_anti (sys : LinearSystem n m p) {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) (h : sys.IsLeftSparseInvertible s₂) :
    sys.IsLeftSparseInvertible s₁ :=
  sys.isLeftSetInvertible_anti (sparseInputSeqs_mono hs) h

/-- When `m ≤ s`, left `s`-sparse invertibility coincides with classical left invertibility. -/
theorem isLeftSparseInvertible_of_le_iff_isLeftInvertible (sys : LinearSystem n m p)
    {s : ℕ} (hms : m ≤ s) :
    sys.IsLeftSparseInvertible s ↔ sys.IsLeftInvertible := by
  simp [IsLeftSparseInvertible, IsLeftSetInvertible, IsLeftInvertible, sparseInputSeqs_of_le hms]

end LinearSystem

end Papers.arxiv_2403_20294
