module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov and U. A. Rozikov,
   "A many-loci system with evolution characterized by uncountable linear operators",
   arXiv:2409.19687 (v1), https://arxiv.org/abs/2409.19687v1. Copyright (c) 2024 B. A. Omirov
   and U. A. Rozikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Papers.arxiv_2409_19687.ManyLociOperator

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Invariant Fibers, Fiber Linearization, and the Fiber Matrix `B_c`

This module formalizes the core Section 2 fiber decomposition, linearization, and spectral lemmas
of B. A. Omirov and U. A. Rozikov, *A many-loci system with evolution characterized by uncountable
linear operators* (`arXiv:2409.19687v1`).

On each invariant fiber `fiberSimplex c` where `x (oddIdx i) + x (evenIdx i) = c i`, the operator
`manyLociOp A` restricts to the global linear map `fiberLinearMap A c`, and under interleaving
`interleaveVec c` with `oddBox c`, trajectories are conjugated to matrix powers
`(fiberMatrix A c ^ n) *ᵥ u`. Moreover, `c` is a fixed vector of `fiberMatrix A c`, yielding
eigenvalue `1` whenever `c` lies in the standard simplex.

## Main declarations

* Invariant fibers and odd-coordinate box:
  `locusSum`, `fiberSimplex`, `iUnion_fiberSimplex_eq_stdSimplex`,
  `mapsTo_manyLociOp_fiberSimplex`, `isCompact_fiberSimplex`, `oddBox`, `interleaveVec`,
  `interleaveFiberEquiv`.
* Fiber linearization and the fiber matrix `B_c`:
  `fiberLinearMap`, `manyLociOp_eq_fiberLinearMap_of_locusSum_eq`,
  `eqOn_manyLociOp_fiberLinearMap`, `fiberMatrix`, `fiberMatrix_mulVec_self`,
  `hasEigenvalue_one_fiberMatrix`, `one_mem_spectrum_fiberMatrix`,
  `mapsTo_mulVec_fiberMatrix_oddBox`, `manyLociOp_interleaveVec`,
  `iterate_manyLociOp_interleaveVec`, `oddProj_iterate_manyLociOp_of_locusSum_eq`.

## Source correspondence

* Section 2, zero-parameter observations and fiber decomposition `\label{ss}` (lines 423–442):
  `locusSum`, `fiberSimplex`, `mapsTo_manyLociOp_fiberSimplex`,
  `iUnion_fiberSimplex_eq_stdSimplex`.
* Section 2, Lemma `\label{lem2}` and equation `\label{chiz}` (lines 444–452):
  `manyLociOp_oddIdx_of_locusSum_eq`, `manyLociOp_evenIdx_of_locusSum_eq`, `fiberLinearMap`,
  `manyLociOp_eq_fiberLinearMap_of_locusSum_eq`, `eqOn_manyLociOp_fiberLinearMap`.
* Section 2, fiber matrix `\label{b}`, odd-coordinate box `J_c`, and trajectory equations
  `\label{lmn}`, `\label{lme}` (lines 456–479):
  `oddBox`, `interleaveVec`, `interleaveFiberEquiv`, `fiberMatrix`,
  `mapsTo_mulVec_fiberMatrix_oddBox`, `manyLociOp_interleaveVec`,
  `iterate_manyLociOp_interleaveVec`, `oddProj_iterate_manyLociOp_of_locusSum_eq`.
* Section 2, Lemma `\label{Bi}` (lines 481–486):
  `fiberMatrix_mulVec_self`, `hasEigenvalue_one_fiberMatrix`, `one_mem_spectrum_fiberMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19687

open Convexity Matrix Finset
open scoped Topology

/-! ### 4. Invariant Fibers, Linearization, and Fiber Matrices -/

section FiberAndBox

private lemma half_oddIdx {m : ℕ} (i : Fin m) :
    (⟨(oddIdx i).val / 2, by omega⟩ : Fin m) = i :=
  Fin.ext (by simp only [oddIdx_val]; omega)

private lemma half_evenIdx {m : ℕ} (i : Fin m) :
    (⟨(evenIdx i).val / 2, by omega⟩ : Fin m) = i :=
  Fin.ext (by simp only [evenIdx_val]; omega)

/-- The locus-sum map `x ↦ (i ↦ x (oddIdx i) + x (evenIdx i))` projecting `Fin (2 * m) → ℝ` onto
locus marginals `Fin m → ℝ`. -/
def locusSum {m : ℕ} (x : Fin (2 * m) → ℝ) : Fin m → ℝ := fun i ↦ x (oddIdx i) + x (evenIdx i)

theorem locusSum_def {m : ℕ} (x : Fin (2 * m) → ℝ) :
    locusSum x = fun i ↦ x (oddIdx i) + x (evenIdx i) := rfl

@[simp, grind =] theorem locusSum_apply {m : ℕ} (x : Fin (2 * m) → ℝ) (i : Fin m) :
    locusSum x i = x (oddIdx i) + x (evenIdx i) := rfl

@[fun_prop] theorem continuous_locusSum {m : ℕ} : Continuous (locusSum (m := m)) :=
  continuous_pi fun i ↦ (continuous_apply (oddIdx i)).add (continuous_apply (evenIdx i))

/-- Summing `locusSum x` recovers total coordinate mass `∑ k, x k`. -/
theorem sum_locusSum {m : ℕ} (x : Fin (2 * m) → ℝ) :
    ∑ i : Fin m, locusSum x i = ∑ k : Fin (2 * m), x k := (sum_fin_two_mul x).symm

/-- `manyLociOp A` preserves every locus-pair sum `locusSum x`. -/
@[simp] theorem locusSum_manyLociOp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin (2 * m) → ℝ) :
    locusSum (manyLociOp A x) = locusSum x := by
  ext i; simp only [locusSum_apply, manyLociOp_oddIdx, manyLociOp_evenIdx]; ring

/-- Every iterate `(manyLociOp A)^[n]` preserves `locusSum x`. -/
@[simp] theorem locusSum_iterate_manyLociOp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (n : ℕ)
    (x : Fin (2 * m) → ℝ) : locusSum (((manyLociOp A)^[n]) x) = locusSum x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', locusSum_manyLociOp, ih]

/-- If `x` lies in the standard simplex on `Fin (2 * m)`, then `locusSum x` lies in the standard
simplex on `Fin m`. -/
theorem locusSum_mem_stdSimplex {m : ℕ} {x : Fin (2 * m) → ℝ}
    (hx : x ∈ Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) :
    locusSum x ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights := by
  obtain ⟨hx0, hx1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun i ↦ add_nonneg (hx0 (oddIdx i)) (hx0 (evenIdx i)), (sum_locusSum x).trans hx1⟩

/-- The invariant fiber `I_c` inside the standard simplex on `Fin (2 * m)` consisting of vectors
with locus-pair sums `locusSum x = c`. -/
def fiberSimplex {m : ℕ} (c : Fin m → ℝ) : Set (Fin (2 * m) → ℝ) :=
  {x ∈ Set.range (fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) | locusSum x = c}

theorem fiberSimplex_def {m : ℕ} (c : Fin m → ℝ) :
    fiberSimplex c =
      {x ∈ Set.range (fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) | locusSum x = c} := rfl

@[simp, grind =] theorem mem_fiberSimplex_iff {m : ℕ} {c : Fin m → ℝ} {x : Fin (2 * m) → ℝ} :
    x ∈ fiberSimplex c ↔
      x ∈ Set.range (fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights) ∧ locusSum x = c := Iff.rfl

/-- Every fiber `fiberSimplex c` is a subset of the standard simplex on `Fin (2 * m)`. -/
theorem fiberSimplex_subset_stdSimplex {m : ℕ} (c : Fin m → ℝ) :
    fiberSimplex c ⊆ Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights := fun _ hx ↦ hx.1

/-- The standard simplex on `Fin (2 * m)` is the union of the fibers `fiberSimplex c` over `c` in
the standard simplex on `Fin m`. -/
theorem iUnion_fiberSimplex_eq_stdSimplex (m : ℕ) :
    (⋃ c ∈ Set.range (fun s : StdSimplex ℝ (Fin m) => ⇑s.weights), fiberSimplex c) =
      Set.range fun s : StdSimplex ℝ (Fin (2 * m)) => ⇑s.weights := by
  ext x; simp only [Set.mem_iUnion, mem_fiberSimplex_iff]
  exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨locusSum x, locusSum_mem_stdSimplex hx, hx, rfl⟩⟩

/-- When all entries of `A` lie in `[0, 1]`, `manyLociOp A` maps every fiber `fiberSimplex c` into
itself. -/
theorem mapsTo_manyLociOp_fiberSimplex {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (c : Fin m → ℝ) :
    Set.MapsTo (manyLociOp A) (fiberSimplex c) (fiberSimplex c) :=
  fun _ hx ↦ ⟨mapsTo_manyLociOp_stdSimplex hA hx.1, by simp [hx.2]⟩

/-- When all entries of `A` lie in `[0, 1]`, every iterate `(manyLociOp A)^[n]` maps every fiber
`fiberSimplex c` into itself. -/
theorem mapsTo_iterate_manyLociOp_fiberSimplex {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) (c : Fin m → ℝ) (n : ℕ) :
    Set.MapsTo ((manyLociOp A)^[n]) (fiberSimplex c) (fiberSimplex c) :=
  (mapsTo_manyLociOp_fiberSimplex hA c).iterate n

/-- Each fiber `fiberSimplex c` is closed in `Fin (2 * m) → ℝ`. -/
theorem isClosed_fiberSimplex {m : ℕ} (c : Fin m → ℝ) : IsClosed (fiberSimplex c) :=
  (StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin (2 * m))).isClosed_range.inter
    (isClosed_eq continuous_locusSum continuous_const)

/-- Each fiber `fiberSimplex c` is compact in `Fin (2 * m) → ℝ`. -/
theorem isCompact_fiberSimplex {m : ℕ} (c : Fin m → ℝ) : IsCompact (fiberSimplex c) :=
  (isCompact_range
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (2 * m))).continuous).inter_right
    (isClosed_eq continuous_locusSum continuous_const)

/-- The odd-coordinate box `J_c` associated with a marginal vector `c : Fin m → ℝ`. -/
def oddBox {m : ℕ} (c : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ i, 0 ≤ u i ∧ u i ≤ c i) ∧ ∑ j, u j ≤ 1}

theorem oddBox_def {m : ℕ} (c : Fin m → ℝ) :
    oddBox c = {u | (∀ i, 0 ≤ u i ∧ u i ≤ c i) ∧ ∑ j, u j ≤ 1} := rfl

@[simp, grind =] theorem mem_oddBox_iff {m : ℕ} {c u : Fin m → ℝ} :
    u ∈ oddBox c ↔ (∀ i, 0 ≤ u i ∧ u i ≤ c i) ∧ ∑ j, u j ≤ 1 := Iff.rfl

/-- For `c` in the standard simplex, the sum bound `∑ j, u j ≤ 1` in `oddBox c` is automatic from
`0 ≤ u i ≤ c i`. -/
theorem mem_oddBox_iff_forall_of_mem_stdSimplex {m : ℕ} {c u : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    u ∈ oddBox c ↔ ∀ i, 0 ≤ u i ∧ u i ≤ c i := by
  obtain ⟨_, hc1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  calc ∑ j : Fin m, u j ≤ ∑ j : Fin m, c j := sum_le_sum fun j _ ↦ (h j).2
    _ = 1 := hc1

/-- The zero vector belongs to `oddBox c` whenever `c` is coordinatewise nonnegative. -/
theorem zero_mem_oddBox {m : ℕ} {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (0 : Fin m → ℝ) ∈ oddBox c := ⟨fun i ↦ ⟨le_rfl, hc i⟩, by simp⟩

/-- A point `c` of the standard simplex belongs to its own box `oddBox c`. -/
theorem self_mem_oddBox_of_mem_stdSimplex {m : ℕ} {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) : c ∈ oddBox c := by
  obtain ⟨hc0, hc1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  exact ⟨fun i ↦ ⟨hc0 i, le_rfl⟩, hc1.le⟩

/-- Interleave `u` into the odd slots and `c - u` into the even slots of `Fin (2 * m) → ℝ`. -/
def interleaveVec {m : ℕ} (c u : Fin m → ℝ) : Fin (2 * m) → ℝ :=
  fun k ↦ let i : Fin m := ⟨k.val / 2, by omega⟩; if k.val % 2 = 0 then u i else c i - u i

theorem interleaveVec_def {m : ℕ} (c u : Fin m → ℝ) :
    interleaveVec c u = fun k ↦
      let i : Fin m := ⟨k.val / 2, by omega⟩; if k.val % 2 = 0 then u i else c i - u i := rfl

@[simp, grind =]
theorem interleaveVec_oddIdx {m : ℕ} (c u : Fin m → ℝ) (i : Fin m) :
    interleaveVec c u (oddIdx i) = u i := by
  have hmod : (oddIdx i).val % 2 = 0 := by simp only [oddIdx_val]; omega
  rw [interleaveVec_def]; dsimp only; simp only [hmod, ↓reduceIte, half_oddIdx]

@[simp, grind =]
theorem interleaveVec_evenIdx {m : ℕ} (c u : Fin m → ℝ) (i : Fin m) :
    interleaveVec c u (evenIdx i) = c i - u i := by
  have hmod : ¬ (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
  rw [interleaveVec_def]; dsimp only; simp only [hmod, ↓reduceIte, half_evenIdx]

@[simp] theorem oddProj_interleaveVec {m : ℕ} (c u : Fin m → ℝ) :
    oddProj (interleaveVec c u) = u := by ext i; simp

@[simp] theorem locusSum_interleaveVec {m : ℕ} (c u : Fin m → ℝ) :
    locusSum (interleaveVec c u) = c := by ext i; simp

/-- Any vector `x` with `locusSum x = c` is recovered by interleaving `c` with `oddProj x`. -/
theorem interleaveVec_oddProj {m : ℕ} {c : Fin m → ℝ} {x : Fin (2 * m) → ℝ}
    (hx : locusSum x = c) : interleaveVec c (oddProj x) = x := by
  refine ext_oddIdx_evenIdx (fun i ↦ by simp) (fun i ↦ ?_)
  have hxi : x (oddIdx i) + x (evenIdx i) = c i := congrFun hx i
  simp only [interleaveVec_evenIdx, oddProj_apply]; linarith

/-- For fixed `c`, `interleaveVec c` is injective. -/
theorem interleaveVec_injective {m : ℕ} (c : Fin m → ℝ) :
    Function.Injective (interleaveVec c) := fun u v huv ↦ by
  have := congrArg oddProj huv; simpa using this

/-- For `c` in the standard simplex, `interleaveVec c u ∈ fiberSimplex c` iff `u ∈ oddBox c`. -/
theorem interleaveVec_mem_fiberSimplex_iff {m : ℕ} {c u : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    interleaveVec c u ∈ fiberSimplex c ↔ u ∈ oddBox c := by
  obtain ⟨_, hc1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  rw [mem_fiberSimplex_iff, StdSimplex.mem_range_toFun_comp_weights_iff,
    mem_oddBox_iff_forall_of_mem_stdSimplex hc]
  constructor
  · rintro ⟨⟨hnn, -⟩, -⟩ i
    have hodd := hnn (oddIdx i)
    have heven := hnn (evenIdx i)
    simp only [interleaveVec_oddIdx] at hodd; simp only [interleaveVec_evenIdx] at heven
    exact ⟨hodd, sub_nonneg.mp heven⟩
  · intro hu
    refine ⟨⟨fun k ↦ ?_, ?_⟩, locusSum_interleaveVec c u⟩
    · rcases exists_eq_oddIdx_or_evenIdx k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [(hu i).1, (hu i).2]
    · rw [← sum_locusSum, locusSum_interleaveVec, hc1]

/-- Projecting a point of `fiberSimplex c` onto its odd coordinates lands in `oddBox c`. -/
theorem oddProj_mem_oddBox_of_mem_fiberSimplex {m : ℕ} {c : Fin m → ℝ} {x : Fin (2 * m) → ℝ}
    (hx : x ∈ fiberSimplex c) : oddProj x ∈ oddBox c := by
  obtain ⟨hxS, hxc⟩ := mem_fiberSimplex_iff.mp hx
  obtain ⟨hx0, hx1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hxS
  rw [mem_oddBox_iff]
  refine ⟨fun i ↦ ⟨hx0 (oddIdx i), ?_⟩, ?_⟩
  · have hxi : x (oddIdx i) + x (evenIdx i) = c i := congrFun hxc i
    rw [oddProj_apply]; linarith [hx0 (evenIdx i)]
  · calc ∑ j : Fin m, x (oddIdx j) ≤ ∑ j : Fin m, (x (oddIdx j) + x (evenIdx j)) :=
        sum_le_sum fun j _ ↦ le_add_of_nonneg_right (hx0 (evenIdx j))
      _ = 1 := by rw [← sum_fin_two_mul, hx1]

/-- Canonical bijection `oddBox c ≃ fiberSimplex c` for any `c` in the standard simplex. -/
noncomputable def interleaveFiberEquiv {m : ℕ} {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    oddBox c ≃ fiberSimplex c where
  toFun u := ⟨interleaveVec c u.1, (interleaveVec_mem_fiberSimplex_iff hc).mpr u.2⟩
  invFun x := ⟨oddProj x.1, oddProj_mem_oddBox_of_mem_fiberSimplex x.2⟩
  left_inv u := Subtype.ext (oddProj_interleaveVec c u.1)
  right_inv x := Subtype.ext (interleaveVec_oddProj x.2.2)

@[simp] theorem interleaveFiberEquiv_apply {m : ℕ} {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) (u : oddBox c) :
    (interleaveFiberEquiv hc u : Fin (2 * m) → ℝ) = interleaveVec c u.1 := rfl

@[simp] theorem interleaveFiberEquiv_symm_apply {m : ℕ} {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) (x : fiberSimplex c) :
    ((interleaveFiberEquiv hc).symm x : Fin m → ℝ) = oddProj x.1 := rfl

end FiberAndBox

/-! ### 5. Fiber Linearization and the Matrix `B_c` -/

section LinearizationAndMatrix

/-- Linearization of `manyLociOp A` on the odd coordinates along any vector with `locusSum x = c`.
-/
theorem manyLociOp_oddIdx_of_locusSum_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : Fin m → ℝ}
    {x : Fin (2 * m) → ℝ} (hx : locusSum x = c) (i : Fin m) :
    manyLociOp A x (oddIdx i) =
      (1 - ∑ j ∈ univ.erase i, A i j * c j) * x (oddIdx i) +
        c i * ∑ j ∈ univ.erase i, A i j * x (oddIdx j) := by
  rw [manyLociOp_oddIdx_eq_erase]
  have hterm (j : Fin m) :
      A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) =
        c i * (A i j * x (oddIdx j)) - A i j * c j * x (oddIdx i) := by
    have hxi : x (evenIdx i) = c i - x (oddIdx i) := by
      have hi := congrFun hx i; simp only [locusSum_apply] at hi; linarith
    have hxj : x (evenIdx j) = c j - x (oddIdx j) := by
      have hj := congrFun hx j; simp only [locusSum_apply] at hj; linarith
    rw [hxi, hxj]; ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum, ← sum_mul]; ring

/-- Linearization of `manyLociOp A` on the even coordinates along any vector with `locusSum x = c`.
-/
theorem manyLociOp_evenIdx_of_locusSum_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : Fin m → ℝ}
    {x : Fin (2 * m) → ℝ} (hx : locusSum x = c) (i : Fin m) :
    manyLociOp A x (evenIdx i) =
      (1 - ∑ j ∈ univ.erase i, A i j * c j) * x (evenIdx i) +
        c i * ∑ j ∈ univ.erase i, A i j * x (evenIdx j) := by
  rw [manyLociOp_evenIdx_eq_erase]
  have hterm (j : Fin m) :
      A i j * (x (evenIdx i) * x (oddIdx j) - x (oddIdx i) * x (evenIdx j)) =
        A i j * c j * x (evenIdx i) - c i * (A i j * x (evenIdx j)) := by
    have hxi : x (oddIdx i) = c i - x (evenIdx i) := by
      have hi := congrFun hx i; simp only [locusSum_apply] at hi; linarith
    have hxj : x (oddIdx j) = c j - x (evenIdx j) := by
      have hj := congrFun hx j; simp only [locusSum_apply] at hj; linarith
    rw [hxi, hxj]; ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum, ← sum_mul]; ring

/-- The global linear endomorphism of `Fin (2 * m) → ℝ` matching `manyLociOp A` on the fiber
`locusSum x = c`. -/
def fiberLinearMap {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    (Fin (2 * m) → ℝ) →ₗ[ℝ] (Fin (2 * m) → ℝ) where
  toFun x k :=
    let i : Fin m := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then
      (1 - ∑ j ∈ univ.erase i, A i j * c j) * x (oddIdx i) +
        c i * ∑ j ∈ univ.erase i, A i j * x (oddIdx j)
    else
      (1 - ∑ j ∈ univ.erase i, A i j * c j) * x (evenIdx i) +
        c i * ∑ j ∈ univ.erase i, A i j * x (evenIdx j)
  map_add' x y := by
    ext k; dsimp only; by_cases hk : k.val % 2 = 0
    · simp only [hk, ↓reduceIte, Pi.add_apply, mul_add, sum_add_distrib]; ring
    · simp only [hk, ↓reduceIte, Pi.add_apply, mul_add, sum_add_distrib]; ring
  map_smul' r x := by
    ext k; dsimp only; by_cases hk : k.val % 2 = 0
    · simp only [hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : ∑ j ∈ univ.erase (⟨k.val / 2, by omega⟩ : Fin m),
          A ⟨k.val / 2, by omega⟩ j * (r * x (oddIdx j)) =
          r * ∑ j ∈ univ.erase (⟨k.val / 2, by omega⟩ : Fin m),
            A ⟨k.val / 2, by omega⟩ j * x (oddIdx j) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      rw [hs]; ring
    · simp only [hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : ∑ j ∈ univ.erase (⟨k.val / 2, by omega⟩ : Fin m),
          A ⟨k.val / 2, by omega⟩ j * (r * x (evenIdx j)) =
          r * ∑ j ∈ univ.erase (⟨k.val / 2, by omega⟩ : Fin m),
            A ⟨k.val / 2, by omega⟩ j * x (evenIdx j) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      rw [hs]; ring

theorem fiberLinearMap_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ)
    (x : Fin (2 * m) → ℝ) :
    fiberLinearMap A c x = fun k ↦
      let i : Fin m := ⟨k.val / 2, by omega⟩
      if k.val % 2 = 0 then
        (1 - ∑ j ∈ univ.erase i, A i j * c j) * x (oddIdx i) +
          c i * ∑ j ∈ univ.erase i, A i j * x (oddIdx j)
      else
        (1 - ∑ j ∈ univ.erase i, A i j * c j) * x (evenIdx i) +
          c i * ∑ j ∈ univ.erase i, A i j * x (evenIdx j) := rfl

@[simp, grind =]
theorem fiberLinearMap_oddIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ)
    (x : Fin (2 * m) → ℝ) (i : Fin m) :
    fiberLinearMap A c x (oddIdx i) =
      (1 - ∑ j ∈ univ.erase i, A i j * c j) * x (oddIdx i) +
        c i * ∑ j ∈ univ.erase i, A i j * x (oddIdx j) := by
  have hmod : (oddIdx i).val % 2 = 0 := by simp only [oddIdx_val]; omega
  rw [fiberLinearMap_def]; dsimp only; simp only [hmod, ↓reduceIte, half_oddIdx]

@[simp, grind =]
theorem fiberLinearMap_evenIdx {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ)
    (x : Fin (2 * m) → ℝ) (i : Fin m) :
    fiberLinearMap A c x (evenIdx i) =
      (1 - ∑ j ∈ univ.erase i, A i j * c j) * x (evenIdx i) +
        c i * ∑ j ∈ univ.erase i, A i j * x (evenIdx j) := by
  have hmod : ¬ (evenIdx i).val % 2 = 0 := by simp only [evenIdx_val]; omega
  rw [fiberLinearMap_def]; dsimp only; simp only [hmod, ↓reduceIte, half_evenIdx]

/-- On the affine fiber `{x | locusSum x = c}`, `manyLociOp A` equals the linear map
`fiberLinearMap A c`. -/
theorem manyLociOp_eq_fiberLinearMap_of_locusSum_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {c : Fin m → ℝ} {x : Fin (2 * m) → ℝ} (hx : locusSum x = c) :
    manyLociOp A x = fiberLinearMap A c x := by
  refine ext_oddIdx_evenIdx (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [manyLociOp_oddIdx_of_locusSum_eq A hx i, fiberLinearMap_oddIdx]
  · rw [manyLociOp_evenIdx_of_locusSum_eq A hx i, fiberLinearMap_evenIdx]

/-- On `fiberSimplex c`, `manyLociOp A` agrees everywhere with the linear map `fiberLinearMap A c`.
-/
theorem eqOn_manyLociOp_fiberLinearMap {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    Set.EqOn (manyLociOp A) (fiberLinearMap A c) (fiberSimplex c) :=
  fun _ hx ↦ manyLociOp_eq_fiberLinearMap_of_locusSum_eq A hx.2

/-- The `m × m` fiber matrix `B_c` governing the action of `manyLociOp A` on the odd-indexed
coordinates `oddProj x` along `fiberSimplex c`. -/
def fiberMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦ if i = k then 1 - ∑ j ∈ univ.erase i, A i j * c j else c i * A i k

theorem fiberMatrix_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    fiberMatrix A c = Matrix.of fun i k ↦
      if i = k then 1 - ∑ j ∈ univ.erase i, A i j * c j else c i * A i k := rfl

theorem fiberMatrix_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) (i k : Fin m) :
    fiberMatrix A c i k =
      if i = k then 1 - ∑ j ∈ univ.erase i, A i j * c j else c i * A i k := rfl

@[simp]
theorem fiberMatrix_diag {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) (i : Fin m) :
    fiberMatrix A c i i = 1 - ∑ j ∈ univ.erase i, A i j * c j := by simp [fiberMatrix_apply]

theorem fiberMatrix_offDiag {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ)
    {i k : Fin m} (hik : i ≠ k) : fiberMatrix A c i k = c i * A i k := by
  simp [fiberMatrix_apply, hik]

/-- `fiberMatrix A c` depends only on the off-diagonal entries of `A`. -/
theorem fiberMatrix_congr_offDiag {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hAB : ∀ i j, i ≠ j → A i j = B i j) (c : Fin m → ℝ) :
    fiberMatrix A c = fiberMatrix B c := by
  ext i k; by_cases hik : i = k
  · subst hik; simp only [fiberMatrix_diag]; congr 1
    exact sum_congr rfl fun j hj ↦ by rw [hAB i j (mem_erase.mp hj).1.symm]
  · rw [fiberMatrix_offDiag A c hik, fiberMatrix_offDiag B c hik, hAB i k hik]

/-- For `c` in the standard simplex and `A` with entries in `[0, 1]`, each diagonal entry of
`fiberMatrix A c` is at least `c i`. -/
theorem fiberMatrix_diag_ge {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) (i : Fin m) :
    c i ≤ fiberMatrix A c i i := by
  obtain ⟨hc0, hc1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  rw [fiberMatrix_diag]
  have hle : ∑ j ∈ univ.erase i, A i j * c j ≤ ∑ j ∈ univ.erase i, c j :=
    sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hc0 j) (hA i j).2
  have hsum : c i + ∑ j ∈ univ.erase i, c j = 1 := (add_sum_erase univ c (mem_univ i)).trans hc1
  linarith

/-- For `c` in the standard simplex and `A` with entries in `[0, 1]`, every entry of
`fiberMatrix A c` is nonnegative. -/
theorem fiberMatrix_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) (i k : Fin m) :
    0 ≤ fiberMatrix A c i k := by
  obtain ⟨hc0, -⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  by_cases hik : i = k
  · subst hik; exact (hc0 i).trans (fiberMatrix_diag_ge hA hc i)
  · rw [fiberMatrix_offDiag A c hik]; exact mul_nonneg (hc0 i) (hA i k).1

/-- For `c` in the standard simplex and `A` with entries in `[0, 1]`, every entry of
`fiberMatrix A c` is at most `1`. -/
theorem fiberMatrix_le_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) (i k : Fin m) :
    fiberMatrix A c i k ≤ 1 := by
  obtain ⟨hc0, hc1⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hc
  have hci_le : c i ≤ 1 := by rw [← hc1]; exact single_le_sum (fun j _ ↦ hc0 j) (mem_univ i)
  by_cases hik : i = k
  · subst hik; rw [fiberMatrix_diag]
    have hnn : 0 ≤ ∑ j ∈ univ.erase i, A i j * c j :=
      sum_nonneg fun j _ ↦ mul_nonneg (hA i j).1 (hc0 j)
    linarith
  · rw [fiberMatrix_offDiag A c hik]
    exact (mul_le_of_le_one_left (hA i k).1 hci_le).trans (hA i k).2

private lemma fiberMatrix_mulVec_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (c u : Fin m → ℝ) (i : Fin m) :
    (fiberMatrix A c *ᵥ u) i =
      (1 - ∑ j ∈ univ.erase i, A i j * c j) * u i +
        c i * ∑ j ∈ univ.erase i, A i j * u j := by
  rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ i), fiberMatrix_diag]
  have hoff : ∑ j ∈ univ.erase i, fiberMatrix A c i j * u j =
      c i * ∑ j ∈ univ.erase i, A i j * u j := by
    rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
    rw [fiberMatrix_offDiag A c (mem_erase.mp hj).1.symm]; ring
  rw [hoff]

/-- The marginal vector `c` is always fixed by `fiberMatrix A c`: `fiberMatrix A c *ᵥ c = c`. -/
@[simp] theorem fiberMatrix_mulVec_self {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ) :
    fiberMatrix A c *ᵥ c = c := by ext i; rw [fiberMatrix_mulVec_apply]; ring

/-- For every `c` in the standard simplex, `1` is an eigenvalue of `fiberMatrix A c`. -/
theorem hasEigenvalue_one_fiberMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    Module.End.HasEigenvalue (Matrix.toLin' (fiberMatrix A c)) 1 := by
  have hc1 := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hc).2
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc1
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (by simp), hc0⟩

/-- For every `c` in the standard simplex, `(1 : ℂ)` belongs to the complex spectrum of
`(fiberMatrix A c).map (↑)`. -/
theorem one_mem_spectrum_fiberMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    (1 : ℂ) ∈ spectrum ℂ ((fiberMatrix A c).map ((↑) : ℝ → ℂ)) := by
  have hc1 := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hc).2
  have hc0 : (fun i ↦ (c i : ℂ)) ≠ 0 := fun h ↦ by
    have hc_real : c = 0 := funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i)
    simp [hc_real] at hc1
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ (c i : ℂ), hc0, ?_⟩
  ext i; have hi := congrArg Complex.ofReal (congrFun (fiberMatrix_mulVec_self A c) i)
  simpa [mulVec, dotProduct] using hi

/-- When `c` lies in the standard simplex and all entries of `A` lie in `[0, 1]`, multiplication by
`fiberMatrix A c` maps `oddBox c` into itself. -/
theorem mapsTo_mulVec_fiberMatrix_oddBox {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc 0 1) {c : Fin m → ℝ}
    (hc : c ∈ Set.range fun s : StdSimplex ℝ (Fin m) => ⇑s.weights) :
    Set.MapsTo (fiberMatrix A c *ᵥ ·) (oddBox c) (oddBox c) := by
  intro u hu; rw [mem_oddBox_iff_forall_of_mem_stdSimplex hc] at hu ⊢
  have hB : ∀ i k, 0 ≤ fiberMatrix A c i k := fiberMatrix_nonneg hA hc
  intro i; refine ⟨?_, ?_⟩
  · change 0 ≤ (fiberMatrix A c *ᵥ u) i; rw [mulVec, dotProduct]
    exact sum_nonneg fun k _ ↦ mul_nonneg (hB i k) (hu k).1
  · change (fiberMatrix A c *ᵥ u) i ≤ c i
    calc (fiberMatrix A c *ᵥ u) i = ∑ k, fiberMatrix A c i k * u k := rfl
      _ ≤ ∑ k, fiberMatrix A c i k * c k :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hu k).2 (hB i k)
      _ = (fiberMatrix A c *ᵥ c) i := rfl
      _ = c i := congrFun (fiberMatrix_mulVec_self A c) i

/-- Interleaving conjugates the linear action `fiberMatrix A c *ᵥ u` to `manyLociOp A`. -/
@[simp]
theorem manyLociOp_interleaveVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c u : Fin m → ℝ) :
    manyLociOp A (interleaveVec c u) = interleaveVec c (fiberMatrix A c *ᵥ u) := by
  have hloc : locusSum (interleaveVec c u) = c := locusSum_interleaveVec c u
  refine ext_oddIdx_evenIdx (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [manyLociOp_oddIdx_of_locusSum_eq A hloc i, interleaveVec_oddIdx, interleaveVec_oddIdx,
      fiberMatrix_mulVec_apply]
    have hsum : ∑ j ∈ univ.erase i, A i j * interleaveVec c u (oddIdx j) =
        ∑ j ∈ univ.erase i, A i j * u j := sum_congr rfl fun j _ ↦ by rw [interleaveVec_oddIdx]
    rw [hsum]
  · rw [manyLociOp_evenIdx_of_locusSum_eq A hloc i, interleaveVec_evenIdx, interleaveVec_evenIdx,
      fiberMatrix_mulVec_apply]
    have hsum : ∑ j ∈ univ.erase i, A i j * interleaveVec c u (evenIdx j) =
        ∑ j ∈ univ.erase i, A i j * c j - ∑ j ∈ univ.erase i, A i j * u j := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by rw [interleaveVec_evenIdx]; ring
    rw [hsum]; ring

/-- Iterating `manyLociOp A` on `interleaveVec c u` is given by matrix powers
`(fiberMatrix A c ^ n) *ᵥ u`. -/
@[simp]
theorem iterate_manyLociOp_interleaveVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (c u : Fin m → ℝ) (n : ℕ) :
    ((manyLociOp A)^[n]) (interleaveVec c u) = interleaveVec c ((fiberMatrix A c ^ n) *ᵥ u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, manyLociOp_interleaveVec, mulVec_mulVec, ← pow_succ']

/-- On any vector with `locusSum x = c`, one step of `manyLociOp A` acts on `oddProj x` by
`fiberMatrix A c`. -/
theorem oddProj_manyLociOp_of_locusSum_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : Fin m → ℝ}
    {x : Fin (2 * m) → ℝ} (hx : locusSum x = c) :
    oddProj (manyLociOp A x) = fiberMatrix A c *ᵥ oddProj x := by
  conv_lhs => rw [← interleaveVec_oddProj hx]; simp

/-- On any vector with `locusSum x = c`, the `n`-th iterate of `manyLociOp A` acts on `oddProj x`
by `fiberMatrix A c ^ n`. -/
theorem oddProj_iterate_manyLociOp_of_locusSum_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {c : Fin m → ℝ} {x : Fin (2 * m) → ℝ} (hx : locusSum x = c) (n : ℕ) :
    oddProj (((manyLociOp A)^[n]) x) = (fiberMatrix A c ^ n) *ᵥ oddProj x := by
  conv_lhs => rw [← interleaveVec_oddProj hx]; simp

end LinearizationAndMatrix

end Papers.arxiv_2409_19687
