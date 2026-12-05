module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.KannanLLL
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kannan HKZ Geometry of Numbers and Unimodular Insertion Primitives

This module supplies the core mathematical theory and polynomial-time integer-lattice primitives
underlying Kannan's (1987) Hermite–Korkine–Zolotarev (HKZ) basis reduction algorithm (used in the
direct `n ^ O(n)` polynomial-space solver for Theorem 4, `thm:lenstra`, `main.tex:644-650`):

1. **Gram–Schmidt projection norms (`projCoordR`, `projNormSqR`, `projNormSq`, `orthTailNormSq`)**:
   Explicit orthogonal-projection norm formulas on `EuclideanSpace ℝ (Fin m)` and invariance of
   projected norms under unimodular basis changes fixing a prefix.
2. **HKZ reduction and Minkowski sub-interval bound (`IsHKZFrom`, `hkz_minkowski_subinterval`)**:
   Using Mathlib's Minkowski convex-body theorem
   (`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`), proves for every
   HKZ-reduced suffix `(b_start, …, b_{n-1})` and every sub-interval `[i, j)` (`start ≤ i < j ≤ n`):
   `‖b*_i‖ ^ (2 * (j - i)) ≤ (j - i) ^ (j - i) * ∏_{r=0}^{j-i-1} ‖b*_{i+r}‖ ^ 2`.
3. **Computable sphere enumeration radii and unified box-product bound (`sphereRadius`,
   `hkz_box_prod_le`)**:
   Proves by strong induction on suffix length that
   `∏_{s=0}^{k-1} (2 * sphereRadius R² (λ_s²) + 1) ≤ (8 * √k * max 1 (R / λ_0)) ^ k`.
4. **Depth-independent Gram–Schmidt norm bound (`lll_suffix_gs_norm_sq_le_det_sq`)**:
   For any integer lattice basis LLL-reduced on `start .. n - 1`, every suffix Gram–Schmidt norm
   satisfies `‖b*_i‖ ^ 2 ≤ 2 ^ (n * n) * gramPrefixDet b n`, preventing bit-size blowup across
   recursive calls of Kannan's `SelectBasis`.

## Main definitions

* `Papers.arxiv_2409_03681.projCoordR`, `Papers.arxiv_2409_03681.projNormSqR`,
  `Papers.arxiv_2409_03681.projNormSq`, `Papers.arxiv_2409_03681.orthTailNormSq`:
  Gram–Schmidt coordinates and projected squared norms.
* `Papers.arxiv_2409_03681.IsHKZFrom`, `Papers.arxiv_2409_03681.IsHKZ`:
  suffix and full Hermite–Korkine–Zolotarev reduction predicates.
* `Papers.arxiv_2409_03681.ratFloorNat`, `Papers.arxiv_2409_03681.sphereRadius`:
  computable mixed-radix enumeration radii.

## Main results

* `Papers.arxiv_2409_03681.hkz_minkowski_subinterval`: Minkowski sub-interval inequality for HKZ.
* `Papers.arxiv_2409_03681.hkz_box_prod_le`: unified enumeration box-product bound.
* `Papers.arxiv_2409_03681.lll_suffix_gs_norm_sq_le_det_sq`: depth-independent GS norm bound.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix Cslib.Algorithms.LatticeReduction MeasureTheory InnerProductSpace

section GramSchmidtProjection

/-- Real Gram–Schmidt coordinate of `∑ s, w s • b s` along `gramSchmidt ℝ b r`. -/
@[expose] noncomputable def projCoordR {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (w : Fin n → ℝ) (r : Fin n) : ℝ :=
  w r + ∑ s ∈ Finset.Ioi r, gramSchmidtCoeff ℝ b s r * w s

/-- Expansion of `projCoordR b w r` as `w r` plus the upper-triangular Gram–Schmidt sum. -/
theorem projCoordR_eq_add_sum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (w : Fin n → ℝ) (r : Fin n) :
    projCoordR b w r = w r + ∑ s ∈ Finset.Ioi r, gramSchmidtCoeff ℝ b s r * w s := rfl

/-- Squared norm of the orthogonal projection of `∑ s, w s • b s` onto
`span ℝ {b_j | j < start}ᗮ`. -/
@[expose] noncomputable def projNormSqR {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (start : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ start ≤ r.val),
    projCoordR b w r ^ 2 * ‖gramSchmidt ℝ b r‖ ^ 2

/-- Sum formula for `projNormSqR b start w`. -/
theorem projNormSqR_eq_sum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (start : ℕ) (w : Fin n → ℝ) :
    projNormSqR b start w =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ start ≤ r.val),
        projCoordR b w r ^ 2 * ‖gramSchmidt ℝ b r‖ ^ 2 := rfl

/-- Squared norm of the orthogonal projection of `∑ s, (z s : ℝ) • b s` (`z : Fin n → ℤ`) onto
`span ℝ {b_j | j < start}ᗮ`. -/
@[expose] noncomputable def projNormSq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (start : ℕ) (z : Fin n → ℤ) : ℝ :=
  projNormSqR b start (fun s ↦ (z s : ℝ))

/-- Evaluation of `projNormSq b start z` via `projNormSqR`. -/
theorem projNormSq_eq_projNormSqR {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (start : ℕ) (z : Fin n → ℤ) :
    projNormSq b start z = projNormSqR b start (fun s ↦ (z s : ℝ)) := rfl

/-- Squared norm of the orthogonal projection of an arbitrary vector `v` onto
`span ℝ {b_j | j < start}ᗮ`, expressed solely in terms of `v` and the prefix `b_0, …,
  b_{start-1}`. -/
@[expose] noncomputable def orthTailNormSq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (start : ℕ) (v : E) : ℝ :=
  ‖v‖ ^ 2 - ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < start),
    (inner ℝ (gramSchmidt ℝ b r) v) ^ 2 / ‖gramSchmidt ℝ b r‖ ^ 2

/-- Expansion of `∑ s, w s • b s` in the orthogonal Gram–Schmidt basis `gramSchmidt ℝ b`. -/
theorem sum_smul_eq_sum_projCoordR {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (w : Fin n → ℝ) :
    ∑ s : Fin n, w s • b s = ∑ r : Fin n, projCoordR b w r • gramSchmidt ℝ b r := by
  have hrow : ∀ s : Fin n,
      b s = gramSchmidt ℝ b s + ∑ r ∈ Finset.Iio s, gramSchmidtCoeff ℝ b s r • gramSchmidt ℝ b r :=
    fun s ↦ gramSchmidt_add_sum_coeff (𝕜 := ℝ) b s
  calc ∑ s : Fin n, w s • b s
      = ∑ s : Fin n, w s • (gramSchmidt ℝ b s +
          ∑ r ∈ Finset.Iio s, gramSchmidtCoeff ℝ b s r • gramSchmidt ℝ b r) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← hrow s]
    _ = ∑ s : Fin n, w s • gramSchmidt ℝ b s +
        ∑ s : Fin n, ∑ r ∈ Finset.Iio s, (gramSchmidtCoeff ℝ b s r * w s) • gramSchmidt ℝ b r := by
          simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_comm]
    _ = ∑ r : Fin n, w r • gramSchmidt ℝ b r +
        ∑ r : Fin n, ∑ s ∈ Finset.Ioi r, (gramSchmidtCoeff ℝ b s r * w s) • gramSchmidt ℝ b r := by
          congr 1
          have hswap : ∀ s : Fin n,
              ∑ r ∈ Finset.Iio s, (gramSchmidtCoeff ℝ b s r * w s) • gramSchmidt ℝ b r =
              ∑ r : Fin n, if r < s then (gramSchmidtCoeff ℝ b s r * w s) • gramSchmidt ℝ b r
                else 0 := fun s ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext r; simp [Finset.mem_Iio]
          have hswap2 : ∀ r : Fin n,
              ∑ s ∈ Finset.Ioi r, (gramSchmidtCoeff ℝ b s r * w s) • gramSchmidt ℝ b r =
              ∑ s : Fin n, if r < s then (gramSchmidtCoeff ℝ b s r * w s) • gramSchmidt ℝ b r
                else 0 := fun r ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext s; simp [Finset.mem_Ioi]
          simp_rw [hswap, hswap2]
          exact Finset.sum_comm
    _ = ∑ r : Fin n, projCoordR b w r • gramSchmidt ℝ b r := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          unfold projCoordR
          rw [add_smul, Finset.sum_smul]

/-- Inner product of `gramSchmidt ℝ b r` with `∑ s, w s • b s`. -/
theorem inner_gramSchmidt_sum_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (w : Fin n → ℝ) (r : Fin n) :
    inner ℝ (gramSchmidt ℝ b r) (∑ s : Fin n, w s • b s) =
      projCoordR b w r * ‖gramSchmidt ℝ b r‖ ^ 2 := by
  rw [sum_smul_eq_sum_projCoordR, inner_sum]
  rw [Finset.sum_eq_single r]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]
  · intro t _ htr
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Ne.symm htr), mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Parseval identity for `∑ s, w s • b s` in terms of `projNormSqR b 0 w`. -/
theorem norm_sq_sum_smul_eq_projNormSqR {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (w : Fin n → ℝ) :
    ‖∑ s : Fin n, w s • b s‖ ^ 2 = projNormSqR b 0 w := by
  have hfilter : Finset.univ.filter (fun r : Fin n ↦ 0 ≤ r.val) = Finset.univ := by
    ext r; simp
  unfold projNormSqR; rw [hfilter, ← real_inner_self_eq_norm_sq]
  have hrep := sum_smul_eq_sum_projCoordR b w
  calc inner ℝ (∑ s : Fin n, w s • b s) (∑ s : Fin n, w s • b s)
      = inner ℝ (∑ r : Fin n, projCoordR b w r • gramSchmidt ℝ b r) (∑ s : Fin n, w s • b s) := by
          rw [← hrep]
    _ = ∑ r : Fin n, projCoordR b w r ^ 2 * ‖gramSchmidt ℝ b r‖ ^ 2 := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [inner_smul_left, RCLike.conj_to_real, inner_gramSchmidt_sum_smul]
          ring

/-- `projNormSqR b start w` agrees with `orthTailNormSq b start (∑ s, w s • b s)` for any linearly
independent family `b`. -/
theorem projNormSqR_eq_orthTailNormSq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} (hli : LinearIndependent ℝ b) (start : ℕ)
    (w : Fin n → ℝ) :
    projNormSqR b start w = orthTailNormSq b start (∑ s : Fin n, w s • b s) := by
  unfold orthTailNormSq projNormSqR
  rw [norm_sq_sum_smul_eq_projNormSqR]
  unfold projNormSqR
  have hfilter0 : Finset.univ.filter (fun r : Fin n ↦ 0 ≤ r.val) = Finset.univ := by
    ext r; simp
  rw [hfilter0]
  have hterm : ∀ r : Fin n,
      (inner ℝ (gramSchmidt ℝ b r) (∑ s : Fin n, w s • b s)) ^ 2 / ‖gramSchmidt ℝ b r‖ ^ 2 =
        projCoordR b w r ^ 2 * ‖gramSchmidt ℝ b r‖ ^ 2 := by
    intro r
    have hne : ‖gramSchmidt ℝ b r‖ ≠ 0 := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero r hli)
    have hsq : ‖gramSchmidt ℝ b r‖ ^ 2 ≠ 0 := pow_ne_zero 2 hne
    rw [inner_gramSchmidt_sum_smul]
    field_simp [hsq]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun r : Fin n ↦ start ≤ r.val)
    (f := fun r : Fin n ↦ projCoordR b w r ^ 2 * ‖gramSchmidt ℝ b r‖ ^ 2)).symm
  have hcomp : Finset.univ.filter (fun r : Fin n ↦ ¬ start ≤ r.val) =
      Finset.univ.filter (fun r : Fin n ↦ r.val < start) := by
    ext r; simp
  rw [hcomp] at hsplit
  have hpref : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < start),
        (inner ℝ (gramSchmidt ℝ b r) (∑ s : Fin n, w s • b s)) ^ 2 / ‖gramSchmidt ℝ b r‖ ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < start),
        projCoordR b w r ^ 2 * ‖gramSchmidt ℝ b r‖ ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ hterm r
  rw [hpref, hsplit]; ring

/-- If two families `b` and `b'` agree on indices `< start`, their Gram–Schmidt vectors agree on
indices `< start`. -/
theorem gramSchmidt_eq_of_prefix_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b b' : Fin n → E} {start : ℕ}
    (hpref : ∀ j : Fin n, j.val < start → b' j = b j) :
    ∀ r : Fin n, r.val < start → gramSchmidt ℝ b' r = gramSchmidt ℝ b r := by
  intro r
  suffices ∀ m : ℕ, ∀ hm : m < n, m < start →
      gramSchmidt ℝ b' ⟨m, hm⟩ = gramSchmidt ℝ b ⟨m, hm⟩ from
    fun hr ↦ this r.val r.isLt hr
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hmstart
    rw [gramSchmidt_def ℝ b' ⟨m, hm⟩, gramSchmidt_def ℝ b ⟨m, hm⟩, hpref ⟨m, hm⟩ hmstart]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt_m : j.val < m := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
    have hjlt : j.val < start := lt_trans hjlt_m hmstart
    have hgj : gramSchmidt ℝ b' j = gramSchmidt ℝ b j := ih j.val hjlt_m j.isLt hjlt
    rw [hgj]

/-- `orthTailNormSq` depends only on the prefix `b_0, …, b_{start-1}`. -/
theorem orthTailNormSq_eq_of_prefix_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b b' : Fin n → E} {start : ℕ}
    (hpref : ∀ j : Fin n, j.val < start → b' j = b j) (v : E) :
    orthTailNormSq b' start v = orthTailNormSq b start v := by
  unfold orthTailNormSq
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [gramSchmidt_eq_of_prefix_eq hpref r (Finset.mem_filter.mp hr).2]

/-- `projNormSq b start z` is nonnegative. -/
theorem projNormSq_nonneg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (start : ℕ) (z : Fin n → ℤ) :
    0 ≤ projNormSq b start z := by
  unfold projNormSq projNormSqR
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `projNormSq b i.val (Pi.single i 1) = ‖gramSchmidt ℝ b i‖ ^ 2`. -/
theorem projNormSq_single {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (i : Fin n) :
    projNormSq b i.val (Pi.single i (1 : ℤ)) = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  let z : Fin n → ℤ := Pi.single i (1 : ℤ)
  change projNormSq b i.val z = ‖gramSchmidt ℝ b i‖ ^ 2
  unfold projNormSq projNormSqR
  rw [Finset.sum_eq_single i]
  · unfold projCoordR
    have hzero : ∑ s ∈ Finset.Ioi i,
        gramSchmidtCoeff ℝ b s i * (z s : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hne : s ≠ i := ne_of_gt (Finset.mem_Ioi.mp hs)
      simp [z, Pi.single_eq_of_ne hne]
    rw [hzero, add_zero]; simp [z]
  · intro r hr hri
    have hgt : i < r := lt_of_le_of_ne (Finset.mem_filter.mp hr).2 (Ne.symm hri)
    unfold projCoordR; dsimp only
    have h1 : z r = 0 := by simp [z, Pi.single_eq_of_ne (ne_of_gt hgt)]
    have h2 : ∑ s ∈ Finset.Ioi r,
        gramSchmidtCoeff ℝ b s r * (z s : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hne : s ≠ i := ne_of_gt (lt_trans hgt (Finset.mem_Ioi.mp hs))
      simp [z, Pi.single_eq_of_ne hne]
    rw [h1, h2]; simp
  · intro hi; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩) hi

/-- Any nonzero suffix combination `z` has `projNormSq b start z ≥ ‖b*_r‖ ^ 2` where `r` is the
largest index with `z r ≠ 0`. -/
theorem norm_sq_gramSchmidt_le_projNormSq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (start : ℕ) (z : Fin n → ℤ)
    (hz : ∃ s : Fin n, start ≤ s.val ∧ z s ≠ 0) :
    ∃ r : Fin n, start ≤ r.val ∧ ‖gramSchmidt ℝ b r‖ ^ 2 ≤ projNormSq b start z := by
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ start ≤ s.val ∧ z s ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := hz
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1, hs2⟩⟩
  let r := S.max' hS
  have hr_mem : r ∈ S := Finset.max'_mem S hS
  have hr_start : start ≤ r.val := (Finset.mem_filter.mp hr_mem).2.1
  have hzr : z r ≠ 0 := (Finset.mem_filter.mp hr_mem).2.2
  have hgt_zero : ∀ s ∈ Finset.Ioi r, z s = 0 := by
    intro s hs
    by_contra hzs
    have hsS : s ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ s, le_trans hr_start (le_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hs))), hzs⟩
    exact not_lt_of_ge (Finset.le_max' S s hsS) (Finset.mem_Ioi.mp hs)
  have hcoord : projCoordR b (fun s ↦ (z s : ℝ)) r = (z r : ℝ) := by
    unfold projCoordR
    have hsum : ∑ s ∈ Finset.Ioi r, gramSchmidtCoeff ℝ b s r * (z s : ℝ) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by rw [hgt_zero s hs]; simp
    rw [hsum, add_zero]
  have hzsq : (1 : ℝ) ≤ ((z r : ℝ)) ^ 2 := by
    have habs : (1 : ℤ) ≤ |z r| := Int.one_le_abs hzr
    have habsR : (1 : ℝ) ≤ |(z r : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (z r : ℝ)]
  refine ⟨r, hr_start, ?_⟩
  have hsingle := Finset.single_le_sum
    (s := Finset.univ.filter (fun t : Fin n ↦ start ≤ t.val))
    (f := fun t : Fin n ↦ projCoordR b (fun s ↦ (z s : ℝ)) t ^ 2 * ‖gramSchmidt ℝ b t‖ ^ 2)
    (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_start⟩)
  unfold projNormSq projNormSqR
  rw [hcoord] at hsingle
  nlinarith [sq_nonneg ‖gramSchmidt ℝ b r‖]

/-- For a suffix `3/4`-LLL-reduced basis on `start .. n - 1`, `‖b*_start‖ ^ 2` is within a factor
`2 ^ (n - 1 - start)` of every nonzero projected lattice vector in `π_start(L)`. -/
theorem lll_first_norm_sq_le_two_pow_mul_projNormSq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} {start : ℕ} (hstart : start < n)
    (hsize : ∀ i j : Fin n, start ≤ i.val → j < i → |gramSchmidtCoeff ℝ b i j| ≤ 1 / 2)
    (hlov : ∀ i : Fin n, ∀ hi : i.val + 1 < n, start ≤ i.val →
      (3 / 4 : ℝ) * ‖gramSchmidt ℝ b i‖ ^ 2 ≤
        ‖gramSchmidt ℝ b ⟨i.val + 1, hi⟩‖ ^ 2 +
          gramSchmidtCoeff ℝ b ⟨i.val + 1, hi⟩ i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2)
    (z : Fin n → ℤ) (hz : ∃ s : Fin n, start ≤ s.val ∧ z s ≠ 0) :
    ‖gramSchmidt ℝ b ⟨start, hstart⟩‖ ^ 2 ≤
      (2 : ℝ) ^ (n - 1 - start) * projNormSq b start z := by
  have hstep : ∀ k : ℕ, ∀ hk : start + k < n,
      ‖gramSchmidt ℝ b ⟨start, hstart⟩‖ ^ 2 ≤
        (2 : ℝ) ^ k * ‖gramSchmidt ℝ b ⟨start + k, hk⟩‖ ^ 2 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : start + k < n := by omega
      have hih := ih hk'
      have hμ := hsize ⟨start + k + 1, hk⟩ ⟨start + k, hk'⟩ (by dsimp only; omega)
        (Fin.lt_def.mpr (by dsimp only; omega))
      have hμsq : gramSchmidtCoeff ℝ b ⟨start + k + 1, hk⟩ ⟨start + k, hk'⟩ ^ 2 ≤ 1 / 4 := by
        nlinarith [abs_le.mp hμ]
      have hl := hlov ⟨start + k, hk'⟩ hk (by dsimp only; omega)
      have hdouble : ‖gramSchmidt ℝ b ⟨start + k, hk'⟩‖ ^ 2 ≤
          2 * ‖gramSchmidt ℝ b ⟨start + k + 1, hk⟩‖ ^ 2 := by
        nlinarith [sq_nonneg ‖gramSchmidt ℝ b ⟨start + k, hk'⟩‖]
      calc ‖gramSchmidt ℝ b ⟨start, hstart⟩‖ ^ 2
          ≤ (2 : ℝ) ^ k * ‖gramSchmidt ℝ b ⟨start + k, hk'⟩‖ ^ 2 := hih
        _ ≤ (2 : ℝ) ^ k * (2 * ‖gramSchmidt ℝ b ⟨start + k + 1, hk⟩‖ ^ 2) := by
            gcongr
        _ = (2 : ℝ) ^ (k + 1) * ‖gramSchmidt ℝ b ⟨start + k + 1, hk⟩‖ ^ 2 := by ring
  obtain ⟨r, hr_start, hr_le⟩ := norm_sq_gramSchmidt_le_projNormSq b start z hz
  have h1 := hstep (r.val - start) (by omega)
  have hfin : (⟨start + (r.val - start), by omega⟩ : Fin n) = r := by
    ext; dsimp only; omega
  rw [hfin] at h1
  have hpow : (2 : ℝ) ^ (r.val - start) ≤ (2 : ℝ) ^ (n - 1 - start) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc ‖gramSchmidt ℝ b ⟨start, hstart⟩‖ ^ 2
      ≤ (2 : ℝ) ^ (r.val - start) * ‖gramSchmidt ℝ b r‖ ^ 2 := h1
    _ ≤ (2 : ℝ) ^ (n - 1 - start) * ‖gramSchmidt ℝ b r‖ ^ 2 := by gcongr
    _ ≤ (2 : ℝ) ^ (n - 1 - start) * projNormSq b start z := by gcongr

/-- Depth-independent Gram–Schmidt norm bound for any integer lattice basis LLL-reduced on
`start .. n - 1`: every suffix Gram–Schmidt norm satisfies
`‖b*_i‖ ^ 2 ≤ 2 ^ (n * n) * gramPrefixDet b n`. -/
theorem lll_suffix_gs_norm_sq_le_det_sq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} {start : ℕ}
    (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b)
    (hsize : ∀ i j : Fin n, start ≤ i.val → j < i → |gramSchmidtCoeff ℝ b i j| ≤ 1 / 2)
    (hlov : ∀ i : Fin n, ∀ hi : i.val + 1 < n, start ≤ i.val →
      (3 / 4 : ℝ) * ‖gramSchmidt ℝ b i‖ ^ 2 ≤
        ‖gramSchmidt ℝ b ⟨i.val + 1, hi⟩‖ ^ 2 +
          gramSchmidtCoeff ℝ b ⟨i.val + 1, hi⟩ i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2)
    (i : Fin n) (hi : start ≤ i.val) :
    ‖gramSchmidt ℝ b i‖ ^ 2 ≤ (2 : ℝ) ^ (n * n) * gramPrefixDet b n := by
  have hstep : ∀ s : Fin n, i ≤ s →
      ‖gramSchmidt ℝ b i‖ ^ 2 ≤ (2 : ℝ) ^ (s.val - i.val) * ‖gramSchmidt ℝ b s‖ ^ 2 := by
    intro s hs
    have aux : ∀ k : ℕ, ∀ hk : i.val + k < n,
        ‖gramSchmidt ℝ b i‖ ^ 2 ≤ (2 : ℝ) ^ k * ‖gramSchmidt ℝ b ⟨i.val + k, hk⟩‖ ^ 2 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk' : i.val + k < n := by omega
        have hμ := hsize ⟨i.val + k + 1, hk⟩ ⟨i.val + k, hk'⟩ (by dsimp only; omega)
          (Fin.lt_def.mpr (by dsimp only; omega))
        have hμsq : gramSchmidtCoeff ℝ b ⟨i.val + k + 1, hk⟩ ⟨i.val + k, hk'⟩ ^ 2 ≤ 1 / 4 := by
          nlinarith [abs_le.mp hμ]
        have hl := hlov ⟨i.val + k, hk'⟩ hk (by dsimp only; omega)
        have hdouble : ‖gramSchmidt ℝ b ⟨i.val + k, hk'⟩‖ ^ 2 ≤
            2 * ‖gramSchmidt ℝ b ⟨i.val + k + 1, hk⟩‖ ^ 2 := by
          nlinarith [sq_nonneg ‖gramSchmidt ℝ b ⟨i.val + k, hk'⟩‖]
        calc ‖gramSchmidt ℝ b i‖ ^ 2
            ≤ (2 : ℝ) ^ k * ‖gramSchmidt ℝ b ⟨i.val + k, hk'⟩‖ ^ 2 := ih hk'
          _ ≤ (2 : ℝ) ^ k * (2 * ‖gramSchmidt ℝ b ⟨i.val + k + 1, hk⟩‖ ^ 2) := by gcongr
          _ = (2 : ℝ) ^ (k + 1) * ‖gramSchmidt ℝ b ⟨i.val + k + 1, hk⟩‖ ^ 2 := by ring
    have h1 := aux (s.val - i.val) (by omega)
    have hfin : (⟨i.val + (s.val - i.val), by omega⟩ : Fin n) = s := by ext; dsimp only; omega
    rwa [hfin] at h1
  have hDn_ge1 : (1 : ℝ) ≤ gramPrefixDet b n := one_le_gramPrefixDet hli hint le_rfl
  by_cases hle1 : ‖gramSchmidt ℝ b i‖ ^ 2 ≤ 1
  · have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n * n) := one_le_pow₀ (by norm_num)
    nlinarith
  · push Not at hle1
    let k := n - i.val
    have hk_pos : 1 ≤ k := by omega
    -- Product of `‖b*_s‖ ^ 2` for `s ≥ i` is `gramPrefixDet b n / gramPrefixDet b i.val ≤
    -- gramPrefixDet b n`.
    have hprod_split : ∀ m : ℕ, m ≤ n →
        gramPrefixDet b m = ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < m),
          ‖gramSchmidt ℝ b r‖ ^ 2 := by
      intro m hm
      induction m with
      | zero =>
        simp [gramPrefixDet]
      | succ m ih =>
        have hlt : m < n := by omega
        have hsucc := gramPrefixDet_succ b ⟨m, hlt⟩
        rw [hsucc, ih (by omega)]
        have hset : Finset.univ.filter (fun r : Fin n ↦ r.val < m + 1) =
            insert ⟨m, hlt⟩ (Finset.univ.filter (fun r : Fin n ↦ r.val < m)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hset, Finset.prod_insert]
        · ring
        · simp
    have hDn_eq : gramPrefixDet b n =
        gramPrefixDet b i.val *
          ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val), ‖gramSchmidt ℝ b r‖ ^ 2 := by
      rw [hprod_split n le_rfl, hprod_split i.val (le_of_lt i.isLt)]
      have hfull : Finset.univ.filter (fun r : Fin n ↦ r.val < n) = Finset.univ := by
        ext r; simp
      rw [hfull]
      have hcomp : Finset.univ.filter (fun r : Fin n ↦ ¬ r.val < i.val) =
          Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val) := by
        ext r; simp
      rw [← hcomp]
      exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n ↦ r.val < i.val)
        (fun r : Fin n ↦ ‖gramSchmidt ℝ b r‖ ^ 2)).symm
    have hDi_ge1 : (1 : ℝ) ≤ gramPrefixDet b i.val :=
      one_le_gramPrefixDet hli hint (le_of_lt i.isLt)
    have htail_le : ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val),
        ‖gramSchmidt ℝ b r‖ ^ 2 ≤ gramPrefixDet b n := by
      have htail_nn : 0 ≤ ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val),
          ‖gramSchmidt ℝ b r‖ ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    have hcard : (Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val)).card = k := by
      have hbij : Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val) =
          (Finset.univ : Finset (Fin k)).image (fun r : Fin k ↦ ⟨i.val + r.val, by omega⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        constructor
        · intro hx; exact ⟨⟨x.val - i.val, by omega⟩, by dsimp only; omega⟩
        · rintro ⟨r, hr⟩; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; simp only [Fin.mk.injEq] at hab; ext; omega
    have hprod_lb : (‖gramSchmidt ℝ b i‖ ^ 2) ^ k ≤
        (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val), (2 : ℝ) ^ (r.val - i.val)) *
          ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val), ‖gramSchmidt ℝ b r‖ ^ 2 := by
      rw [← Finset.prod_mul_distrib, ← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun r hr ↦ ?_
      exact hstep r (Finset.mem_filter.mp hr).2
    have hpow_le : ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val),
        (2 : ℝ) ^ (r.val - i.val) ≤ (2 : ℝ) ^ (n * n) := by
      calc ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val), (2 : ℝ) ^ (r.val - i.val)
          ≤ ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val), (2 : ℝ) ^ n :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r _ ↦
              pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ n) ^ k := by rw [Finset.prod_const, hcard]
        _ = (2 : ℝ) ^ (n * k) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (n * n) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left n (by omega))
    have hself_le : ‖gramSchmidt ℝ b i‖ ^ 2 ≤ (‖gramSchmidt ℝ b i‖ ^ 2) ^ k := by
      calc ‖gramSchmidt ℝ b i‖ ^ 2 = (‖gramSchmidt ℝ b i‖ ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (‖gramSchmidt ℝ b i‖ ^ 2) ^ k := pow_le_pow_right₀ (le_of_lt hle1) hk_pos
    have htail_nn : 0 ≤ ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val),
        ‖gramSchmidt ℝ b r‖ ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    calc ‖gramSchmidt ℝ b i‖ ^ 2
        ≤ (‖gramSchmidt ℝ b i‖ ^ 2) ^ k := hself_le
      _ ≤ (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val), (2 : ℝ) ^ (r.val - i.val)) *
            ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ i.val ≤ r.val), ‖gramSchmidt ℝ b r‖ ^ 2 :=
          hprod_lb
      _ ≤ (2 : ℝ) ^ (n * n) * gramPrefixDet b n := by gcongr

end GramSchmidtProjection

section HKZMinkowski

/-- A family `b : Fin n → E` is **HKZ-reduced from `start`** if it is linearly independent,
size-reduced on rows `i ≥ start`, and each `b*_i` (`i ≥ start`) achieves the minimum nonzero norm
in the projected lattice `π_i(span_ℤ(b))`. -/
@[expose] def IsHKZFrom {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin n → E) (start : ℕ) : Prop :=
  LinearIndependent ℝ b ∧
  (∀ i j : Fin n, start ≤ i.val → j < i → |gramSchmidtCoeff ℝ b i j| ≤ 1 / 2) ∧
  (∀ i : Fin n, start ≤ i.val → ∀ z : Fin n → ℤ, (∃ s : Fin n, i ≤ s ∧ z s ≠ 0) →
    ‖gramSchmidt ℝ b i‖ ^ 2 ≤ projNormSq b i.val z)

/-- A family `b : Fin n → E` is **HKZ-reduced** if it is HKZ-reduced from index `0`. -/
@[expose] def IsHKZ {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin n → E) : Prop :=
  IsHKZFrom b 0

/-- **Minkowski sub-interval bound for HKZ bases**: for any HKZ-reduced suffix `b[start .. n-1]`
and any sub-interval `[i, j)` (`start ≤ i < j ≤ n`),
`‖b*_i‖ ^ (2 * (j - i)) ≤ (j - i) ^ (j - i) * ∏_{r=0}^{j-i-1} ‖b*_{i+r}‖ ^ 2`. -/
theorem hkz_minkowski_subinterval {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} {start : ℕ} (hhkz : IsHKZFrom b start)
    {i j : ℕ} (hi : start ≤ i) (hij : i < j) (hj : j ≤ n) :
    ‖gramSchmidt ℝ b ⟨i, by omega⟩‖ ^ (2 * (j - i)) ≤
      ((j - i : ℕ) : ℝ) ^ (j - i) *
        ∏ r : Fin (j - i), ‖gramSchmidt ℝ b ⟨i + r.val, by omega⟩‖ ^ 2 := by
  obtain ⟨hli, _, hshort⟩ := hhkz
  set k := j - i
  have hk_pos : 0 < k := by omega
  let lam : Fin k → ℝ := fun r ↦ ‖gramSchmidt ℝ b ⟨i + r.val, by omega⟩‖
  have hlam_pos : ∀ r : Fin k, 0 < lam r := fun r ↦
    norm_pos_iff.mpr (gramSchmidt_ne_zero ⟨i + r.val, by omega⟩ hli)
  -- Upper-triangular coordinate matrix `U` of `π_i(b_{i+s})` in the orthonormal frame `b*_{i+r}/lam
  -- r`.
  let U : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r s ↦
    if r < s then gramSchmidtCoeff ℝ b ⟨i + s.val, by omega⟩ ⟨i + r.val, by omega⟩ * lam r
    else if r = s then lam r
    else 0
  have hU_ut : U.IsUpperTriangular := by
    intro r s hrs
    have hnotlt : ¬ r < s := not_lt_of_ge (le_of_lt hrs)
    have hne : r ≠ s := ne_of_gt hrs
    simp [U, hnotlt, hne]
  have hU_det : U.det = ∏ r : Fin k, lam r := by
    rw [Matrix.det_of_isUpperTriangular hU_ut]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [U]
  have hdet_pos : 0 < U.det := by
    rw [hU_det]; exact Finset.prod_pos fun r _ ↦ hlam_pos r
  -- Basis `bas` of `Fin k → ℝ` whose vectors are the columns of `U`, so `Matrix.of bas = Uᵀ`.
  let e := (Matrix.toLin' U).equivOfDetNeZero
    (by simpa [LinearMap.det_toLin'] using ne_of_gt hdet_pos)
  let bas : Module.Basis (Fin k) ℝ (Fin k → ℝ) := (Pi.basisFun ℝ (Fin k)).map e
  have hbas_apply : ∀ s r : Fin k, bas s r = U r s := by
    intro s r
    rw [show bas s = e (Pi.basisFun ℝ (Fin k) s) from Module.Basis.map_apply _ _ _,
      Pi.basisFun_apply]
    change (Matrix.toLin' U (Pi.single s 1)) r = U r s
    simp [Matrix.toLin'_apply, Matrix.mulVec_single]
  have hmat_bas : Matrix.of bas = Uᵀ := by
    ext s r; exact hbas_apply s r
  have hvol_fund : volume (ZSpan.fundamentalDomain bas) = ENNReal.ofReal (∏ r : Fin k, lam r) := by
    rw [ZSpan.volume_fundamentalDomain bas, hmat_bas, Matrix.det_transpose, hU_det,
      abs_of_pos (Finset.prod_pos fun r _ ↦ hlam_pos r)]
  -- Apply Minkowski's convex body theorem to the open cube `(-M_ε, M_ε)^k` for arbitrary `ε > 0`.
  have hP_pos : 0 < ∏ r : Fin k, lam r := Finset.prod_pos fun r _ ↦ hlam_pos r
  have hmain_eps : ∀ ε : ℝ, 0 < ε →
      ‖gramSchmidt ℝ b ⟨i, by omega⟩‖ ^ (2 * k) ≤
        (k : ℝ) ^ k * (1 + ε) ^ (2 * k) * ∏ r : Fin k, (lam r) ^ 2 := by
    intro ε hε
    let M : ℝ := (1 + ε) * (∏ r : Fin k, lam r) ^ ((k : ℝ)⁻¹)
    have hM_pos : 0 < M := mul_pos (by linarith) (Real.rpow_pos_of_pos hP_pos _)
    have hMk : M ^ k = (1 + ε) ^ k * ∏ r : Fin k, lam r := by
      dsimp only [M]
      rw [mul_pow, ← Real.rpow_natCast ((∏ r : Fin k, lam r) ^ ((k : ℝ)⁻¹)) k,
        ← Real.rpow_mul (le_of_lt hP_pos), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one]
    let cube : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-M) M
    have hsymm : ∀ x ∈ cube, -x ∈ cube := by
      intro x hx r _
      have hxr := hx r (Set.mem_univ r)
      simp only [Pi.neg_apply, Set.mem_Ioo] at hxr ⊢
      exact ⟨by linarith [hxr.2], by linarith [hxr.1]⟩
    have hconv : Convex ℝ cube := convex_pi fun _ _ ↦ convex_Ioo (-M) M
    have hvol_cube : volume cube = ENNReal.ofReal ((2 * M) ^ k) := by
      rw [MeasureTheory.volume_pi_pi]
      simp_rw [Real.volume_Ioo]
      have hsub : M - -M = 2 * M := by ring
      simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by linarith)]
    have hstrict : volume (ZSpan.fundamentalDomain bas) * 2 ^ Module.finrank ℝ (Fin k → ℝ) <
        volume cube := by
      rw [hvol_fund, hvol_cube, Module.finrank_pi_fintype]
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      have h2eq : (2 : ENNReal) ^ k = ENNReal.ofReal ((2 : ℝ) ^ k) := by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp
      rw [h2eq, ← ENNReal.ofReal_mul (le_of_lt hP_pos)]
      refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
      have h1eps : (1 : ℝ) < (1 + ε) ^ k := one_lt_pow₀ (by linarith) (by omega)
      rw [mul_pow, hMk]
      have h2P : 0 < (2 : ℝ) ^ k * ∏ r : Fin k, lam r :=
        mul_pos (pow_pos (by norm_num) k) hP_pos
      nlinarith
    have : Countable ↥(Submodule.span ℤ (Set.range bas)).toAddSubgroup := by
      have hsurj : Function.Surjective (fun w : Fin k → ℤ ↦
          (⟨∑ s : Fin k, w s • bas s, Submodule.sum_mem _ fun s _ ↦
            Submodule.smul_mem _ (w s) (Submodule.subset_span ⟨s, rfl⟩)⟩ :
            ↥(Submodule.span ℤ (Set.range bas)).toAddSubgroup)) := by
        rintro ⟨x, hx⟩
        obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
        exact ⟨w, Subtype.ext hw⟩
      exact hsurj.countable
    have hfund := ZSpan.isAddFundamentalDomain' bas (volume : Measure (Fin k → ℝ))
    obtain ⟨⟨x, hx_mem⟩, hx_ne, hx_cube⟩ :=
      MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
        hfund hsymm hconv hstrict
    have hx_ne0 : x ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
    -- Express `x` as an integer linear combination of `bas`.
    have hx_span : x ∈ Submodule.span ℤ (Set.range bas) := hx_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
    obtain ⟨w, hw_eq⟩ := hx_span
    have hw_ne : ∃ s : Fin k, w s ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx_ne0
      rw [← hw_eq]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [hall s]; simp
    -- Embed `w` into `Fin n → ℤ` supported on `[i, j)`.
    let z : Fin n → ℤ := fun t ↦
      if h : i ≤ t.val ∧ t.val < j then w ⟨t.val - i, by omega⟩ else 0
    have hz_supp : ∃ s : Fin n, ⟨i, by omega⟩ ≤ s ∧ z s ≠ 0 := by
      obtain ⟨s, hs⟩ := hw_ne
      refine ⟨⟨i + s.val, by omega⟩, Fin.le_def.mpr (by dsimp only; omega), ?_⟩
      have hcond : i ≤ i + s.val ∧ i + s.val < j := ⟨by omega, by omega⟩
      have hval : (⟨i + s.val - i, by omega⟩ : Fin k) = s := by ext; dsimp only; omega
      simpa [z, hcond, hval] using hs
    -- Show `projNormSq b i z = ∑ r : Fin k, (x r) ^ 2`.
    have hcoord_eq : ∀ r : Fin k,
        projCoordR b (fun t ↦ (z t : ℝ)) ⟨i + r.val, by omega⟩ * lam r = x r := by
      intro r
      rw [← hw_eq, Finset.sum_apply]
      have hterm : ∀ s : Fin k, (w s • bas s) r = U r s * (w s : ℝ) := fun s ↦ by
        rw [Pi.smul_apply, zsmul_eq_mul, hbas_apply, mul_comm]
      simp_rw [hterm]
      unfold projCoordR
      rw [add_mul, Finset.sum_mul]
      have hzr : (z ⟨i + r.val, by omega⟩ : ℝ) * lam r = U r r * (w r : ℝ) := by
        have hcond : i ≤ i + r.val ∧ i + r.val < j := ⟨by omega, by omega⟩
        simp [z, hcond, U, mul_comm]
      rw [hzr]
      -- Split `∑ s : Fin k, U r s * w s` into `s = r` and `s > r` (since `U r s = 0` for `s < r`).
      have hsum_k : ∑ s : Fin k, U r s * (w s : ℝ) =
          U r r * (w r : ℝ) + ∑ s ∈ Finset.Ioi r, U r s * (w s : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        congr 1
        refine (Finset.sum_subset (fun s hs ↦ Finset.mem_erase.mpr
          ⟨ne_of_gt (Finset.mem_Ioi.mp hs), Finset.mem_univ s⟩) ?_).symm
        intro s hs hnot
        have hne : s ≠ r := (Finset.mem_erase.mp hs).1
        have hlt : s < r := lt_of_le_of_ne (not_lt.mp (by simpa [Finset.mem_Ioi] using hnot)) hne
        rw [hU_ut hlt, zero_mul]
      rw [hsum_k]
      congr 1
      -- Biject `t ∈ Ioi ⟨i + r, _⟩` with `t < j` against `s ∈ Ioi r`.
      refine Finset.sum_bij_ne_zero (fun t _ hne0 ↦ ⟨t.val - i, by
          have hltj : t.val < j := by
            by_contra hge
            have hzt : z t = 0 := by simp [z, show ¬ (i ≤ t.val ∧ t.val < j) by omega]
            exact hne0 (by simp [hzt])
          omega⟩) ?_ ?_ ?_ ?_
      · intro t ht hne0
        have htgt : i + r.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        have hltj : t.val < j := by
          by_contra hge
          have hzt : z t = 0 := by simp [z, show ¬ (i ≤ t.val ∧ t.val < j) by omega]
          exact hne0 (by simp [hzt])
        exact Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp only; omega))
      · intro t₁ ht₁ h1 t₂ ht₂ h2 heq
        have ht1 : i + r.val < t₁.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht₁)
        have ht2 : i + r.val < t₂.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht₂)
        simp only [Fin.mk.injEq] at heq
        ext; omega
      · intro s hs hne0
        refine ⟨⟨i + s.val, by omega⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by
          have := Fin.lt_def.mp (Finset.mem_Ioi.mp hs); dsimp only; omega)), ?_, ?_⟩
        · have hcond : i ≤ i + s.val ∧ i + s.val < j := ⟨by omega, by omega⟩
          have hidx : (⟨i + s.val - i, by omega⟩ : Fin k) = s := by ext; dsimp only; omega
          have hlt : r < s := Finset.mem_Ioi.mp hs
          intro hzero
          apply hne0
          simp only [U, Matrix.of_apply, hlt, ↓reduceIte]
          have htmp : gramSchmidtCoeff ℝ b ⟨i + s.val, by omega⟩ ⟨i + r.val, by omega⟩ *
              (w s : ℝ) * lam r = 0 := by simpa [z, hcond, hidx] using hzero
          linarith
        · ext; dsimp only; omega
      · intro t ht hne0
        have hltj : t.val < j := by
          by_contra hge
          have hzt : z t = 0 := by simp [z, show ¬ (i ≤ t.val ∧ t.val < j) by omega]
          exact hne0 (by simp [hzt])
        have htgt : i + r.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        have hcond : i ≤ t.val ∧ t.val < j := ⟨by omega, hltj⟩
        have hrs : r < (⟨t.val - i, by omega⟩ : Fin k) := Fin.lt_def.mpr (by dsimp only; omega)
        have ht_eq : (⟨i + (t.val - i), by omega⟩ : Fin n) = t := by ext; dsimp only; omega
        have hzt : z t = w ⟨t.val - i, by omega⟩ := by simp [z, hcond]
        simp only [hzt, U, Matrix.of_apply, hrs, ↓reduceIte, ht_eq]
        ring
    -- Every index `t ≥ j` has `projCoordR b z t = 0`.
    have hcoord_ge_j : ∀ t : Fin n, j ≤ t.val → projCoordR b (fun s ↦ (z s : ℝ)) t = 0 := by
      intro t ht
      unfold projCoordR
      have hzt : z t = 0 := by simp [z, show ¬ (i ≤ t.val ∧ t.val < j) by omega]
      have hsum : ∑ s ∈ Finset.Ioi t, gramSchmidtCoeff ℝ b s t * (z s : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsj : j ≤ s.val := le_trans ht (le_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hs)))
        have hzs : z s = 0 := by simp [z, show ¬ (i ≤ s.val ∧ s.val < j) by omega]
        simp [hzs]
      simp [hzt, hsum]
    have hproj_eq : projNormSq b i z = ∑ r : Fin k, (x r) ^ 2 := by
      unfold projNormSq projNormSqR
      refine Finset.sum_bij_ne_zero (fun t _ hne0 ↦ ⟨t.val - i, by
          have hltj : t.val < j := by
            by_contra hge
            exact hne0 (by rw [hcoord_ge_j t (not_lt.mp hge)]; simp)
          omega⟩) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro t₁ ht₁ _ t₂ ht₂ _ heq
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        simp only [Fin.mk.injEq] at heq; ext; omega
      · intro r _ hxr_ne
        refine ⟨⟨i + r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; omega⟩, ?_,
          by ext; dsimp only; omega⟩
        intro hzero
        apply hxr_ne
        rw [← hcoord_eq r, mul_pow]
        exact hzero
      · intro t ht hne0
        have h1 := (Finset.mem_filter.mp ht).2
        have hltj : t.val < j := by
          by_contra hge
          exact hne0 (by rw [hcoord_ge_j t (not_lt.mp hge)]; simp)
        have ht_eq : (⟨i + (t.val - i), by omega⟩ : Fin n) = t := by ext; dsimp only; omega
        rw [← hcoord_eq ⟨t.val - i, by omega⟩, mul_pow]
        simp only [lam, ht_eq]
    have hle_kM : ‖gramSchmidt ℝ b ⟨i, by omega⟩‖ ^ 2 ≤ (k : ℝ) * M ^ 2 := by
      have h1 := hshort ⟨i, by omega⟩ hi z hz_supp
      rw [hproj_eq] at h1
      have h2 : ∑ r : Fin k, (x r) ^ 2 ≤ ∑ _r : Fin k, M ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hxr := hx_cube r (Set.mem_univ r)
        nlinarith [hxr.1, hxr.2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      exact h1.trans h2
    calc ‖gramSchmidt ℝ b ⟨i, by omega⟩‖ ^ (2 * k)
        = (‖gramSchmidt ℝ b ⟨i, by omega⟩‖ ^ 2) ^ k := by rw [pow_mul]
      _ ≤ ((k : ℝ) * M ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) hle_kM k
      _ = (k : ℝ) ^ k * (M ^ k) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]
      _ = (k : ℝ) ^ k * ((1 + ε) ^ k * ∏ r : Fin k, lam r) ^ 2 := by rw [hMk]
      _ = (k : ℝ) ^ k * (1 + ε) ^ (2 * k) * ∏ r : Fin k, (lam r) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, Finset.prod_pow]; ring
  -- Take `ε → 0⁺` via a contradiction argument (`by_contra` + Bernoulli-free continuity of `(1 +
  -- ε)^(2k)`).
  by_contra hgt
  push Not at hgt
  set A : ℝ := ‖gramSchmidt ℝ b ⟨i, by omega⟩‖ ^ (2 * k)
  set B : ℝ := (k : ℝ) ^ k * ∏ r : Fin k, (lam r) ^ 2
  have hB_pos : 0 < B := mul_pos (pow_pos (Nat.cast_pos.mpr hk_pos) k)
    (Finset.prod_pos fun r _ ↦ sq_pos_of_pos (hlam_pos r))
  -- Choose `ε > 0` small enough that `(1 + ε) ^ (2 * k) < A / B`.
  let δ : ℝ := (A - B) / (B * (3 ^ (2 * k)))
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hpow_le : ∀ m : ℕ, (1 + ε) ^ m ≤ 1 + (3 : ℝ) ^ m * ε := by
    intro m
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have h1 : (1 + ε) ^ (m + 1) = (1 + ε) ^ m * (1 + ε) := pow_succ _ _
      rw [h1]
      have hmul : (1 + ε) ^ m * (1 + ε) ≤ (1 + (3 : ℝ) ^ m * ε) * (1 + ε) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hsq : ε * ε ≤ ε := by nlinarith
      have hprod : (3 : ℝ) ^ m * (ε * ε) ≤ (3 : ℝ) ^ m * ε :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have hsucc : (3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ m * 3 := pow_succ _ _
      nlinarith
  have hε_bound : (1 + ε) ^ (2 * k) < A / B := by
    have h1 := hpow_le (2 * k)
    have hε_le : ε ≤ δ / 2 := min_le_right _ _
    have h2 : (3 : ℝ) ^ (2 * k) * ε ≤ (A - B) / (2 * B) := by
      have htmp : (3 : ℝ) ^ (2 * k) * (δ / 2) = (A - B) / (2 * B) := by
        dsimp only [δ]; field_simp [ne_of_gt hB_pos]
      have := mul_le_mul_of_nonneg_left hε_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * k))
      linarith
    have hAB : 1 + (A - B) / (2 * B) < A / B := by
      have : A / B - (1 + (A - B) / (2 * B)) = (A - B) / (2 * B) := by
        field_simp [ne_of_gt hB_pos]; ring
      have hpos : 0 < (A - B) / (2 * B) := div_pos (by linarith) (by linarith)
      linarith
    linarith
  have hcontra := hmain_eps ε hε_pos
  have hstrict : B * (1 + ε) ^ (2 * k) < A := by
    have := mul_lt_mul_of_pos_left hε_bound hB_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hB_pos)] at this
  have hcontra' : A ≤ B * (1 + ε) ^ (2 * k) := by
    dsimp only [A, B]; linarith
  linarith

end HKZMinkowski

section SphereRadiusAndBoxProduct

/-- Nonnegative integer floor of a rational number (`0` when `q ≤ 0`). -/
@[expose] def ratFloorNat (q : ℚ) : ℕ :=
  if decide (q ≤ 0) then 0 else q.num.toNat / q.den

/-- `ratFloorNat q` satisfies `(ratFloorNat q : ℝ) ≤ (q : ℝ) < (ratFloorNat q : ℝ) + 1` for
`0 ≤ q`. -/
theorem ratFloorNat_spec {q : ℚ} (hq : 0 ≤ q) :
    ((ratFloorNat q : ℕ) : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < ((ratFloorNat q : ℕ) : ℝ) + 1 := by
  unfold ratFloorNat
  by_cases hq0 : q ≤ 0
  · have heq : q = 0 := le_antisymm hq0 hq
    subst heq; simp
  · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr (lt_of_not_ge hq0)
    have hden_pos : 0 < q.den := q.den_pos
    have hnum_eq : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hqR : (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / ((q.den : ℕ) : ℝ) := by
      have h1 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
        rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
      rw [h1, ← hnum_eq]; push_cast; rfl
    have hdenR : (0 : ℝ) < ((q.den : ℕ) : ℝ) := Nat.cast_pos.mpr hden_pos
    have hdiv_le : q.num.toNat / q.den * q.den ≤ q.num.toNat := Nat.div_mul_le_self _ _
    have hdiv_lt : q.num.toNat < (q.num.toNat / q.den + 1) * q.den := by
      have hmod := Nat.mod_lt q.num.toNat hden_pos
      have heq := Nat.div_add_mod q.num.toNat q.den
      nlinarith
    rw [hqR, le_div_iff₀ hdenR, div_lt_iff₀ hdenR]
    constructor <;> exact_mod_cast (by first | exact hdiv_le | exact hdiv_lt)

/-- Computable mixed-radix enumeration half-width around `ratRound(center)` for squared radius
`Rsq` and squared Gram–Schmidt norm `lamSq`. Returns `0` whenever `4 * Rsq < lamSq` (forcing a
single integer coordinate `N_s = 1`). -/
@[expose] def sphereRadius (Rsq lamSq : ℚ) : ℕ :=
  if decide (lamSq ≤ 0) || decide (4 * Rsq < lamSq) then 0
  else Nat.sqrt (ratFloorNat (Rsq / lamSq)) + 1

/-- Soundness of `sphereRadius`: any integer `z` with `(z - center)² * lamSq ≤ Rsq` lies within
`sphereRadius Rsq lamSq` of `ratRound center`. -/
theorem sphereRadius_sound {Rsq lamSq center : ℚ} (hR : 0 ≤ Rsq) (hlam : 0 < lamSq) {z : ℤ}
    (hdist : ((z : ℝ) - (center : ℝ)) ^ 2 * (lamSq : ℝ) ≤ (Rsq : ℝ)) :
    |z - ratRound center| ≤ (sphereRadius Rsq lamSq : ℤ) := by
  have hlamR : (0 : ℝ) < (lamSq : ℝ) := by exact_mod_cast hlam
  have hRR : (0 : ℝ) ≤ (Rsq : ℝ) := by exact_mod_cast hR
  have hround := abs_sub_ratRound_le center
  have hq_nn : 0 ≤ Rsq / lamSq := div_nonneg hR (le_of_lt hlam)
  have hsq_le : ((z : ℝ) - (center : ℝ)) ^ 2 ≤ ((Rsq / lamSq : ℚ) : ℝ) := by
    rw [Rat.cast_div, le_div_iff₀ hlamR]; exact hdist
  have hdiff_le : |(z : ℝ) - (center : ℝ)| ≤ Real.sqrt ((Rsq / lamSq : ℚ) : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
  have htri : |((z - ratRound center : ℤ) : ℝ)| ≤ Real.sqrt ((Rsq / lamSq : ℚ) : ℝ) + 1 / 2 := by
    have heq : ((z - ratRound center : ℤ) : ℝ) =
        ((z : ℝ) - (center : ℝ)) + ((center : ℝ) - (ratRound center : ℝ)) := by push_cast; ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add hdiff_le hround)
  unfold sphereRadius
  have hnotle : ¬ lamSq ≤ 0 := not_le.mpr hlam
  by_cases hsmall : 4 * Rsq < lamSq
  · simp only [hnotle, hsmall, decide_false, decide_true, Bool.false_or, ↓reduceIte, Nat.cast_zero]
    have h4R : 4 * (Rsq : ℝ) < (lamSq : ℝ) := by exact_mod_cast hsmall
    have hlt_quarter : ((Rsq / lamSq : ℚ) : ℝ) < (1 / 2 : ℝ) ^ 2 := by
      rw [Rat.cast_div, div_lt_iff₀ hlamR]; linarith
    have hsqrt_lt : Real.sqrt ((Rsq / lamSq : ℚ) : ℝ) < 1 / 2 := by
      calc Real.sqrt ((Rsq / lamSq : ℚ) : ℝ) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by exact_mod_cast hq_nn) hlt_quarter
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    have habs_lt1 : |((z - ratRound center : ℤ) : ℝ)| < 1 := by linarith
    have habs_lt1Z : |z - ratRound center| < 1 := by exact_mod_cast habs_lt1
    omega
  · simp only [hnotle, hsmall, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    set fl := ratFloorNat (Rsq / lamSq)
    have hfl_lt := (ratFloorNat_spec hq_nn).2
    have hsqrt_lt : Real.sqrt ((Rsq / lamSq : ℚ) : ℝ) < ((Nat.sqrt fl + 1 : ℕ) : ℝ) := by
      have hnat : fl + 1 ≤ (Nat.sqrt fl + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt fl; nlinarith
      have hreal : (fl : ℝ) + 1 ≤ ((Nat.sqrt fl + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
      calc Real.sqrt ((Rsq / lamSq : ℚ) : ℝ)
          < Real.sqrt (((Nat.sqrt fl + 1 : ℕ) : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by exact_mod_cast hq_nn) (lt_of_lt_of_le hfl_lt hreal)
        _ = ((Nat.sqrt fl + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
    have habs_lt : |((z - ratRound center : ℤ) : ℝ)| < ((Nat.sqrt fl + 1 : ℕ) : ℝ) + 1 := by
      linarith
    have habs_ltZ : |z - ratRound center| < ((Nat.sqrt fl + 1 : ℕ) : ℤ) + 1 := by
      exact_mod_cast habs_lt
    omega

/-- When `Rsq > 0`, the diagonal radius `sphereRadius Rsq Rsq` equals `2`. -/
theorem sphereRadius_self {Rsq : ℚ} (hR : 0 < Rsq) : sphereRadius Rsq Rsq = 2 := by
  unfold sphereRadius
  have hnotle : ¬ Rsq ≤ 0 := not_le.mpr hR
  have hnotlt : ¬ 4 * Rsq < Rsq := by linarith
  simp only [hnotle, hnotlt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [div_self (ne_of_gt hR)]; decide

/-- Cardinality upper bound for one coordinate of the mixed-radix box `2 * sphereRadius + 1`. -/
theorem two_mul_sphereRadius_add_one_le {Rsq lamSq : ℚ} (hR : 0 ≤ Rsq) (hlam : 0 < lamSq) :
    (4 * Rsq < lamSq → 2 * sphereRadius Rsq lamSq + 1 = 1) ∧
    (lamSq ≤ 4 * Rsq → ((2 * sphereRadius Rsq lamSq + 1 : ℕ) : ℝ) ≤
      8 * Real.sqrt ((Rsq : ℝ) / (lamSq : ℝ))) := by
  have hnotle : ¬ lamSq ≤ 0 := not_le.mpr hlam
  constructor
  · intro hsmall
    unfold sphereRadius
    simp [hnotle, hsmall]
  · intro hge
    unfold sphereRadius
    have hnotlt : ¬ 4 * Rsq < lamSq := not_lt.mpr hge
    simp only [hnotle, hnotlt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hq_nn : 0 ≤ Rsq / lamSq := div_nonneg hR (le_of_lt hlam)
    have hfl_le := (ratFloorNat_spec hq_nn).1
    have hsqrt_le : ((Nat.sqrt (ratFloorNat (Rsq / lamSq)) : ℕ) : ℝ) ≤
        Real.sqrt ((Rsq : ℝ) / (lamSq : ℝ)) := by
      have hsq : Nat.sqrt (ratFloorNat (Rsq / lamSq)) ^ 2 ≤ ratFloorNat (Rsq / lamSq) := by
        simpa [sq] using Nat.sqrt_le (ratFloorNat (Rsq / lamSq))
      have hsqR : ((Nat.sqrt (ratFloorNat (Rsq / lamSq)) : ℕ) : ℝ) ^ 2 ≤
          ((ratFloorNat (Rsq / lamSq) : ℕ) : ℝ) := by exact_mod_cast hsq
      rw [Rat.cast_div] at hfl_le
      calc ((Nat.sqrt (ratFloorNat (Rsq / lamSq)) : ℕ) : ℝ)
          = Real.sqrt (((Nat.sqrt (ratFloorNat (Rsq / lamSq)) : ℕ) : ℝ) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((Rsq : ℝ) / (lamSq : ℝ)) := Real.sqrt_le_sqrt (hsqR.trans hfl_le)
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt ((Rsq : ℝ) / (lamSq : ℝ)) := by
      have hlamR : (0 : ℝ) < (lamSq : ℝ) := by exact_mod_cast hlam
      have hgeR : (lamSq : ℝ) ≤ 4 * (Rsq : ℝ) := by exact_mod_cast hge
      have hq : (1 / 2 : ℝ) ^ 2 ≤ (Rsq : ℝ) / (lamSq : ℝ) := by
        rw [le_div_iff₀ hlamR]; linarith
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((Rsq : ℝ) / (lamSq : ℝ)) := Real.sqrt_le_sqrt hq
    push_cast; linarith

/-- **Unified suffix box-product bound for HKZ bases**: given positive squared Gram–Schmidt norms
`lamSq : Fin k → ℚ` satisfying the Minkowski sub-interval inequality on every `[i, j) ⊆ [0, k)`
and any `Rsq ≥ 0`, the total number of grid points in the mixed-radix box satisfies
`∏ s : Fin k, (2 * sphereRadius Rsq (lamSq s) + 1) ≤ (8 * √k * max 1 √(Rsq / lamSq 0)) ^ k`. -/
theorem hkz_box_prod_le {k : ℕ} (hk : 0 < k) (lamSq : Fin k → ℚ) (hlam : ∀ s, 0 < lamSq s)
    (hmink : ∀ i j : ℕ, ∀ hij : i < j, ∀ hj : j ≤ k,
      ((lamSq ⟨i, by omega⟩ : ℚ) : ℝ) ^ (j - i) ≤
        ((j - i : ℕ) : ℝ) ^ (j - i) *
          ∏ r : Fin (j - i), ((lamSq ⟨i + r.val, by omega⟩ : ℚ) : ℝ))
    {Rsq : ℚ} (hR : 0 ≤ Rsq) :
    ((∏ s : Fin k, (2 * sphereRadius Rsq (lamSq s) + 1) : ℕ) : ℝ) ≤
      (8 * Real.sqrt k * max 1 (Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ)))) ^ k := by
  -- Prove by strong induction on `k` (for general `k` with `0 < k`).
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let lam : Fin k → ℝ := fun s ↦ Real.sqrt (lamSq s : ℝ)
    have hlamR_pos : ∀ s, 0 < (lamSq s : ℝ) := fun s ↦ by exact_mod_cast hlam s
    have hlam_pos : ∀ s, 0 < lam s := fun s ↦ Real.sqrt_pos.mpr (hlamR_pos s)
    have hRR : (0 : ℝ) ≤ (Rsq : ℝ) := by exact_mod_cast hR
    let R : ℝ := Real.sqrt (Rsq : ℝ)
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    have hratio : ∀ s, Real.sqrt ((Rsq : ℝ) / (lamSq s : ℝ)) = R / lam s := fun s ↦
      Real.sqrt_div hRR _
    -- Minkowski in unsquared form: `(lam i)^m ≤ (√m)^m * ∏_{r < m} lam (i + r)`.
    have hmink_sqrt : ∀ i j : ℕ, ∀ hij : i < j, ∀ hj : j ≤ k,
        (lam ⟨i, by omega⟩) ^ (j - i) ≤
          (Real.sqrt (j - i : ℕ)) ^ (j - i) *
            ∏ r : Fin (j - i), lam ⟨i + r.val, by omega⟩ := by
      intro i j hij hj
      have hsq := hmink i j hij hj
      have hlhs : ((lam ⟨i, by omega⟩) ^ (j - i)) ^ 2 =
          ((lamSq ⟨i, by omega⟩ : ℚ) : ℝ) ^ (j - i) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (le_of_lt (hlamR_pos _))]
      have hrhs : ((Real.sqrt (j - i : ℕ)) ^ (j - i) *
            ∏ r : Fin (j - i), lam ⟨i + r.val, by omega⟩) ^ 2 =
          ((j - i : ℕ) : ℝ) ^ (j - i) *
            ∏ r : Fin (j - i), ((lamSq ⟨i + r.val, by omega⟩ : ℚ) : ℝ) := by
        rw [mul_pow, ← pow_mul, mul_comm (j - i) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _),
          ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun r _ ↦ Real.sq_sqrt (le_of_lt (hlamR_pos _))
      have hnn : 0 ≤ (Real.sqrt (j - i : ℕ)) ^ (j - i) *
          ∏ r : Fin (j - i), lam ⟨i + r.val, by omega⟩ :=
        mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
          (Finset.prod_nonneg fun r _ ↦ le_of_lt (hlam_pos _))
      have hsq' : ((lam ⟨i, by omega⟩) ^ (j - i)) ^ 2 ≤
          ((Real.sqrt (j - i : ℕ)) ^ (j - i) *
            ∏ r : Fin (j - i), lam ⟨i + r.val, by omega⟩) ^ 2 := by
        rw [hlhs, hrhs]; exact hsq
      nlinarith [pow_nonneg (le_of_lt (hlam_pos ⟨i, by omega⟩)) (j - i)]
    let B : ℝ := 8 * Real.sqrt k * max 1 (Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ)))
    have hB_pos : 0 < B := by
      have hkR : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
      have hmax : (1 : ℝ) ≤ max 1 (Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ))) := le_max_left _ _
      positivity
    by_cases hbig : ∃ s : Fin k, 4 * Rsq < lamSq s
    · -- Case B: split at the largest index `i₀` with `4 * Rsq < lamSq i₀`.
      let S : Finset (Fin k) := Finset.univ.filter fun s ↦ 4 * Rsq < lamSq s
      have hS : S.Nonempty := by
        obtain ⟨s, hs⟩ := hbig
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
      let i₀ : Fin k := S.max' hS
      have hi₀_big : 4 * Rsq < lamSq i₀ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hafter_le : ∀ s : Fin k, i₀ < s → lamSq s ≤ 4 * Rsq := by
        intro s hs
        by_contra hlt
        push Not at hlt
        have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt⟩
        exact not_lt_of_ge (Finset.le_max' S s hsS) hs
      -- Bound the suffix `s ≥ i₀` using `N_{i₀} = 1`, `N_s ≤ 4 * lam i₀ / lam s` for `s > i₀`,
      -- and Minkowski on `[i₀, k)`.
      let m := k - i₀.val
      have hm_pos : 0 < m := by omega
      have hR_lt_half : 2 * R < lam i₀ := by
        have h4R : 4 * (Rsq : ℝ) < (lamSq i₀ : ℝ) := by exact_mod_cast hi₀_big
        have hsq : (2 * R) ^ 2 < (lam i₀) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hRR, Real.sq_sqrt (le_of_lt (hlamR_pos i₀))]; linarith
        nlinarith [hlam_pos i₀]
      have hsuffix :
          ((∏ r : Fin m, (2 * sphereRadius Rsq (lamSq ⟨i₀.val + r.val, by omega⟩) + 1) : ℕ) : ℝ) ≤
            B ^ m := by
        rw [Nat.cast_prod]
        have hprod_le :
            ∏ r : Fin m, ((2 * sphereRadius Rsq (lamSq ⟨i₀.val + r.val, by omega⟩) + 1 : ℕ) : ℝ) ≤
              ∏ r : Fin m, (4 * lam i₀ / lam ⟨i₀.val + r.val, by omega⟩) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun r _ ↦ ?_
          by_cases hr0 : r.val = 0
          · have hfin : (⟨i₀.val + r.val, by omega⟩ : Fin k) = i₀ := by ext; dsimp only; omega
            rw [hfin, (two_mul_sphereRadius_add_one_le hR (hlam i₀)).1 hi₀_big]
            rw [mul_div_cancel_right₀ _ (ne_of_gt (hlam_pos i₀))]; norm_num
          · have hgt : i₀ < ⟨i₀.val + r.val, by omega⟩ := Fin.lt_def.mpr (by dsimp only; omega)
            have hle := (two_mul_sphereRadius_add_one_le hR (hlam _)).2 (hafter_le _ hgt)
            rw [hratio] at hle
            have h1 : 8 * (R / lam ⟨i₀.val + r.val, by omega⟩) ≤
                4 * lam i₀ / lam ⟨i₀.val + r.val, by omega⟩ := by
              rw [show 8 * (R / lam ⟨i₀.val + r.val, by omega⟩) =
                (8 * R) / lam ⟨i₀.val + r.val, by omega⟩ by ring]
              exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (hlam_pos _))
            exact hle.trans h1
        have hprod_eq : ∏ r : Fin m, (4 * lam i₀ / lam ⟨i₀.val + r.val, by omega⟩) =
            (4 * lam i₀) ^ m / ∏ r : Fin m, lam ⟨i₀.val + r.val, by omega⟩ := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hmink_i₀ := hmink_sqrt i₀.val k i₀.isLt le_rfl
        have hfin0 : (⟨i₀.val, by omega⟩ : Fin k) = i₀ := by ext; rfl
        rw [hfin0] at hmink_i₀
        have hden_pos : 0 < ∏ r : Fin m, lam ⟨i₀.val + r.val, by omega⟩ :=
          Finset.prod_pos fun r _ ↦ hlam_pos _
        have hquot : (4 * lam i₀) ^ m / ∏ r : Fin m, lam ⟨i₀.val + r.val, by omega⟩ ≤
            (4 * Real.sqrt m) ^ m := by
          rw [div_le_iff₀ hden_pos, mul_pow, mul_pow]
          calc (4 : ℝ) ^ m * lam i₀ ^ m
              ≤ (4 : ℝ) ^ m * ((Real.sqrt m) ^ m * ∏ r : Fin m, lam ⟨i₀.val + r.val, by omega⟩) :=
                mul_le_mul_of_nonneg_left hmink_i₀ (by positivity)
            _ = (4 : ℝ) ^ m * (Real.sqrt m) ^ m * ∏ r : Fin m, lam ⟨i₀.val + r.val, by omega⟩ := by
                ring
        have h4m_le_B : 4 * Real.sqrt m ≤ B := by
          have hsqrt_le : Real.sqrt m ≤ Real.sqrt k :=
            Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
          have hmax1 : (1 : ℝ) ≤ max 1 (Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ))) :=
            le_max_left _ _
          dsimp only [B]
          nlinarith [Real.sqrt_nonneg k]
        calc _ ≤ (4 * lam i₀) ^ m / ∏ r : Fin m, lam ⟨i₀.val + r.val, by omega⟩ := by
              rw [← hprod_eq]; exact hprod_le
          _ ≤ (4 * Real.sqrt m) ^ m := hquot
          _ ≤ B ^ m := pow_le_pow_left₀ (by positivity) h4m_le_B m
      -- Bound the prefix `s < i₀` using the strong IH (or `1` if `i₀.val = 0`).
      have hprefix :
          ((∏ r : Fin i₀.val, (2 * sphereRadius Rsq (lamSq ⟨r.val, by omega⟩) + 1) : ℕ) : ℝ) ≤
            B ^ i₀.val := by
        by_cases hi0 : i₀.val = 0
        · simp [hi0]
        · have hi0_pos : 0 < i₀.val := Nat.pos_of_ne_zero hi0
          have hih := ih i₀.val i₀.isLt hi0_pos (fun r ↦ lamSq ⟨r.val, by omega⟩)
            (fun r ↦ hlam _) (fun a b hab hb ↦ hmink a b hab (le_trans hb (le_of_lt i₀.isLt)))
          have hBsub_le :
              8 * Real.sqrt i₀.val * max 1 (Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ))) ≤ B := by
            have hsqrt_le : Real.sqrt i₀.val ≤ Real.sqrt k :=
              Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_of_lt i₀.isLt))
            have hmax_nn : 0 ≤ max 1 (Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ))) :=
              le_trans (by norm_num) (le_max_left _ _)
            dsimp only [B]; nlinarith
          exact hih.trans (pow_le_pow_left₀ (by positivity) hBsub_le i₀.val)
      -- Combine prefix and suffix products.
      have hprod_split :
          (∏ s : Fin k, (2 * sphereRadius Rsq (lamSq s) + 1)) =
            (∏ r : Fin i₀.val, (2 * sphereRadius Rsq (lamSq ⟨r.val, by omega⟩) + 1)) *
              (∏ r : Fin m, (2 * sphereRadius Rsq (lamSq ⟨i₀.val + r.val, by omega⟩) + 1)) := by
        have hcomp : Finset.univ.filter (fun s : Fin k ↦ ¬ s.val < i₀.val) =
            Finset.univ.filter (fun s : Fin k ↦ i₀.val ≤ s.val) := by
          ext s; simp
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin k ↦ s.val < i₀.val),
          hcomp]
        congr 1
        · refine Finset.prod_bij (fun s hs ↦ ⟨s.val, (Finset.mem_filter.mp hs).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
            (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩,
              by ext; rfl⟩)
            (fun _ _ ↦ rfl)
        · refine Finset.prod_bij (fun s hs ↦ ⟨s.val - i₀.val, by
              have := (Finset.mem_filter.mp hs).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a ha b hb h ↦ by
              have h1 := (Finset.mem_filter.mp ha).2
              have h2 := (Finset.mem_filter.mp hb).2
              simp only [Fin.mk.injEq] at h; ext; omega)
            (fun r _ ↦ ⟨⟨i₀.val + r.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              by ext; dsimp only; omega⟩)
            (fun s hs ↦ by
              have h1 := (Finset.mem_filter.mp hs).2
              have heq : (⟨i₀.val + (s.val - i₀.val), by omega⟩ : Fin k) = s := by
                ext; dsimp only; omega
              rw [heq])
      rw [hprod_split, Nat.cast_mul]
      calc _ ≤ B ^ i₀.val * B ^ m := mul_le_mul hprefix hsuffix (Nat.cast_nonneg _) (by positivity)
        _ = B ^ (i₀.val + m) := (pow_add B i₀.val m).symm
        _ = B ^ k := by congr 1; omega
    · -- Case A: every `s : Fin k` satisfies `lamSq s ≤ 4 * Rsq`.
      push Not at hbig
      rw [Nat.cast_prod]
      have hprod_le :
          ∏ s : Fin k, ((2 * sphereRadius Rsq (lamSq s) + 1 : ℕ) : ℝ) ≤
            ∏ s : Fin k, (8 * R / lam s) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun s _ ↦ ?_
        have hle := (two_mul_sphereRadius_add_one_le hR (hlam s)).2 (hbig s)
        rw [hratio] at hle; linarith [show 8 * (R / lam s) = 8 * R / lam s by ring]
      have hprod_eq : ∏ s : Fin k, (8 * R / lam s) = (8 * R) ^ k / ∏ s : Fin k, lam s := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hmink0 := hmink_sqrt 0 k hk le_rfl
      simp only [Nat.sub_zero, Nat.zero_add] at hmink0
      have hden_pos : 0 < ∏ s : Fin k, lam s := Finset.prod_pos fun s _ ↦ hlam_pos s
      have hlam0_pos : 0 < lam ⟨0, hk⟩ := hlam_pos ⟨0, hk⟩
      have hquot : (8 * R) ^ k / ∏ s : Fin k, lam s ≤
        (8 * Real.sqrt k * (R / lam ⟨0, hk⟩)) ^ k := by
        rw [div_le_iff₀ hden_pos]
        have h1 : (8 * Real.sqrt k * (R / lam ⟨0, hk⟩)) ^ k * (lam ⟨0, hk⟩) ^ k =
            (8 * R) ^ k * (Real.sqrt k) ^ k := by
          rw [← mul_pow]
          have heq : 8 * Real.sqrt k * (R / lam ⟨0, hk⟩) * lam ⟨0, hk⟩ =
              8 * R * Real.sqrt k := by
            field_simp [ne_of_gt hlam0_pos]
          rw [heq, mul_pow]
        have hstep : (8 * R) ^ k * (lam ⟨0, hk⟩) ^ k ≤
            (8 * R) ^ k * ((Real.sqrt k) ^ k * ∏ s : Fin k, lam s) :=
          mul_le_mul_of_nonneg_left (by
            convert hmink0 using 2) (by positivity)
        have hpos_pow : 0 < (lam ⟨0, hk⟩) ^ k := pow_pos hlam0_pos k
        nlinarith
      have hle_B : 8 * Real.sqrt k * (R / lam ⟨0, hk⟩) ≤ B := by
        dsimp only [B]; rw [hratio]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      calc _ ≤ (8 * R) ^ k / ∏ s : Fin k, lam s := by rw [← hprod_eq]; exact hprod_le
        _ ≤ (8 * Real.sqrt k * (R / lam ⟨0, hk⟩)) ^ k := hquot
        _ ≤ B ^ k := pow_le_pow_left₀ (by positivity) hle_B k

/-- Natural-number corollary of `hkz_box_prod_le`: if `Rsq ≤ C² * lamSq 0` (`1 ≤ C`), then
`∏ s : Fin k, (2 * sphereRadius Rsq (lamSq s) + 1) ≤ (8 * C * k) ^ k`. -/
theorem hkz_box_prod_le_nat {k C : ℕ} (hk : 0 < k) (hC : 1 ≤ C) (lamSq : Fin k → ℚ)
    (hlam : ∀ s, 0 < lamSq s)
    (hmink : ∀ i j : ℕ, ∀ hij : i < j, ∀ hj : j ≤ k,
      ((lamSq ⟨i, by omega⟩ : ℚ) : ℝ) ^ (j - i) ≤
        ((j - i : ℕ) : ℝ) ^ (j - i) *
          ∏ r : Fin (j - i), ((lamSq ⟨i + r.val, by omega⟩ : ℚ) : ℝ))
    {Rsq : ℚ} (hR : 0 ≤ Rsq) (hRC : Rsq ≤ ((C : ℚ) ^ 2) * lamSq ⟨0, hk⟩) :
    ∏ s : Fin k, (2 * sphereRadius Rsq (lamSq s) + 1) ≤ (8 * C * k) ^ k := by
  have hreal := hkz_box_prod_le hk lamSq hlam hmink hR
  have hlam0 : (0 : ℝ) < (lamSq ⟨0, hk⟩ : ℝ) := by exact_mod_cast hlam ⟨0, hk⟩
  have hratio_le : Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ)) ≤ (C : ℝ) := by
    have hq : (Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ) ≤ (C : ℝ) ^ 2 := by
      rw [div_le_iff₀ hlam0]
      exact_mod_cast hRC
    calc Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ))
        ≤ Real.sqrt ((C : ℝ) ^ 2) := Real.sqrt_le_sqrt hq
      _ = (C : ℝ) := Real.sqrt_sq (Nat.cast_nonneg C)
  have hmax_le : max 1 (Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ))) ≤ (C : ℝ) :=
    max_le (by exact_mod_cast hC) hratio_le
  have hsqrt_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (k : ℝ) := Real.sqrt_sq (Nat.cast_nonneg k)
  have hbase : 8 * Real.sqrt k * max 1 (Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ))) ≤
      ((8 * C * k : ℕ) : ℝ) := by
    push_cast
    have h1 : 8 * Real.sqrt k * max 1 (Real.sqrt ((Rsq : ℝ) / (lamSq ⟨0, hk⟩ : ℝ))) ≤
        8 * (k : ℝ) * (C : ℝ) := by
      have := mul_le_mul hsqrt_le hmax_le (le_trans (by norm_num) (le_max_left _ _))
        (Nat.cast_nonneg k)
      linarith
    linarith
  have hfinal : ((∏ s : Fin k, (2 * sphereRadius Rsq (lamSq s) + 1) : ℕ) : ℝ) ≤
      (((8 * C * k) ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact hreal.trans (pow_le_pow_left₀ (by positivity) hbase k)
  exact_mod_cast hfinal

end SphereRadiusAndBoxProduct


end Papers.arxiv_2409_03681
