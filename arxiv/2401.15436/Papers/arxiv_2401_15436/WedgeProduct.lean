/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Luiz Velho, "A simple and
   complete discrete exterior calculus on general polygonal meshes", arXiv:2401.15436,
   https://arxiv.org/abs/2401.15436, DOI: https://doi.org/10.1016/j.cagd.2021.102002. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_15436.PolygonalMesh

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Discrete Wedge Product, Discretization of Continuous Forms, and $L^2$ Matrices

Polygonal discrete wedge products (`wedge00`, `wedge01`, `wedge10`, `wedge02`, `wedge20`,
`wedge11`), their matrix operators (`bMat`, `fvMat`, `rMatrix`), skew-commutativity, discrete
Leibniz rules for arbitrary $p$-gonal faces, conditional associativity with closed $0$-forms,
continuous differential form discretizations (`discretize0`, `discretize1`, `discretize2`), and
the Alexa--Wardetzky $L^2$ inner product pairings (`awM0Pairing`, `awM1Pairing`, `awM2Pairing`),
all inside `namespace Papers.arxiv_2401_15436`.

## Main declarations

* `rMatrix`, `rMatrix_transpose`, `rMatrix_mulVec_diff`, `rMatrix_transpose_mulVec_diff`,
  `rMatrix_smul_halfDartVec`, `sum_rMatrix_transpose_mulVec_smul_halfDartVec`:
  the combinatorial $p$-gon wedge matrix $R$ and its universal telescoping identity relating $R$
  to edge-midpoint offsets $B_f$ and the discrete Leibniz product rule.
* `bMat`, `fvMat`, `faceProlong`: matrix operators $B$, $fv$, and signed halfedge restriction
  $\sigma_f$.
* `wedge00`, `wedge01`, `wedge10`, `wedge02`, `wedge20`, `wedge11`,
  `wedge11_apply_of_sides_eq_three`, `wedge11_apply_of_sides_eq_four`: bilinear discrete wedge
  products of all degrees, Whitney/Massey specializations, skew-commutativity (`wedge11_skew`),
  Leibniz rules (`d0_wedge00`, `d1_wedge01`, `d1_wedge10`), and associativity when one factor is
  a closed $0$-form.
* `discretize0`, `discretize1`, `discretize2`, `planarCovector`, `planarAreaForm`,
  `wedge11_discretize1_planarCovector`: ambient continuous form discretizations on $\mathbb{R}^3$
  and planar exactness for constant $1$- and $2$-forms.
* `awFaceMatrix`, `awM0Pairing`, `awM1Pairing`, `awM2Pairing`: Alexa--Wardetzky inner products
  with symmetry, positive semidefiniteness, and strict positivity on $0$- and $2$-forms for
  nondegenerate meshes.

## Source correspondence

* Section `subsec:CupProduct` (`def:PolygonalCup`, `eq:cup01`, `eq:cup02`, `eq:cup11`, matrix
  forms, Leibniz product rule, conditional associativity, Whitney/Massey cases) and Section
  `subsub:NumericalEvaluationWedge` (discretization and Alexa--Wardetzky inner products `eq:AWM0`,
  `eq:AWM1`) of Ptáčková--Velho, *A Simple and Complete Discrete Exterior Calculus on General
  Polygonal Meshes*, `arXiv:2401.15436v1` (`paper26_CAGD_revision3.tex`).
  See `README.md#formalization-notes` for formalization notes.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2401_15436

/-! ### Combinatorial $p$-gon wedge matrix `rMatrix` and telescoping identity -/

/-- Combinatorial $p$-gon matrix $\R \in \mathbb{R}^{p \times p}$ with entries
`∑ a ∈ [1, (p - 1) / 2], (1/2 - a/p) (δ_{j, k+a} - δ_{j, k-a})`. -/
def rMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  fun k j ↦
    ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
      ((2 : ℝ)⁻¹ - (a : ℝ) / (p : ℝ)) *
        ((if j = (finRotate p ^ a) k then 1 else 0) -
          (if j = ((finRotate p ^ a).symm) k then 1 else 0))

/-- Entrywise expansion of `rMatrix`. -/
theorem rMatrix_apply (p : ℕ) (k j : Fin p) :
    rMatrix p k j =
      ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
        ((2 : ℝ)⁻¹ - (a : ℝ) / (p : ℝ)) *
          ((if j = (finRotate p ^ a) k then 1 else 0) -
            (if j = ((finRotate p ^ a).symm) k then 1 else 0)) :=
  (rfl)

/-- The combinatorial $p$-gon matrix `rMatrix p` is skew-symmetric: `(rMatrix p)ᵀ = -rMatrix p`. -/
@[simp] theorem rMatrix_transpose (p : ℕ) : (rMatrix p)ᵀ = -rMatrix p := by
  ext k j
  rw [transpose_apply]
  change rMatrix p j k = -rMatrix p k j
  rw [rMatrix_apply, rMatrix_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : (k = (finRotate p ^ a) j) ↔ (j = ((finRotate p ^ a).symm) k) := by
    rw [eq_comm, Equiv.eq_symm_apply, eq_comm]
  have h2 : (k = ((finRotate p ^ a).symm) j) ↔ (j = (finRotate p ^ a) k) := by
    rw [eq_comm, Equiv.symm_apply_eq, eq_comm]
  simp only [h1, h2]
  ring

/-- Row application `(rMatrix p *ᵥ x) k` expanded over shifts `a ∈ [1, (p - 1) / 2]`. -/
theorem rMatrix_mulVec_apply (p : ℕ) (x : Fin p → ℝ) (k : Fin p) :
    (rMatrix p *ᵥ x) k =
      ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
        ((2 : ℝ)⁻¹ - (a : ℝ) / (p : ℝ)) *
          (x ((finRotate p ^ a) k) - x (((finRotate p ^ a).symm) k)) := by
  simp only [mulVec, dotProduct, rMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ j : Fin p,
      ((2 : ℝ)⁻¹ - (a : ℝ) / (p : ℝ)) *
          ((if j = (finRotate p ^ a) k then (1 : ℝ) else 0) -
            (if j = ((finRotate p ^ a).symm) k then 1 else 0)) * x j =
        ((2 : ℝ)⁻¹ - (a : ℝ) / (p : ℝ)) *
          ((if j = (finRotate p ^ a) k then x j else 0) -
            (if j = ((finRotate p ^ a).symm) k then x j else 0)) := fun j ↦ by
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

/-- Transposed row application `((rMatrix p)ᵀ *ᵥ x) k` equals `-(rMatrix p *ᵥ x) k`. -/
theorem rMatrix_transpose_mulVec_apply (p : ℕ) (x : Fin p → ℝ) (k : Fin p) :
    ((rMatrix p)ᵀ *ᵥ x) k =
      ∑ a ∈ Finset.Icc 1 ((p - 1) / 2),
        ((2 : ℝ)⁻¹ - (a : ℝ) / (p : ℝ)) *
          (x (((finRotate p ^ a).symm) k) - x ((finRotate p ^ a) k)) := by
  rw [rMatrix_transpose, neg_mulVec, Pi.neg_apply, rMatrix_mulVec_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private theorem abel_sum_rMatrix_coeff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (n m : ℕ) (g : ℕ → W) :
    (∑ a ∈ Finset.Icc 1 m,
      ((2 : ℝ)⁻¹ - (a : ℝ) / (n + 1 : ℝ)) • (g (a + 1) - g a)) =
      (n + 1 : ℝ)⁻¹ • (∑ a ∈ Finset.Icc 1 m, g a) +
        ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) • g (m + 1) -
        (2 : ℝ)⁻¹ • g 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hmem, Finset.sum_insert hmem, ih]
    have hc : ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) -
        ((2 : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ) / (n + 1 : ℝ)) = (n + 1 : ℝ)⁻¹ := by
      push_cast; ring
    have hsm : (n + 1 : ℝ)⁻¹ • (g (m + 1) + ∑ a ∈ Finset.Icc 1 m, g a) +
        ((2 : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ) / (n + 1 : ℝ)) • g (m + 1 + 1) -
        (2 : ℝ)⁻¹ • g 1 -
      (((2 : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ) / (n + 1 : ℝ)) • (g (m + 1 + 1) - g (m + 1)) +
        ((n + 1 : ℝ)⁻¹ • ∑ a ∈ Finset.Icc 1 m, g a +
          ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) • g (m + 1) -
          (2 : ℝ)⁻¹ • g 1)) = 0 := by
      rw [smul_add, smul_sub, ← hc, sub_smul]
      abel
    exact (sub_eq_zero.1 hsm).symm

private theorem rMatrix_abel_two_sided {W : Type*} [AddCommGroup W] [Module ℝ W]
    (n : ℕ) (u : ℕ → W) (hper : ∀ t, u (t + (n + 1)) = u t) :
    (∑ a ∈ Finset.Icc 1 (n / 2),
      ((2 : ℝ)⁻¹ - (a : ℝ) / (n + 1 : ℝ)) •
        ((u (a + 1) - u a) - (u (n + 1 - a + 1) - u (n + 1 - a)))) =
      (n + 1 : ℝ)⁻¹ • (∑ r ∈ Finset.range (n + 1), u r) - (2 : ℝ)⁻¹ • (u 0 + u 1) := by
  by_cases hn2 : n < 2
  · interval_cases n
    · have hmt : Finset.Icc 1 (0 / 2) = ∅ := by simp
      have h10 : u 1 = u 0 := by simpa using hper 0
      rw [hmt, Finset.sum_empty, Finset.sum_range_one, h10, ← two_smul ℝ (u 0), smul_smul]
      norm_num
    · have hmt : Finset.Icc 1 (1 / 2) = ∅ := by simp
      rw [hmt, Finset.sum_empty, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [sub_self]
  · have hn_ge : 2 ≤ n := by omega
    set m := n / 2
    have hm_pos : 1 ≤ m := by omega
    have htwo_m : 2 * m ≤ n := by omega
    let h : ℕ → W := fun a ↦ u (n + 2 - a)
    have hh_diff : ∀ a ∈ Finset.Icc 1 m,
        u (n + 1 - a + 1) - u (n + 1 - a) = -(h (a + 1) - h a) := fun a ha ↦ by
      have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
      have ham : a ≤ m := (Finset.mem_Icc.1 ha).2
      have hsub1 : n + 2 - a = n + 1 - a + 1 := by omega
      have hsub2 : n + 2 - (a + 1) = n + 1 - a := by omega
      simp only [h, hsub1, hsub2, neg_sub]
    have hsplit : (∑ a ∈ Finset.Icc 1 m,
        ((2 : ℝ)⁻¹ - (a : ℝ) / (n + 1 : ℝ)) •
          ((u (a + 1) - u a) - (u (n + 1 - a + 1) - u (n + 1 - a)))) =
        (∑ a ∈ Finset.Icc 1 m, ((2 : ℝ)⁻¹ - (a : ℝ) / (n + 1 : ℝ)) • (u (a + 1) - u a)) +
        (∑ a ∈ Finset.Icc 1 m, ((2 : ℝ)⁻¹ - (a : ℝ) / (n + 1 : ℝ)) • (h (a + 1) - h a)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hh_diff a ha, sub_neg_eq_add, smul_add]
    rw [hsplit, abel_sum_rMatrix_coeff n m u, abel_sum_rMatrix_coeff n m h]
    have h0 : h 1 = u 0 := by
      dsimp only [h]
      have heq : n + 2 - 1 = 0 + (n + 1) := by omega
      rw [heq, hper 0]
    have hmid : h (m + 1) = u (n + 1 - m) := by
      dsimp only [h]
      have heq : n + 2 - (m + 1) = n + 1 - m := by omega
      rw [heq]
    have hsum_tail : ∑ a ∈ Finset.Icc 1 m, h a =
        u 0 + ∑ r ∈ Finset.Icc (n + 2 - m) n, u r := by
      have hIcc1 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1not : 1 ∉ Finset.Icc 2 m := by simp
      rw [hIcc1, Finset.sum_insert h1not, h0]
      congr 1
      refine Finset.sum_bij (fun a _ ↦ n + 2 - a) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        exact ⟨n + 2 - r, by simp only [Finset.mem_Icc]; omega, by omega⟩
    rw [h0, hmid, hsum_tail]
    have hinv_sum :
        (n + 1 : ℝ)⁻¹ • (∑ a ∈ Finset.Icc 1 m, u a) +
          ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) • u (m + 1) - (2 : ℝ)⁻¹ • u 1 +
        ((n + 1 : ℝ)⁻¹ • (u 0 + ∑ r ∈ Finset.Icc (n + 2 - m) n, u r) +
          ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) • u (n + 1 - m) - (2 : ℝ)⁻¹ • u 0) =
        (n + 1 : ℝ)⁻¹ • (∑ r ∈ Finset.range (n + 1), u r) - (2 : ℝ)⁻¹ • (u 0 + u 1) := by
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0notin : 0 ∉ Finset.Icc 1 n := by simp
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · have hm_eq : m = k := by omega
        have hmid_eq : n + 1 - m = m + 1 := by omega
        have hc : ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) +
            ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) = (n + 1 : ℝ)⁻¹ := by
          have hn_cast : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : n = 2 * m)
          rw [hn_cast]; field_simp; ring
        have hIcc_split : Finset.Icc 1 n =
            Finset.Icc 1 m ∪ insert (m + 1) (Finset.Icc (n + 2 - m) n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
        have hdisj : Disjoint (Finset.Icc 1 m) (insert (m + 1) (Finset.Icc (n + 2 - m) n)) := by
          rw [Finset.disjoint_left]
          intro x hx
          simp only [Finset.mem_Icc, Finset.mem_insert] at hx ⊢
          omega
        have hm1_notin : m + 1 ∉ Finset.Icc (n + 2 - m) n := by simp; omega
        have hmid_comb :
            ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) • u (m + 1) +
              ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) • u (m + 1) =
              (n + 1 : ℝ)⁻¹ • u (m + 1) := by
          rw [← add_smul, hc]
        rw [hrange, Finset.sum_insert h0notin, hIcc_split, Finset.sum_union hdisj,
          Finset.sum_insert hm1_notin, hmid_eq, smul_add, smul_add, smul_add, smul_add,
          smul_add, ← hmid_comb]
        abel
      · have hm_eq : m = k := by omega
        have hmid_eq : n + 1 - m = m + 2 := by omega
        have hc : ((2 : ℝ)⁻¹ - (m : ℝ) / (n + 1 : ℝ)) = (n + 1 : ℝ)⁻¹ := by
          have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : n = 2 * m + 1)
          rw [hn_cast]; field_simp; ring
        have hIcc_split : Finset.Icc 1 n =
            Finset.Icc 1 m ∪ insert (m + 1) (insert (m + 2) (Finset.Icc (n + 2 - m) n)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
        have hdisj : Disjoint (Finset.Icc 1 m)
            (insert (m + 1) (insert (m + 2) (Finset.Icc (n + 2 - m) n))) := by
          rw [Finset.disjoint_left]
          intro x hx
          simp only [Finset.mem_Icc, Finset.mem_insert] at hx ⊢
          omega
        have hm1_notin : m + 1 ∉ insert (m + 2) (Finset.Icc (n + 2 - m) n) := by simp; omega
        have hm2_notin : m + 2 ∉ Finset.Icc (n + 2 - m) n := by simp; omega
        rw [hrange, Finset.sum_insert h0notin, hIcc_split, Finset.sum_union hdisj,
          Finset.sum_insert hm1_notin, Finset.sum_insert hm2_notin, hmid_eq, hc,
          smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]
        abel
    exact hinv_sum

section FinShiftHelpers

open Fin.NatCast

private theorem finRotate_pow_apply {n : ℕ} (k : Fin (n + 1)) (t : ℕ) :
    (finRotate (n + 1) ^ t) k = k + (t : Fin (n + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

private theorem finRotate_pow_symm_apply {n : ℕ} (k : Fin (n + 1)) (t : ℕ) :
    ((finRotate (n + 1) ^ t).symm) k = k - (t : Fin (n + 1)) := by
  symm
  rw [Equiv.eq_symm_apply, finRotate_pow_apply, sub_add_cancel]

/-- **Universal $p$-gon telescoping identity** for vector/module values: applying `rMatrix p` to the
first cyclic differences `d j = v (finRotate p j) - v j` gives the centroid offset minus the edge
midpoint. -/
theorem rMatrix_smul_diff {W : Type*} [AddCommGroup W] [Module ℝ W]
    {p : ℕ} (hp : 0 < p) (v : Fin p → W) :
    (fun k ↦ ∑ j : Fin p, rMatrix p k j • (v (finRotate p j) - v j)) =
      fun k ↦ (p : ℝ)⁻¹ • (∑ r : Fin p, v r) - (2 : ℝ)⁻¹ • (v k + v (finRotate p k)) := by
  rcases Nat.exists_eq_succ_of_ne_zero hp.ne' with ⟨n, rfl⟩
  ext k
  simp only [rMatrix_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ a ∈ Finset.Icc 1 ((n + 1 - 1) / 2),
      (∑ j : Fin (n + 1),
        (((2 : ℝ)⁻¹ - (a : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((if j = (finRotate (n + 1) ^ a) k then (1 : ℝ) else 0) -
            (if j = ((finRotate (n + 1) ^ a).symm) k then (1 : ℝ) else 0))) •
          (v (finRotate (n + 1) j) - v j)) =
      ((2 : ℝ)⁻¹ - (a : ℝ) / (n + 1 : ℝ)) •
        ((v (k + ((a + 1 : ℕ) : Fin (n + 1))) - v (k + (a : Fin (n + 1)))) -
          (v (k + ((n + 1 - a + 1 : ℕ) : Fin (n + 1))) -
            v (k + ((n + 1 - a : ℕ) : Fin (n + 1))))) := by
    intro a ha
    have ha_le : a ≤ n + 1 := by
      have := (Finset.mem_Icc.1 ha).2
      omega
    have hmul : ∀ j : Fin (n + 1),
        (((2 : ℝ)⁻¹ - (a : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          ((if j = (finRotate (n + 1) ^ a) k then (1 : ℝ) else 0) -
            (if j = ((finRotate (n + 1) ^ a).symm) k then (1 : ℝ) else 0))) •
          (v (finRotate (n + 1) j) - v j) =
        ((2 : ℝ)⁻¹ - (a : ℝ) / (n + 1 : ℝ)) •
          ((if j = (finRotate (n + 1) ^ a) k then v (finRotate (n + 1) j) - v j else 0) -
            (if j = ((finRotate (n + 1) ^ a).symm) k
              then v (finRotate (n + 1) j) - v j else 0)) := by
      intro j
      push_cast
      rw [mul_smul]
      congr 1
      split_ifs <;> simp
    simp_rw [hmul, ← Finset.smul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      finRotate_pow_apply, finRotate_pow_symm_apply]
    have h1 : finRotate (n + 1) (k + (a : Fin (n + 1))) =
        k + ((a + 1 : ℕ) : Fin (n + 1)) := by
      rw [finRotate_apply, Nat.cast_succ, add_assoc]
    have h3_cast : ((n + 1 - a : ℕ) : Fin (n + 1)) = -(a : Fin (n + 1)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, Nat.sub_add_cancel ha_le, Fin.natCast_self (n + 1)]
    have h3 : k - (a : Fin (n + 1)) = k + ((n + 1 - a : ℕ) : Fin (n + 1)) := by
      rw [h3_cast, sub_eq_add_neg]
    have h2 : finRotate (n + 1) (k - (a : Fin (n + 1))) =
        k + ((n + 1 - a + 1 : ℕ) : Fin (n + 1)) := by
      rw [h3, finRotate_apply, Nat.cast_add, Nat.cast_one, add_assoc]
    rw [h1, h2, h3]
  have hIcc_eq : (n + 1 - 1) / 2 = n / 2 := by omega
  rw [Finset.sum_congr rfl hterm, hIcc_eq]
  let u : ℕ → W := fun t ↦ v (k + (t : Fin (n + 1)))
  have hper : ∀ t, u (t + (n + 1)) = u t := fun t ↦ by
    dsimp only [u]
    congr 2
    rw [Nat.cast_add, Fin.natCast_self (n + 1), add_zero]
  have habel := rMatrix_abel_two_sided n u hper
  dsimp only [u] at habel
  have h0 : v (k + ((0 : ℕ) : Fin (n + 1))) = v k := by simp
  have h1 : v (k + ((1 : ℕ) : Fin (n + 1))) = v (finRotate (n + 1) k) := by
    simp [finRotate_apply]
  have hsum : (∑ r ∈ Finset.range (n + 1), v (k + (r : Fin (n + 1)))) =
      ∑ r : Fin (n + 1), v r := by
    rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ v (k + (r : Fin (n + 1)))) (n + 1)]
    have hcast : ∀ r : Fin (n + 1), ((r : ℕ) : Fin (n + 1)) = r := fun r ↦ by
      ext
      simp
    simp_rw [hcast]
    exact Equiv.sum_comp (Equiv.addLeft k) v
  rw [habel, h0, h1, hsum]
  push_cast
  rfl

end FinShiftHelpers

/-- Scalar matrix-vector form of `rMatrix_smul_diff`. -/
theorem rMatrix_mulVec_diff {p : ℕ} (hp : 0 < p) (v : Fin p → ℝ) :
    rMatrix p *ᵥ (fun j ↦ v (finRotate p j) - v j) =
      fun k ↦ (p : ℝ)⁻¹ * (∑ r : Fin p, v r) - (2 : ℝ)⁻¹ * (v k + v (finRotate p k)) :=
  rMatrix_smul_diff hp v

/-- Transposed scalar matrix-vector form of `rMatrix_smul_diff`. -/
theorem rMatrix_transpose_mulVec_diff {p : ℕ} (hp : 0 < p) (v : Fin p → ℝ) :
    (rMatrix p)ᵀ *ᵥ (fun j ↦ v (finRotate p j) - v j) =
      fun k ↦ (2 : ℝ)⁻¹ * (v k + v (finRotate p k)) - (p : ℝ)⁻¹ * (∑ r : Fin p, v r) := by
  rw [rMatrix_transpose, neg_mulVec, rMatrix_mulVec_diff hp v]
  ext k
  simp [Pi.neg_apply, neg_sub]

/-- Applying `rMatrix` to the boundary halfedge vectors of a face `f` produces
`-M.edgeMidpointRel f` (equivalently `R_f^T E_f = B_f`). -/
theorem rMatrix_smul_halfDartVec (M : PolygonalMesh) (f : M.F) :
    (fun i ↦ ∑ j : Fin (M.surface.sides f),
        rMatrix (M.surface.sides f) i j • M.halfDartVec f j) =
      fun i ↦ -M.edgeMidpointRel f i := by
  have hvec : ∀ j : Fin (M.surface.sides f),
      M.halfDartVec f j =
        M.pos (M.halfDartSrc f (finRotate (M.surface.sides f) j)) -
          M.pos (M.halfDartSrc f j) := fun j ↦ by
    simp only [PolygonalMesh.halfDartVec_def, PolygonalMesh.halfDartTgt_eq_halfDartSrc_finRotate]
  simp_rw [hvec]
  rw [rMatrix_smul_diff (M.surface.sides_pos f) (fun j ↦ M.pos (M.halfDartSrc f j))]
  ext i
  simp only [PolygonalMesh.edgeMidpointRel_def, PolygonalMesh.faceCentroid_def,
    PolygonalMesh.halfDartTgt_eq_halfDartSrc_finRotate]
  abel_nf

/-- Vector combination form of `rMatrix_smul_halfDartVec`: for `u : Fin (M.surface.sides f) → ℝ`,
`∑ j, ((rMatrix (M.surface.sides f))ᵀ *ᵥ u) j • M.halfDartVec f j =
  -∑ i, u i • M.edgeMidpointRel f i`. -/
theorem sum_rMatrix_transpose_mulVec_smul_halfDartVec (M : PolygonalMesh) (f : M.F)
    (u : Fin (M.surface.sides f) → ℝ) :
    ∑ j : Fin (M.surface.sides f),
        ((rMatrix (M.surface.sides f))ᵀ *ᵥ u) j • M.halfDartVec f j =
      -∑ i : Fin (M.surface.sides f), u i • M.edgeMidpointRel f i := by
  simp_rw [mulVec, dotProduct, transpose_apply, Finset.sum_smul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : ∑ j : Fin (M.surface.sides f),
      rMatrix (M.surface.sides f) i j • M.halfDartVec f j = -M.edgeMidpointRel f i :=
    congrFun (rMatrix_smul_halfDartVec M f) i
  simp_rw [mul_comm (rMatrix (M.surface.sides f) i _) (u i), mul_smul, ← Finset.smul_sum, hr,
    smul_neg]

/-- Explicit formula for `rMatrix 3 *ᵥ x` on triangles (`finRotate 3`). -/
theorem rMatrix_three_mulVec_apply (x : Fin 3 → ℝ) (k : Fin 3) :
    (rMatrix 3 *ᵥ x) k = (6 : ℝ)⁻¹ * (x (finRotate 3 k) - x ((finRotate 3).symm k)) := by
  rw [rMatrix_mulVec_apply]
  have hIcc : Finset.Icc 1 ((3 - 1) / 2) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, pow_one]
  push_cast
  ring

/-- Explicit formula for `rMatrix 4 *ᵥ x` on quadrilaterals (`finRotate 4`). -/
theorem rMatrix_four_mulVec_apply (x : Fin 4 → ℝ) (k : Fin 4) :
    (rMatrix 4 *ᵥ x) k = (4 : ℝ)⁻¹ * (x (finRotate 4 k) - x ((finRotate 4).symm k)) := by
  rw [rMatrix_mulVec_apply]
  have hIcc : Finset.Icc 1 ((4 - 1) / 2) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, pow_one]
  push_cast
  ring

/-- Explicit formula for `(rMatrix 4)ᵀ *ᵥ x` on quadrilaterals (`finRotate 4`). -/
theorem rMatrix_transpose_four_mulVec_apply (x : Fin 4 → ℝ) (k : Fin 4) :
    ((rMatrix 4)ᵀ *ᵥ x) k = (4 : ℝ)⁻¹ * (x ((finRotate 4).symm k) - x (finRotate 4 k)) := by
  rw [rMatrix_transpose, neg_mulVec, Pi.neg_apply, rMatrix_four_mulVec_apply]
  ring

/-! ### Matrix operators and bilinear discrete wedge products -/

section WedgeOperators

variable (M : PolygonalMesh)

/-- Vertex-to-edge averaging matrix `B ∈ ℝ^{|E| × |V|}` with row weights `1 / 2` on the
endpoints of geometric edge `e`. -/
def bMat (e : M.E) (v : M.V) : ℝ :=
  Set.indicator {M.surface.graph.src (M.edgeDart e)} (fun _ ↦ (2 : ℝ)⁻¹) v +
    Set.indicator {M.surface.graph.tgt (M.edgeDart e)} (fun _ ↦ (2 : ℝ)⁻¹) v

theorem bMat_def (e : M.E) (v : M.V) :
    bMat M e v =
      Set.indicator {M.surface.graph.src (M.edgeDart e)} (fun _ ↦ (2 : ℝ)⁻¹) v +
        Set.indicator {M.surface.graph.tgt (M.edgeDart e)} (fun _ ↦ (2 : ℝ)⁻¹) v :=
  (rfl)

theorem bMat_apply_eq_of_ne [DecidableEq M.V] {e : M.E}
    (hne : M.surface.graph.src (M.edgeDart e) ≠ M.surface.graph.tgt (M.edgeDart e)) (v : M.V) :
    bMat M e v =
      if v = M.surface.graph.src (M.edgeDart e) ∨ v = M.surface.graph.tgt (M.edgeDart e)
      then (2 : ℝ)⁻¹ else 0 := by
  rw [bMat_def]
  simp only [Set.indicator_apply, Set.mem_singleton_iff]
  by_cases h1 : v = M.surface.graph.src (M.edgeDart e) <;>
    by_cases h2 : v = M.surface.graph.tgt (M.edgeDart e)
  · exact False.elim (hne (h1.symm.trans h2))
  · simp [h1, hne]
  · simp [h2, hne.symm]
  · simp [h1, h2]

/-- Vertex-to-face averaging matrix `fv ∈ ℝ^{|F| × |V|}`, identical to `M.faceVertexWeight`. -/
abbrev fvMat (f : M.F) (v : M.V) : ℝ := M.faceVertexWeight f v

/-- Signed restriction map `σ_f : C¹(M) →ₗ[ℝ] (Fin (sides f) → ℝ)` extracting oriented
halfedge values around face `f`. -/
def faceProlong (f : M.F) : Cochain1 M →ₗ[ℝ] (Fin (M.surface.sides f) → ℝ) where
  toFun α i := halfEval M α f i
  map_add' α β := by ext i; simp only [Pi.add_apply, halfEval_def, mul_add]
  map_smul' c α := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, halfEval_def]
    ring

@[simp] theorem faceProlong_apply (f : M.F) (α : Cochain1 M) (i : Fin (M.surface.sides f)) :
    faceProlong M f α i = halfEval M α f i := (rfl)

/-- Discrete `0 ∧ 0` wedge product `(α⁰ ∧ β⁰)(v) = α(v) β(v)`. -/
def wedge00 : Cochain0 M →ₗ[ℝ] Cochain0 M →ₗ[ℝ] Cochain0 M where
  toFun α :=
    { toFun := fun β v ↦ α v * β v
      map_add' := fun β₁ β₂ ↦ by ext v; simp [mul_add]
      map_smul' := fun c β ↦ by ext v; simp [mul_left_comm] }
  map_add' α₁ α₂ := by ext β v; simp [add_mul]
  map_smul' c α := by ext β v; simp [mul_assoc]

@[simp] theorem wedge00_apply (α β : Cochain0 M) (v : M.V) :
    wedge00 M α β v = α v * β v := (rfl)

/-- Discrete `0 ∧ 1` wedge product `(α⁰ ∧ β¹)(e) = (1/2) (α(src e) + α(tgt e)) β(e)`. -/
def wedge01 : Cochain0 M →ₗ[ℝ] Cochain1 M →ₗ[ℝ] Cochain1 M where
  toFun α :=
    { toFun := fun β e ↦
        (2 : ℝ)⁻¹ * (α (M.surface.graph.src (M.edgeDart e)) +
          α (M.surface.graph.tgt (M.edgeDart e))) * β e
      map_add' := fun β₁ β₂ ↦ by ext e; simp [mul_add]
      map_smul' := fun c β ↦ by ext e; simp [mul_left_comm] }
  map_add' α₁ α₂ := by
    ext β e
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, LinearMap.add_apply]
    ring
  map_smul' c α := by
    ext β e
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply]
    ring

@[simp] theorem wedge01_apply (α : Cochain0 M) (β : Cochain1 M) (e : M.E) :
    wedge01 M α β e =
      (2 : ℝ)⁻¹ * (α (M.surface.graph.src (M.edgeDart e)) +
        α (M.surface.graph.tgt (M.edgeDart e))) * β e := (rfl)

/-- Matrix form of `wedge01`: `(α⁰ ∧ β¹)(e) = (∑ v, B[e,v] α(v)) * β(e)`. -/
theorem wedge01_eq_bMat (α : Cochain0 M) (β : Cochain1 M) (e : M.E) :
    wedge01 M α β e = (∑ᶠ v : M.V, bMat M e v * α v) * β e := by
  classical
  have hf := Fintype.ofFinite M.V
  rw [finsum_eq_sum_of_fintype, wedge01_apply]
  congr 1
  simp only [bMat_def, Set.indicator_apply, Set.mem_singleton_iff, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Discrete `1 ∧ 0` wedge product `α¹ ∧ β⁰ = β⁰ ∧ α¹`. -/
def wedge10 : Cochain1 M →ₗ[ℝ] Cochain0 M →ₗ[ℝ] Cochain1 M := (wedge01 M).flip

@[simp] theorem wedge10_apply (α : Cochain1 M) (β : Cochain0 M) (e : M.E) :
    wedge10 M α β e =
      (2 : ℝ)⁻¹ * (β (M.surface.graph.src (M.edgeDart e)) +
        β (M.surface.graph.tgt (M.edgeDart e))) * α e := (rfl)

/-- Discrete `0 ∧ 2` wedge product `(α⁰ ∧ ω²)(f) = (1 / p_f) (∑_{i=0}^{p-1} α(v_i)) ω(f)`. -/
def wedge02 : Cochain0 M →ₗ[ℝ] Cochain2 M →ₗ[ℝ] Cochain2 M where
  toFun α :=
    { toFun := fun ω f ↦
        ((M.surface.sides f : ℝ)⁻¹ *
          ∑ i : Fin (M.surface.sides f), α (M.halfDartSrc f i)) * ω f
      map_add' := fun ω₁ ω₂ ↦ by ext f; simp [mul_add]
      map_smul' := fun c ω ↦ by ext f; simp [mul_left_comm] }
  map_add' α₁ α₂ := by
    ext ω f
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_add_distrib, mul_add,
      add_mul, LinearMap.add_apply]
  map_smul' c α := by
    ext ω f
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply, LinearMap.smul_apply]
    ring

@[simp] theorem wedge02_apply (α : Cochain0 M) (ω : Cochain2 M) (f : M.F) :
    wedge02 M α ω f =
      ((M.surface.sides f : ℝ)⁻¹ *
        ∑ i : Fin (M.surface.sides f), α (M.halfDartSrc f i)) * ω f := (rfl)

/-- Matrix form of `wedge02`: `(α⁰ ∧ ω²)(f) = (∑ v, fv[f,v] α(v)) * ω(f)`. -/
theorem wedge02_eq_fvMat (α : Cochain0 M) (ω : Cochain2 M) (f : M.F) :
    wedge02 M α ω f = (∑ᶠ v : M.V, fvMat M f v * α v) * ω f := by
  rw [wedge02_apply, M.finsum_faceVertexWeight_mul f α]
  simp_rw [PolygonalMesh.halfDartSrc_def]

/-- Discrete `2 ∧ 0` wedge product `ω² ∧ α⁰ = α⁰ ∧ ω²`. -/
def wedge20 : Cochain2 M →ₗ[ℝ] Cochain0 M →ₗ[ℝ] Cochain2 M := (wedge02 M).flip

@[simp] theorem wedge20_apply (ω : Cochain2 M) (α : Cochain0 M) (f : M.F) :
    wedge20 M ω α f =
      ((M.surface.sides f : ℝ)⁻¹ *
        ∑ i : Fin (M.surface.sides f), α (M.halfDartSrc f i)) * ω f := (rfl)

/-- Discrete `1 ∧ 1` wedge product on $p$-gonal faces:
`(α ∧ β)(f) = ∑_{a=1}^{⌊(p-1)/2⌋} (1/2 - a/p) ∑_i α(e_i) (β(e_{i+a}) - β(e_{i-a}))`. -/
def wedge11 : Cochain1 M →ₗ[ℝ] Cochain1 M →ₗ[ℝ] Cochain2 M where
  toFun α :=
    { toFun := fun β f ↦
        dotProduct (faceProlong M f α) (rMatrix (M.surface.sides f) *ᵥ faceProlong M f β)
      map_add' := fun β₁ β₂ ↦ by
        ext f
        simp only [map_add, mulVec_add, dotProduct_add, Pi.add_apply]
      map_smul' := fun c β ↦ by
        ext f
        simp only [map_smul, mulVec_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
  map_add' α₁ α₂ := by
    ext β f
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, map_add,
      add_dotProduct]
  map_smul' c α := by
    ext β f
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, map_smul, smul_dotProduct]

/-- Matrix form `(α ∧ β)(f) = α|_f ⬝ᵥ (R_f *ᵥ β|_f)`. -/
@[simp] theorem wedge11_apply_eq_dotProduct (α β : Cochain1 M) (f : M.F) :
    wedge11 M α β f =
      dotProduct (faceProlong M f α) (rMatrix (M.surface.sides f) *ᵥ faceProlong M f β) :=
  (rfl)

/-- Explicit coordinate formula for `wedge11` around a $p$-gonal face boundary. -/
theorem wedge11_apply (α β : Cochain1 M) (f : M.F) :
    wedge11 M α β f =
      ∑ a ∈ Finset.Icc 1 ((M.surface.sides f - 1) / 2),
        ((2 : ℝ)⁻¹ - (a : ℝ) / (M.surface.sides f : ℝ)) *
          ∑ i : Fin (M.surface.sides f),
            halfEval M α f i *
              (halfEval M β f ((finRotate (M.surface.sides f) ^ a) i) -
                halfEval M β f (((finRotate (M.surface.sides f) ^ a).symm) i)) := by
  rw [wedge11_apply_eq_dotProduct, dotProduct]
  simp_rw [rMatrix_mulVec_apply, faceProlong_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem finRotate_finCast {p q : ℕ} (hpq : p = q) (i : Fin q) :
    finRotate p (Fin.cast hpq.symm i) = Fin.cast hpq.symm (finRotate q i) := by
  subst hpq; rfl

private theorem finRotate_symm_finCast {p q : ℕ} (hpq : p = q) (i : Fin q) :
    (finRotate p).symm (Fin.cast hpq.symm i) = Fin.cast hpq.symm ((finRotate q).symm i) := by
  subst hpq; rfl

/-- On a triangular face (`sides f = 3`), `wedge11` reduces to Whitney's cup product formula. -/
theorem wedge11_apply_of_sides_eq_three (α β : Cochain1 M) (f : M.F)
    (hf : M.surface.sides f = 3) :
    wedge11 M α β f = (6 : ℝ)⁻¹ * (
      halfEval M α f ⟨0, by omega⟩ *
        (halfEval M β f ⟨1, by omega⟩ - halfEval M β f ⟨2, by omega⟩) +
      halfEval M α f ⟨1, by omega⟩ *
        (halfEval M β f ⟨2, by omega⟩ - halfEval M β f ⟨0, by omega⟩) +
      halfEval M α f ⟨2, by omega⟩ *
        (halfEval M β f ⟨0, by omega⟩ - halfEval M β f ⟨1, by omega⟩)) := by
  rw [wedge11_apply]
  have hIcc : Finset.Icc 1 ((M.surface.sides f - 1) / 2) = {1} := by rw [hf]; decide
  have hp : (M.surface.sides f : ℝ) = 3 := by exact_mod_cast hf
  rw [hIcc, Finset.sum_singleton, pow_one, hp]
  simp only [Nat.cast_one]
  rw [← Equiv.sum_comp (finCongr hf.symm) fun i ↦
    halfEval M α f i * (halfEval M β f (finRotate (M.surface.sides f) i) -
      halfEval M β f ((finRotate (M.surface.sides f)).symm i))]
  simp only [finCongr_apply, finRotate_finCast hf, finRotate_symm_finCast hf]
  rw [Fin.sum_univ_three]
  have h01 : finRotate 3 0 = 1 := by decide
  have h02 : (finRotate 3).symm 0 = 2 := by decide
  have h12 : finRotate 3 1 = 2 := by decide
  have h10 : (finRotate 3).symm 1 = 0 := by decide
  have h20 : finRotate 3 2 = 0 := by decide
  have h21 : (finRotate 3).symm 2 = 1 := by decide
  rw [h01, h02, h12, h10, h20, h21]
  have h0 : Fin.cast hf.symm 0 = ⟨0, by omega⟩ := Fin.ext (by simp)
  have h1 : Fin.cast hf.symm 1 = ⟨1, by omega⟩ := Fin.ext (by simp)
  have h2 : Fin.cast hf.symm 2 = ⟨2, by omega⟩ := Fin.ext (by simp)
  rw [h0, h1, h2]
  change ((2 : ℝ)⁻¹ - 1 / 3) * _ = _
  have hc : (2 : ℝ)⁻¹ - 1 / 3 = (6 : ℝ)⁻¹ := by norm_num
  rw [hc]

/-- On a quadrilateral face (`sides f = 4`), `wedge11` reduces to Massey's cubical cup product
formula. -/
theorem wedge11_apply_of_sides_eq_four (α β : Cochain1 M) (f : M.F)
    (hf : M.surface.sides f = 4) :
    wedge11 M α β f = (4 : ℝ)⁻¹ * (
      (halfEval M α f ⟨0, by omega⟩ - halfEval M α f ⟨2, by omega⟩) *
        (halfEval M β f ⟨1, by omega⟩ - halfEval M β f ⟨3, by omega⟩) -
      (halfEval M α f ⟨1, by omega⟩ - halfEval M α f ⟨3, by omega⟩) *
        (halfEval M β f ⟨0, by omega⟩ - halfEval M β f ⟨2, by omega⟩)) := by
  rw [wedge11_apply]
  have hIcc : Finset.Icc 1 ((M.surface.sides f - 1) / 2) = {1} := by rw [hf]; decide
  have hp : (M.surface.sides f : ℝ) = 4 := by exact_mod_cast hf
  rw [hIcc, Finset.sum_singleton, pow_one, hp]
  simp only [Nat.cast_one]
  rw [← Equiv.sum_comp (finCongr hf.symm) fun i ↦
    halfEval M α f i * (halfEval M β f (finRotate (M.surface.sides f) i) -
      halfEval M β f ((finRotate (M.surface.sides f)).symm i))]
  simp only [finCongr_apply, finRotate_finCast hf, finRotate_symm_finCast hf]
  rw [Fin.sum_univ_four]
  have h01 : finRotate 4 0 = 1 := by decide
  have h03 : (finRotate 4).symm 0 = 3 := by decide
  have h12 : finRotate 4 1 = 2 := by decide
  have h10 : (finRotate 4).symm 1 = 0 := by decide
  have h23 : finRotate 4 2 = 3 := by decide
  have h21 : (finRotate 4).symm 2 = 1 := by decide
  have h30 : finRotate 4 3 = 0 := by decide
  have h32 : (finRotate 4).symm 3 = 2 := by decide
  rw [h01, h03, h12, h10, h23, h21, h30, h32]
  have h0 : Fin.cast hf.symm 0 = ⟨0, by omega⟩ := Fin.ext (by simp)
  have h1 : Fin.cast hf.symm 1 = ⟨1, by omega⟩ := Fin.ext (by simp)
  have h2 : Fin.cast hf.symm 2 = ⟨2, by omega⟩ := Fin.ext (by simp)
  have h3 : Fin.cast hf.symm 3 = ⟨3, by omega⟩ := Fin.ext (by simp)
  rw [h0, h1, h2, h3]
  change ((2 : ℝ)⁻¹ - 1 / 4) * _ = _
  have hc : (2 : ℝ)⁻¹ - 1 / 4 = (4 : ℝ)⁻¹ := by norm_num
  rw [hc]
  ring

/-! ### Skew-commutativity and Leibniz rules -/

/-- `0 ∧ 0` wedge product is commutative (`(-1)^(0*0) = 1`). -/
theorem wedge00_comm (α β : Cochain0 M) : wedge00 M α β = wedge00 M β α := by
  ext v; simp [mul_comm]

/-- `0 ∧ 1` wedge product equals `1 ∧ 0` (`(-1)^(0*1) = 1`). -/
theorem wedge01_eq_wedge10 (α : Cochain0 M) (β : Cochain1 M) :
    wedge01 M α β = wedge10 M β α :=
  (rfl)

/-- `0 ∧ 2` wedge product equals `2 ∧ 0` (`(-1)^(0*2) = 1`). -/
theorem wedge02_eq_wedge20 (α : Cochain0 M) (ω : Cochain2 M) :
    wedge02 M α ω = wedge20 M ω α :=
  (rfl)

/-- Skew-commutativity of the `1 ∧ 1` discrete wedge product (`(-1)^(1*1) = -1`). -/
theorem wedge11_skew (α β : Cochain1 M) : wedge11 M α β = -wedge11 M β α := by
  ext f
  simp only [Pi.neg_apply, wedge11_apply_eq_dotProduct]
  rw [← dotProduct_transpose_mulVec, rMatrix_transpose, neg_mulVec, dotProduct_neg]

/-- Diagonal vanishing `α ∧ α = 0` for discrete `1`-forms. -/
@[simp] theorem wedge11_self (α : Cochain1 M) : wedge11 M α α = 0 := by
  ext f
  have h := congrFun (wedge11_skew M α α) f
  simp only [Pi.neg_apply] at h
  simp only [Pi.zero_apply]
  linarith

/-- **Leibniz rule for `0 ∧ 0` forms**: `d₀(α⁰ ∧ β⁰) = d₀ α⁰ ∧ β⁰ + α⁰ ∧ d₀ β⁰`. -/
theorem d0_wedge00 (α β : Cochain0 M) :
    d0 M (wedge00 M α β) = wedge10 M (d0 M α) β + wedge01 M α (d0 M β) := by
  ext e
  simp only [d0_apply, wedge00_apply, Pi.add_apply, wedge10_apply, wedge01_apply]
  ring

/-- **Leibniz rule for `0 ∧ 1` forms on general $p$-gons**:
`d₁(α⁰ ∧ β¹) = d₀ α⁰ ∧ β¹ + α⁰ ∧ d₁ β¹`. -/
theorem d1_wedge01 (hE : M.HasEdgeOrientation) (α : Cochain0 M) (β : Cochain1 M) :
    d1 M (wedge01 M α β) = wedge11 M (d0 M α) β + wedge02 M α (d1 M β) := by
  ext f
  rw [Pi.add_apply, d1_apply_eq_sum_halfDart, wedge02_apply, d1_apply_eq_sum_halfDart,
    wedge11_apply_eq_dotProduct]
  have hprolong : faceProlong M f (d0 M α) =
      fun j ↦ α (M.halfDartSrc f (finRotate (M.surface.sides f) j)) -
        α (M.halfDartSrc f j) := by
    ext j
    rw [faceProlong_apply, halfEval_d0 M hE, PolygonalMesh.tgt_halfDart,
      PolygonalMesh.halfDartSrc_def, PolygonalMesh.halfDartSrc_def]
  rw [← dotProduct_transpose_mulVec, hprolong, dotProduct_comm,
    rMatrix_transpose_mulVec_diff (M.surface.sides_pos f) (fun j ↦ α (M.halfDartSrc f j))]
  simp only [dotProduct, faceProlong_apply, halfEval_def]
  have hleft : ∀ i : Fin (M.surface.sides f),
      M.dartSign (M.halfDart f i) *
        wedge01 M α β (M.surface.graph.toGeomEdge (M.halfDart f i)) =
      (2 : ℝ)⁻¹ * (α (M.halfDartSrc f i) +
          α (M.halfDartSrc f (finRotate (M.surface.sides f) i))) *
        (M.dartSign (M.halfDart f i) * β (M.surface.graph.toGeomEdge (M.halfDart f i))) := by
    intro i
    classical
    rw [wedge01_apply]
    have hverts : α (M.surface.graph.src
            (M.edgeDart (M.surface.graph.toGeomEdge (M.halfDart f i)))) +
          α (M.surface.graph.tgt
            (M.edgeDart (M.surface.graph.toGeomEdge (M.halfDart f i)))) =
        α (M.halfDartSrc f i) + α (M.halfDartSrc f (finRotate (M.surface.sides f) i)) := by
      rw [← M.halfDartTgt_eq_halfDartSrc_finRotate, PolygonalMesh.halfDartTgt_def,
        PolygonalMesh.halfDartSrc_def]
      by_cases hd : M.halfDart f i ∈ M.edgeOrient
      · have hEq : M.halfDart f i =
            M.edgeDart (M.surface.graph.toGeomEdge (M.halfDart f i)) :=
          M.eq_edgeDart_of_mem hE hd rfl
        rw [← hEq]
      · have hrev : M.surface.graph.rev (M.halfDart f i) ∈ M.edgeOrient := (hE.mem_rev_iff _).2 hd
        have hEq : M.surface.graph.rev (M.halfDart f i) =
            M.edgeDart (M.surface.graph.toGeomEdge (M.halfDart f i)) :=
          M.eq_edgeDart_of_mem hE hrev (M.surface.graph.toGeomEdge_rev _)
        rw [← hEq, M.surface.graph.src_rev, M.surface.graph.tgt_rev, add_comm]
    rw [hverts]
    ring
  simp_rw [hleft, sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_add_cancel]

/-- **Leibniz rule for `1 ∧ 0` forms on general $p$-gons**:
`d₁(α¹ ∧ β⁰) = d₁ α¹ ∧ β⁰ - α¹ ∧ d₀ β⁰`. -/
theorem d1_wedge10 (hE : M.HasEdgeOrientation) (α : Cochain1 M) (β : Cochain0 M) :
    d1 M (wedge10 M α β) = wedge20 M (d1 M α) β - wedge11 M α (d0 M β) := by
  rw [← wedge01_eq_wedge10, d1_wedge01 M hE β α, ← wedge02_eq_wedge20, wedge11_skew M (d0 M β) α]
  abel

/-! ### Constant $0$-forms and conditional associativity -/

@[simp] theorem wedge00_const_left (c : ℝ) (β : Cochain0 M) :
    wedge00 M (fun _ ↦ c) β = c • β := by
  ext v; simp

@[simp] theorem wedge01_const_left (c : ℝ) (β : Cochain1 M) :
    wedge01 M (fun _ ↦ c) β = c • β := by
  ext e
  simp only [wedge01_apply, Pi.smul_apply, smul_eq_mul]
  ring

@[simp] theorem wedge10_const_right (α : Cochain1 M) (c : ℝ) :
    wedge10 M α (fun _ ↦ c) = c • α := by
  rw [← wedge01_eq_wedge10, wedge01_const_left]

@[simp] theorem wedge02_const_left (c : ℝ) (ω : Cochain2 M) :
    wedge02 M (fun _ ↦ c) ω = c • ω := by
  ext f
  simp only [wedge02_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Pi.smul_apply, smul_eq_mul]
  have hne : (M.surface.sides f : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (M.surface.sides_pos f).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

@[simp] theorem wedge20_const_right (ω : Cochain2 M) (c : ℝ) :
    wedge20 M ω (fun _ ↦ c) = c • ω := by
  rw [← wedge02_eq_wedge20, wedge02_const_left]

/-- Triple wedge product of three `0`-forms is unconditionally associative. -/
theorem wedge00_assoc (α β γ : Cochain0 M) :
    wedge00 M (wedge00 M α β) γ = wedge00 M α (wedge00 M β γ) := by
  ext v; simp [mul_assoc]

/-- Associativity `(α⁰ ∧ β⁰) ∧ γ¹ = α⁰ ∧ (β⁰ ∧ γ¹)` holds whenever `α⁰` (or symmetrically
`β⁰`) is closed (`d₀ α = 0`). -/
theorem wedge00_wedge01_assoc_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    {α : Cochain0 M} (hα : d0 M α = 0) (β : Cochain0 M) (γ : Cochain1 M) :
    wedge01 M (wedge00 M α β) γ = wedge01 M α (wedge01 M β γ) := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  have hc : α = fun _ ↦ α v₀ := funext fun v ↦ eq_const_of_d0_eq_zero M hE hα v₀ v
  rw [hc, wedge00_const_left, wedge01_const_left, map_smul, LinearMap.smul_apply]

/-- Associativity `(α⁰ ∧ β⁰) ∧ ω² = α⁰ ∧ (β⁰ ∧ ω²)` holds whenever `α⁰` is closed (`d₀ α = 0`). -/
theorem wedge00_wedge02_assoc_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    {α : Cochain0 M} (hα : d0 M α = 0) (β : Cochain0 M) (ω : Cochain2 M) :
    wedge02 M (wedge00 M α β) ω = wedge02 M α (wedge02 M β ω) := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  have hc : α = fun _ ↦ α v₀ := funext fun v ↦ eq_const_of_d0_eq_zero M hE hα v₀ v
  rw [hc, wedge00_const_left, wedge02_const_left, map_smul, LinearMap.smul_apply]

/-- Associativity `(α⁰ ∧ β¹) ∧ γ¹ = α⁰ ∧ (β¹ ∧ γ¹)` holds whenever `α⁰` is closed (`d₀ α = 0`). -/
theorem wedge01_wedge11_assoc_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    {α : Cochain0 M} (hα : d0 M α = 0) (β γ : Cochain1 M) :
    wedge11 M (wedge01 M α β) γ = wedge02 M α (wedge11 M β γ) := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  have hc : α = fun _ ↦ α v₀ := funext fun v ↦ eq_const_of_d0_eq_zero M hE hα v₀ v
  rw [hc, wedge01_const_left, map_smul, LinearMap.smul_apply, wedge02_const_left]

/-- Associativity `(α⁰ ∧ β⁰) ∧ γ¹ = α⁰ ∧ (β⁰ ∧ γ¹)` when `β⁰` is closed (`d₀ β = 0`). -/
theorem wedge00_wedge01_assoc_of_d0_eq_zero_right (hE : M.HasEdgeOrientation)
    (α : Cochain0 M) {β : Cochain0 M} (hβ : d0 M β = 0) (γ : Cochain1 M) :
    wedge01 M (wedge00 M α β) γ = wedge01 M α (wedge01 M β γ) := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  have hc : β = fun _ ↦ β v₀ := funext fun v ↦ eq_const_of_d0_eq_zero M hE hβ v₀ v
  rw [hc, wedge00_comm, wedge00_const_left, wedge01_const_left, map_smul, LinearMap.smul_apply,
    map_smul]

/-- Associativity `(α⁰ ∧ β⁰) ∧ ω² = α⁰ ∧ (β⁰ ∧ ω²)` when `β⁰` is closed (`d₀ β = 0`). -/
theorem wedge00_wedge02_assoc_of_d0_eq_zero_right (hE : M.HasEdgeOrientation)
    (α : Cochain0 M) {β : Cochain0 M} (hβ : d0 M β = 0) (ω : Cochain2 M) :
    wedge02 M (wedge00 M α β) ω = wedge02 M α (wedge02 M β ω) := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  have hc : β = fun _ ↦ β v₀ := funext fun v ↦ eq_const_of_d0_eq_zero M hE hβ v₀ v
  rw [hc, wedge00_comm, wedge00_const_left, wedge02_const_left, map_smul, LinearMap.smul_apply,
    map_smul]

/-- Associativity `(α⁰ ∧ β¹) ∧ γ⁰ = α⁰ ∧ (β¹ ∧ γ⁰)` when `α⁰` is closed (`d₀ α = 0`). -/
theorem wedge01_wedge10_assoc_of_d0_eq_zero_left (hE : M.HasEdgeOrientation)
    {α : Cochain0 M} (hα : d0 M α = 0) (β : Cochain1 M) (γ : Cochain0 M) :
    wedge10 M (wedge01 M α β) γ = wedge01 M α (wedge10 M β γ) := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  have hc : α = fun _ ↦ α v₀ := funext fun v ↦ eq_const_of_d0_eq_zero M hE hα v₀ v
  rw [hc, wedge01_const_left, wedge01_const_left, map_smul, LinearMap.smul_apply]

/-- Associativity `(α⁰ ∧ β¹) ∧ γ⁰ = α⁰ ∧ (β¹ ∧ γ⁰)` when `γ⁰` is closed (`d₀ γ = 0`). -/
theorem wedge01_wedge10_assoc_of_d0_eq_zero_right (hE : M.HasEdgeOrientation)
    (α : Cochain0 M) (β : Cochain1 M) {γ : Cochain0 M} (hγ : d0 M γ = 0) :
    wedge10 M (wedge01 M α β) γ = wedge01 M α (wedge10 M β γ) := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  have hc : γ = fun _ ↦ γ v₀ := funext fun v ↦ eq_const_of_d0_eq_zero M hE hγ v₀ v
  rw [hc, wedge10_const_right, wedge10_const_right, map_smul]

/-- Associativity `(β¹ ∧ α⁰) ∧ γ¹ = β¹ ∧ (α⁰ ∧ γ¹)` when `α⁰` is closed (`d₀ α = 0`). -/
theorem wedge10_wedge11_assoc_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (β : Cochain1 M) {α : Cochain0 M} (hα : d0 M α = 0) (γ : Cochain1 M) :
    wedge11 M (wedge10 M β α) γ = wedge11 M β (wedge01 M α γ) := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  have hc : α = fun _ ↦ α v₀ := funext fun v ↦ eq_const_of_d0_eq_zero M hE hα v₀ v
  rw [hc, wedge10_const_right, wedge01_const_left, map_smul, map_smul, LinearMap.smul_apply]

/-- Associativity `(α¹ ∧ β¹) ∧ γ⁰ = α¹ ∧ (β¹ ∧ γ⁰)` when `γ⁰` is closed (`d₀ γ = 0`). -/
theorem wedge11_wedge20_assoc_of_d0_eq_zero (hE : M.HasEdgeOrientation)
    (α β : Cochain1 M) {γ : Cochain0 M} (hγ : d0 M γ = 0) :
    wedge20 M (wedge11 M α β) γ = wedge11 M α (wedge10 M β γ) := by
  obtain ⟨v₀⟩ := (M.surface.graph.connected_iff.1 M.surface.connected).1
  have hc : γ = fun _ ↦ γ v₀ := funext fun v ↦ eq_const_of_d0_eq_zero M hE hγ v₀ v
  rw [hc, wedge20_const_right, wedge10_const_right, map_smul]

/-- On an edge with nonvanishing `1`-form `γ e ≠ 0`, `(α⁰ ∧ β⁰) ∧ γ¹` agrees with
`α⁰ ∧ (β⁰ ∧ γ¹)` at `e` iff `(α u - α v)(β u - β v) = 0`. -/
theorem wedge00_wedge01_eq_iff (α β : Cochain0 M) (γ : Cochain1 M) (e : M.E) (hγ : γ e ≠ 0) :
    wedge01 M (wedge00 M α β) γ e = wedge01 M α (wedge01 M β γ) e ↔
      (α (M.surface.graph.src (M.edgeDart e)) - α (M.surface.graph.tgt (M.edgeDart e))) *
        (β (M.surface.graph.src (M.edgeDart e)) - β (M.surface.graph.tgt (M.edgeDart e))) = 0 := by
  simp only [wedge01_apply, wedge00_apply]
  set au := α (M.surface.graph.src (M.edgeDart e))
  set av := α (M.surface.graph.tgt (M.edgeDart e))
  set bu := β (M.surface.graph.src (M.edgeDart e))
  set bv := β (M.surface.graph.tgt (M.edgeDart e))
  have hid : (2 : ℝ)⁻¹ * (au * bu + av * bv) * γ e -
      (2 : ℝ)⁻¹ * (au + av) * ((2 : ℝ)⁻¹ * (bu + bv) * γ e) =
      (4 : ℝ)⁻¹ * ((au - av) * (bu - bv)) * γ e := by ring
  rw [← sub_eq_zero, hid, mul_eq_zero, mul_eq_zero]
  simp [hγ]

/-! ### Discretization of continuous differential forms (Section 3.1.1) -/

/-- Pointwise evaluation discretization `α⁰(v) = A(v)` of a continuous `0`-form on `ℝ³`. -/
def discretize0 (A : EuclideanSpace ℝ (Fin 3) → ℝ) : Cochain0 M :=
  fun v ↦ A (M.pos v)

theorem discretize0_apply (A : EuclideanSpace ℝ (Fin 3) → ℝ) (v : M.V) :
    discretize0 M A v = A (M.pos v) := (rfl)

@[simp] theorem discretize0_const (c : ℝ) : discretize0 M (fun _ ↦ c) = fun _ ↦ c := by
  ext v; rfl

/-- Line-integral discretization `β¹(e) = ∫₀¹ B(v₀ + t (v₁ - v₀)) (v₁ - v₀) dt` of an ambient
continuous `1`-form on `ℝ³` along each oriented edge. -/
def discretize1 (B : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) : Cochain1 M :=
  fun e ↦
    ∫ t in (0 : ℝ)..1,
      B (M.pos (M.surface.graph.src (M.edgeDart e)) + t • M.edgeVec e) (M.edgeVec e)

theorem discretize1_apply (B : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
    (e : M.E) :
    discretize1 M B e =
      ∫ t in (0 : ℝ)..1,
        B (M.pos (M.surface.graph.src (M.edgeDart e)) + t • M.edgeVec e) (M.edgeVec e) :=
  (rfl)

@[simp] theorem discretize1_const (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (e : M.E) :
    discretize1 M (fun _ ↦ L) e = L (M.edgeVec e) := by
  simp [discretize1_apply]

/-- Centroid fan triangulation integral `ω²(f) = ∑ᵢ ∫_{(C, v_i, v_{i+1})} Ω` of an ambient
continuous `2`-form on `ℝ³` over triangles from the face centroid to each boundary edge. -/
def discretize2
    (Ω : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ)) :
    Cochain2 M :=
  fun f ↦
    ∑ i : Fin (M.surface.sides f),
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
        Ω (M.faceCentroid f +
            u • (M.pos (M.halfDartSrc f i) - M.faceCentroid f) +
            v • (M.pos (M.halfDartTgt f i) - M.faceCentroid f))
          ![M.pos (M.halfDartSrc f i) - M.faceCentroid f,
            M.pos (M.halfDartTgt f i) - M.faceCentroid f]

theorem discretize2_apply
    (Ω : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ)) (f : M.F) :
    discretize2 M Ω f =
      ∑ i : Fin (M.surface.sides f),
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
          Ω (M.faceCentroid f +
              u • (M.pos (M.halfDartSrc f i) - M.faceCentroid f) +
              v • (M.pos (M.halfDartTgt f i) - M.faceCentroid f))
            ![M.pos (M.halfDartSrc f i) - M.faceCentroid f,
              M.pos (M.halfDartTgt f i) - M.faceCentroid f] :=
  (rfl)

/-- A constant ambient `2`-form evaluates on face `f` to `Ω_const` paired with the fan triangles
times `1/2`. -/
theorem discretize2_const
    (Ω₀ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ) (f : M.F) :
    discretize2 M (fun _ ↦ Ω₀) f =
      (2 : ℝ)⁻¹ * ∑ i : Fin (M.surface.sides f),
        Ω₀ ![M.pos (M.halfDartSrc f i) - M.faceCentroid f,
          M.pos (M.halfDartTgt f i) - M.faceCentroid f] := by
  simp only [discretize2_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint : (∫ u in (0 : ℝ)..1,
      (1 - u) * Ω₀ ![M.pos (M.halfDartSrc f i) - M.faceCentroid f,
        M.pos (M.halfDartTgt f i) - M.faceCentroid f]) =
      (∫ u in (0 : ℝ)..1, (1 - u)) *
        Ω₀ ![M.pos (M.halfDartSrc f i) - M.faceCentroid f,
          M.pos (M.halfDartTgt f i) - M.faceCentroid f] :=
    intervalIntegral.integral_mul_const _ _
  have hhalf : ∫ u in (0 : ℝ)..1, (1 - u) = (2 : ℝ)⁻¹ := by
    have hsym : (∫ u in (0 : ℝ)..1, (1 - u)) = ∫ u in (0 : ℝ)..1, u := by
      simpa using
        intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (f := fun u : ℝ ↦ u) 1
    have hsub : (∫ u in (0 : ℝ)..1, (1 - u)) =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ u in (0 : ℝ)..1, u :=
      intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable 0 1)
        (continuous_id.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hsub
    linarith
  rw [hint, hhalf, mul_comm (2 : ℝ)⁻¹ _]

end WedgeOperators

section PlanarExactness

open scoped EuclideanGeometry RealInnerProductSpace

/-- Universal planar polygon midpoint-edge identity: for `q : Fin p → ℝ²` and
relative edge midpoint `b_i = (1/2)(q_i + q_{i+1}) - (1/p) ∑_r q_r`,
`∑ i, ⟪w, b_i⟫ • (q_{i+1} - q_i) = ((Polygon.mk q).signedArea stdPlaneOrientation) • rot90 w`. -/
theorem sum_inner_edgeMidpointRel2D_smul_diff {p : ℕ}
    (q : Fin p → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) :
    (∑ i : Fin p,
        ⟪w, (2 : ℝ)⁻¹ • (q i + q (finRotate p i)) - (p : ℝ)⁻¹ • ∑ r : Fin p, q r⟫ •
          (q (finRotate p i) - q i)) =
      ((Polygon.mk q).signedArea EuclideanGeometry.stdPlaneOrientation) • rot90 w := by
  set c := (p : ℝ)⁻¹ • ∑ r : Fin p, q r
  have hsub : ∀ i : Fin p,
      ⟪w, (2 : ℝ)⁻¹ • (q i + q (finRotate p i)) - c⟫ • (q (finRotate p i) - q i) =
      ⟪w, (2 : ℝ)⁻¹ • (q i + q (finRotate p i))⟫ • (q (finRotate p i) - q i) -
        ⟪w, c⟫ • (q (finRotate p i) - q i) := fun i ↦ by
    rw [inner_sub_right, sub_smul]
  have hc0 : (∑ i : Fin p, ⟪w, c⟫ • (q (finRotate p i) - q i)) = 0 := by
    rw [← Finset.smul_sum, Finset.sum_sub_distrib,
      Equiv.sum_comp (finRotate p) q, sub_self, smul_zero]
  simp_rw [hsub, Finset.sum_sub_distrib, hc0, sub_zero]
  have hsumk : ∀ (k : Fin 2) (g : Fin p → EuclideanSpace ℝ (Fin 2)),
      (∑ i : Fin p, g i) k = ∑ i : Fin p, g i k := fun k g ↦ by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have htrap := Polygon.signedArea_stdPlaneOrientation_eq_trapezoid ⟨q⟩
  have hnydx := Polygon.signedArea_stdPlaneOrientation_eq_sum_neg_y_dx ⟨q⟩
  ext k
  rw [hsumk k, PiLp.smul_apply, smul_eq_mul]
  fin_cases k
  · have htel : ∑ i : Fin p, (q i 0 + q (finRotate p i) 0) * (q (finRotate p i) 0 - q i 0) =
        0 := by
      have hid : ∀ i : Fin p, (q i 0 + q (finRotate p i) 0) * (q (finRotate p i) 0 - q i 0) =
          q (finRotate p i) 0 ^ 2 - q i 0 ^ 2 := fun _ ↦ by ring
      simp_rw [hid, Finset.sum_sub_distrib,
        Equiv.sum_comp (finRotate p) (fun j ↦ q j 0 ^ 2), sub_self]
    simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      smul_eq_mul, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, rot90_apply_zero]
    have hsplit : ∑ i : Fin p,
        2⁻¹ * ((q i 0 + q (finRotate p i) 0) * w 0 +
            (q i 1 + q (finRotate p i) 1) * w 1) * (q (finRotate p i) 0 - q i 0) =
        (2 : ℝ)⁻¹ * w 0 *
            ∑ i : Fin p, (q i 0 + q (finRotate p i) 0) * (q (finRotate p i) 0 - q i 0) -
          w 1 * ((2 : ℝ)⁻¹ *
            ∑ i : Fin p, (q i 1 + q (finRotate p i) 1) * (q i 0 - q (finRotate p i) 0)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit, htel, mul_zero, zero_sub, ← hnydx]
    ring
  · have htel : ∑ i : Fin p, (q i 1 + q (finRotate p i) 1) * (q (finRotate p i) 1 - q i 1) =
        0 := by
      have hid : ∀ i : Fin p, (q i 1 + q (finRotate p i) 1) * (q (finRotate p i) 1 - q i 1) =
          q (finRotate p i) 1 ^ 2 - q i 1 ^ 2 := fun _ ↦ by ring
      simp_rw [hid, Finset.sum_sub_distrib,
        Equiv.sum_comp (finRotate p) (fun j ↦ q j 1 ^ 2), sub_self]
    simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      smul_eq_mul, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, rot90_apply_one]
    have hsplit : ∑ i : Fin p,
        2⁻¹ * ((q i 0 + q (finRotate p i) 0) * w 0 +
            (q i 1 + q (finRotate p i) 1) * w 1) * (q (finRotate p i) 1 - q i 1) =
        w 0 * ((2 : ℝ)⁻¹ *
            ∑ i : Fin p, (q i 0 + q (finRotate p i) 0) * (q (finRotate p i) 1 - q i 1)) +
          (2 : ℝ)⁻¹ * w 1 *
            ∑ i : Fin p, (q i 1 + q (finRotate p i) 1) * (q (finRotate p i) 1 - q i 1) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit, htel, mul_zero, add_zero, ← htrap]
    ring

/-- Constant planar covector `w♭ = ⟪planarLift w, ·⟫` on `ℝ³`. -/
def planarCovector (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  innerSL ℝ (planarLift w)

theorem planarCovector_def (w : EuclideanSpace ℝ (Fin 2)) :
    planarCovector w = innerSL ℝ (planarLift w) := (rfl)

@[simp] theorem planarCovector_apply (w : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 3)) :
    planarCovector w u = ⟪planarLift w, u⟫ := (rfl)

/-- On an edge-oriented mesh, halfedge evaluation of `discretize1 M (fun _ ↦ planarCovector w)`
around face `f` equals `⟪planarLift w, M.halfDartVec f j⟫`. -/
theorem halfEval_discretize1_planarCovector (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (w : EuclideanSpace ℝ (Fin 2)) (f : M.F) (j : Fin (M.surface.sides f)) :
    halfEval M (discretize1 M (fun _ ↦ planarCovector w)) f j =
      ⟪planarLift w, M.halfDartVec f j⟫ := by
  rw [halfEval_def, discretize1_const, planarCovector_apply,
    M.halfDartVec_eq_dartSign_smul_edgeVec hE f j, inner_smul_right]

/-- Constant planar area `2`-form `dx ∧ dy` on `ℝ³`, mapping `(u, v)` to `u 0 * v 1 - u 1 * v 0`. -/
def planarAreaForm : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    (Matrix.detRowAlternating.compLinearMap
      { toFun u := ![u 0, u 1]
        map_add' u v := by ext i; fin_cases i <;> simp
        map_smul' c u := by ext i; fin_cases i <;> simp })

@[simp] theorem planarAreaForm_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    planarAreaForm ![u, v] = u 0 * v 1 - u 1 * v 0 := by
  rw [planarAreaForm, AlternatingMap.coe_toContinuousAlternatingMap,
    AlternatingMap.compLinearMap_apply]
  change (Matrix.of ![ ![u 0, u 1], ![v 0, v 1] ]).det = u 0 * v 1 - u 1 * v 0
  rw [Matrix.det_fin_two]
  simp

/-- Discretizing the constant planar `2`-form `dx ∧ dy` on any planar mesh evaluates on each face
`f` to its oriented signed area. -/
theorem discretize2_planarAreaForm (M : PolygonalMesh)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (f : M.F) :
    discretize2 M (fun _ ↦ planarAreaForm) f =
      (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation := by
  rw [discretize2_const, Polygon.signedArea_def]
  set C2 : EuclideanSpace ℝ (Fin 2) :=
    (M.surface.sides f : ℝ)⁻¹ • ∑ i : Fin (M.surface.sides f), pos2 (M.halfDartSrc f i)
  rw [Polygon.shoelace_eq_shoelaceAt EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self C2,
    Polygon.shoelaceAt_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hC : M.faceCentroid f = planarLift C2 := by
    rw [PolygonalMesh.faceCentroid_def, hpos, planarLift_smul]
    congr 1
    induction (Finset.univ : Finset (Fin (M.surface.sides f))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hC, hpos, PolygonalMesh.halfDartTgt_eq_halfDartSrc_finRotate]
  simp [planarAreaForm_apply, PolygonalMesh.facePolygon2D_apply,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]

/-- **Planar constant 1-form `wedge11` exactness**: on any edge-oriented planar mesh,
`(u^♭ ∧ v^♭)(f) = signedArea(f) * (dx ∧ dy)(u, v)`. -/
theorem wedge11_discretize1_planarCovector (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v))
    (u v : EuclideanSpace ℝ (Fin 2)) (f : M.F) :
    wedge11 M (discretize1 M (fun _ ↦ planarCovector u))
        (discretize1 M (fun _ ↦ planarCovector v)) f =
      (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation *
        EuclideanGeometry.stdPlaneOrientation.areaForm u v := by
  rw [wedge11_apply_eq_dotProduct, dotProduct]
  have hR : ∀ i : Fin (M.surface.sides f),
      (rMatrix (M.surface.sides f) *ᵥ
        faceProlong M f (discretize1 M (fun _ ↦ planarCovector v))) i =
      -⟪v, (2 : ℝ)⁻¹ • (pos2 (M.halfDartSrc f i) +
          pos2 (M.halfDartSrc f (finRotate (M.surface.sides f) i))) -
          (M.surface.sides f : ℝ)⁻¹ •
            ∑ r : Fin (M.surface.sides f), pos2 (M.halfDartSrc f r)⟫ := by
    intro i
    simp_rw [mulVec, dotProduct, faceProlong_apply,
      halfEval_discretize1_planarCovector M hE v f]
    have hin : ∀ j : Fin (M.surface.sides f),
        rMatrix (M.surface.sides f) i j * ⟪planarLift v, M.halfDartVec f j⟫ =
        ⟪planarLift v, rMatrix (M.surface.sides f) i j • M.halfDartVec f j⟫ := fun j ↦ by
      rw [inner_smul_right]
    simp_rw [hin, ← inner_sum]
    have hr : ∑ j : Fin (M.surface.sides f),
        rMatrix (M.surface.sides f) i j • M.halfDartVec f j = -M.edgeMidpointRel f i :=
      congrFun (rMatrix_smul_halfDartVec M f) i
    rw [hr, inner_neg_right, PolygonalMesh.edgeMidpointRel_def, PolygonalMesh.faceCentroid_def,
      PolygonalMesh.halfDartTgt_eq_halfDartSrc_finRotate, hpos]
    have hsum : ∑ r : Fin (M.surface.sides f), planarLift (pos2 (M.halfDartSrc f r)) =
        planarLift (∑ r : Fin (M.surface.sides f), pos2 (M.halfDartSrc f r)) := by
      induction (Finset.univ : Finset (Fin (M.surface.sides f))) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum, ← planarLift_add, ← planarLift_smul, ← planarLift_smul, ← planarLift_sub,
      inner_planarLift]
  simp_rw [faceProlong_apply, halfEval_discretize1_planarCovector M hE u f, hR]
  have hu : ∀ i : Fin (M.surface.sides f),
      ⟪planarLift u, M.halfDartVec f i⟫ *
        (-⟪v, (2 : ℝ)⁻¹ • (pos2 (M.halfDartSrc f i) +
            pos2 (M.halfDartSrc f (finRotate (M.surface.sides f) i))) -
            (M.surface.sides f : ℝ)⁻¹ •
              ∑ r : Fin (M.surface.sides f), pos2 (M.halfDartSrc f r)⟫) =
      -⟪u, ⟪v, (2 : ℝ)⁻¹ • ((M.facePolygon2D pos2 f).vertices i +
            (M.facePolygon2D pos2 f).vertices (finRotate (M.surface.sides f) i)) -
            (M.surface.sides f : ℝ)⁻¹ •
              ∑ r : Fin (M.surface.sides f), (M.facePolygon2D pos2 f).vertices r⟫ •
          ((M.facePolygon2D pos2 f).vertices (finRotate (M.surface.sides f) i) -
            (M.facePolygon2D pos2 f).vertices i)⟫ := fun i ↦ by
    simp only [M.facePolygon2D_apply]
    rw [PolygonalMesh.halfDartVec_def, PolygonalMesh.halfDartTgt_eq_halfDartSrc_finRotate,
      hpos, ← planarLift_sub, inner_planarLift, inner_smul_right]
    ring
  simp_rw [hu, Finset.sum_neg_distrib, ← inner_sum]
  rw [sum_inner_edgeMidpointRel2D_smul_diff]
  rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  simp only [Fin.isValue, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    rot90_apply_zero, rot90_apply_one]
  ring

/-- `wedge11` of constant planar coordinate `1`-forms `dx` and `dy` equals
`discretize2 planarAreaForm` on every edge-oriented planar mesh. -/
theorem wedge11_planar_areaForm (M : PolygonalMesh) (hE : M.HasEdgeOrientation)
    (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (hpos : M.pos = fun v ↦ planarLift (pos2 v)) :
    wedge11 M (discretize1 M (fun _ ↦ planarCovector !₂[1, 0]))
        (discretize1 M (fun _ ↦ planarCovector !₂[0, 1])) =
      discretize2 M (fun _ ↦ planarAreaForm) := by
  ext f
  rw [wedge11_discretize1_planarCovector M hE pos2 hpos !₂[1, 0] !₂[0, 1] f,
    discretize2_planarAreaForm M pos2 hpos f]
  simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]

end PlanarExactness

section WedgeOperators

variable (M : PolygonalMesh)

/-! ### Alexa--Wardetzky $L^2$ inner product matrices (Equations `eq:AWM0` and `eq:AWM1`) -/

/-- Local Alexa--Wardetzky `1`-form inner product matrix `M_f = |f|⁻¹ B_f B_fᵀ` on face `f`. -/
def awFaceMatrix (f : M.F) :
    Matrix (Fin (M.surface.sides f)) (Fin (M.surface.sides f)) ℝ :=
  fun i j ↦ (M.faceArea f)⁻¹ * @inner ℝ _ _ (M.edgeMidpointRel f i) (M.edgeMidpointRel f j)

theorem awFaceMatrix_apply (f : M.F) (i j : Fin (M.surface.sides f)) :
    awFaceMatrix M f i j =
      (M.faceArea f)⁻¹ * @inner ℝ _ _ (M.edgeMidpointRel f i) (M.edgeMidpointRel f j) :=
  (rfl)

theorem awFaceMatrix_symm (f : M.F) : (awFaceMatrix M f)ᵀ = awFaceMatrix M f := by
  ext i j
  simp only [transpose_apply, awFaceMatrix_apply, real_inner_comm]

/-- Positive semidefiniteness of the local Alexa--Wardetzky Gram matrix `M_f`. -/
theorem dotProduct_awFaceMatrix_nonneg (f : M.F) (x : Fin (M.surface.sides f) → ℝ) :
    0 ≤ dotProduct x (awFaceMatrix M f *ᵥ x) := by
  have hsum : dotProduct x (awFaceMatrix M f *ᵥ x) =
      (M.faceArea f)⁻¹ * ‖∑ i : Fin (M.surface.sides f), x i • M.edgeMidpointRel f i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial, dotProduct, mulVec, awFaceMatrix_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact mul_nonneg (inv_nonneg.2 (M.faceArea_nonneg f)) (sq_nonneg _)

/-- Alexa--Wardetzky diagonal `0`-form inner product
`(α, β)_{M₀} = ∑_v (∑_{f ≻ v} |f|/p_f) α(v) β(v)`. -/
def awM0Pairing : Cochain0 M →ₗ[ℝ] Cochain0 M →ₗ[ℝ] ℝ where
  toFun α :=
    { toFun := fun β ↦ ∑ᶠ v : M.V, M.vertexWeight v * α v * β v
      map_add' := fun β₁ β₂ ↦ by
        classical
        have hv := Fintype.ofFinite M.V
        simp only [Pi.add_apply, mul_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
      map_smul' := fun c β ↦ by
        classical
        have hv := Fintype.ofFinite M.V
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
          finsum_eq_sum_of_fintype, ← Finset.mul_sum] }
  map_add' α₁ α₂ := by
    ext β
    classical
    have hv := Fintype.ofFinite M.V
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, mul_add, add_mul,
      finsum_eq_sum_of_fintype, Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c α := by
    ext β
    classical
    have hv := Fintype.ofFinite M.V
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      finsum_eq_sum_of_fintype, Finset.mul_sum, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ by ring

@[simp] theorem awM0Pairing_apply (α β : Cochain0 M) :
    awM0Pairing M α β = ∑ᶠ v : M.V, M.vertexWeight v * α v * β v := (rfl)

theorem awM0Pairing_symm (α β : Cochain0 M) : awM0Pairing M α β = awM0Pairing M β α := by
  classical
  have hv := Fintype.ofFinite M.V
  simp only [awM0Pairing_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

theorem awM0Pairing_self_nonneg (hA : M.NonzeroFaceAreas) (α : Cochain0 M) :
    0 ≤ awM0Pairing M α α := by
  classical
  have hv := Fintype.ofFinite M.V
  have hw := M.nonzeroVertexWeights_of_nonzeroFaceAreas hA
  simp only [awM0Pairing_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  have hsq : M.vertexWeight v * α v * α v = M.vertexWeight v * (α v) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (hw.pos v).le (sq_nonneg _)

theorem awM0Pairing_eq_zero_iff (hA : M.NonzeroFaceAreas) (α : Cochain0 M) :
    awM0Pairing M α α = 0 ↔ α = 0 := by
  classical
  have hv := Fintype.ofFinite M.V
  have hw := M.nonzeroVertexWeights_of_nonzeroFaceAreas hA
  simp only [awM0Pairing_apply, finsum_eq_sum_of_fintype]
  have hnn : ∀ v ∈ (Finset.univ : Finset M.V), 0 ≤ M.vertexWeight v * α v * α v := fun v _ ↦ by
    have hsq : M.vertexWeight v * α v * α v = M.vertexWeight v * (α v) ^ 2 := by ring
    rw [hsq]; exact mul_nonneg (hw.pos v).le (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  simp only [Finset.mem_univ, forall_true_left, mul_assoc, mul_eq_zero, funext_iff, Pi.zero_apply]
  refine ⟨fun h v ↦ ?_, fun h v ↦ by simp [h v]⟩
  rcases h v with hv0 | hαv
  · exact False.elim ((hw.pos v).ne' hv0)
  · rcases hαv with h0 | h0 <;> exact h0

/-- Alexa--Wardetzky `1`-form inner product `(ε, λ)_{M₁} = ∑_f ε|_fᵀ M_f λ|_f`. -/
def awM1Pairing : Cochain1 M →ₗ[ℝ] Cochain1 M →ₗ[ℝ] ℝ where
  toFun α :=
    { toFun := fun β ↦ ∑ᶠ f : M.F, dotProduct (faceProlong M f α)
        (awFaceMatrix M f *ᵥ faceProlong M f β)
      map_add' := fun β₁ β₂ ↦ by
        classical
        have hf := Fintype.ofFinite M.F
        simp only [map_add, mulVec_add, dotProduct_add, finsum_eq_sum_of_fintype,
          Finset.sum_add_distrib]
      map_smul' := fun c β ↦ by
        classical
        have hf := Fintype.ofFinite M.F
        simp only [map_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
          finsum_eq_sum_of_fintype, ← Finset.mul_sum] }
  map_add' α₁ α₂ := by
    ext β
    classical
    have hf := Fintype.ofFinite M.F
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_dotProduct,
      finsum_eq_sum_of_fintype, Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c α := by
    ext β
    classical
    have hf := Fintype.ofFinite M.F
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_dotProduct, smul_eq_mul,
      RingHom.id_apply, finsum_eq_sum_of_fintype, ← Finset.mul_sum, LinearMap.smul_apply]

@[simp] theorem awM1Pairing_apply (α β : Cochain1 M) :
    awM1Pairing M α β =
      ∑ᶠ f : M.F, dotProduct (faceProlong M f α) (awFaceMatrix M f *ᵥ faceProlong M f β) :=
  (rfl)

theorem awM1Pairing_symm (α β : Cochain1 M) : awM1Pairing M α β = awM1Pairing M β α := by
  classical
  have hf := Fintype.ofFinite M.F
  simp only [awM1Pairing_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [dotProduct, mulVec, awFaceMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]
  ring

theorem awM1Pairing_self_nonneg (α : Cochain1 M) : 0 ≤ awM1Pairing M α α := by
  classical
  have hf := Fintype.ofFinite M.F
  simp only [awM1Pairing_apply, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun f _ ↦ dotProduct_awFaceMatrix_nonneg M f (faceProlong M f α)

/-- Alexa--Wardetzky diagonal `2`-form inner product `(ω, η)_{M₂} = ∑_f |f|⁻¹ ω(f) η(f)`. -/
def awM2Pairing : Cochain2 M →ₗ[ℝ] Cochain2 M →ₗ[ℝ] ℝ where
  toFun ω :=
    { toFun := fun η ↦ ∑ᶠ f : M.F, (M.faceArea f)⁻¹ * ω f * η f
      map_add' := fun η₁ η₂ ↦ by
        classical
        have hf := Fintype.ofFinite M.F
        simp only [Pi.add_apply, mul_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
      map_smul' := fun c η ↦ by
        classical
        have hf := Fintype.ofFinite M.F
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
          finsum_eq_sum_of_fintype, ← Finset.mul_sum] }
  map_add' ω₁ ω₂ := by
    ext η
    classical
    have hf := Fintype.ofFinite M.F
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, mul_add, add_mul,
      finsum_eq_sum_of_fintype, Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c ω := by
    ext η
    classical
    have hf := Fintype.ofFinite M.F
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      finsum_eq_sum_of_fintype, Finset.mul_sum, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun f _ ↦ by ring

@[simp] theorem awM2Pairing_apply (ω η : Cochain2 M) :
    awM2Pairing M ω η = ∑ᶠ f : M.F, (M.faceArea f)⁻¹ * ω f * η f := (rfl)

theorem awM2Pairing_symm (ω η : Cochain2 M) : awM2Pairing M ω η = awM2Pairing M η ω := by
  classical
  have hf := Fintype.ofFinite M.F
  simp only [awM2Pairing_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ ↦ by ring

theorem awM2Pairing_self_nonneg (ω : Cochain2 M) : 0 ≤ awM2Pairing M ω ω := by
  classical
  have hf := Fintype.ofFinite M.F
  simp only [awM2Pairing_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_nonneg fun f _ ↦ ?_
  have hsq : (M.faceArea f)⁻¹ * ω f * ω f = (M.faceArea f)⁻¹ * (ω f) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (inv_nonneg.2 (M.faceArea_nonneg f)) (sq_nonneg _)

theorem awM2Pairing_eq_zero_iff (hA : M.NonzeroFaceAreas) (ω : Cochain2 M) :
    awM2Pairing M ω ω = 0 ↔ ω = 0 := by
  classical
  have hf := Fintype.ofFinite M.F
  simp only [awM2Pairing_apply, finsum_eq_sum_of_fintype]
  have hnn : ∀ f ∈ (Finset.univ : Finset M.F), 0 ≤ (M.faceArea f)⁻¹ * ω f * ω f := fun f _ ↦ by
    have hsq : (M.faceArea f)⁻¹ * ω f * ω f = (M.faceArea f)⁻¹ * (ω f) ^ 2 := by ring
    rw [hsq]; exact mul_nonneg (inv_nonneg.2 (M.faceArea_nonneg f)) (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  simp only [Finset.mem_univ, forall_true_left, mul_assoc, mul_eq_zero, funext_iff, Pi.zero_apply]
  refine ⟨fun h f ↦ ?_, fun h f ↦ by simp [h f]⟩
  rcases h f with hf0 | hωf
  · exact False.elim (inv_ne_zero (hA.pos f).ne' hf0)
  · rcases hωf with h0 | h0 <;> exact h0

end WedgeOperators

end Papers.arxiv_2401_15436
