module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Rank-One Matrix Decompositions and Smooth Composition Bounds

This module formalizes the local and global rank-one symmetric matrix decomposition lemmas
and uniform third-order composition derivative bounds used in the convex integration scheme
for very weak solutions of the 2-Hessian equation.

## Main declarations

* `Papers.«arxiv-2403.09356».symDim`, `symDim_def`, `symDim_pos`: dimension `n * (n + 1) / 2` of the
  space of `n × n` real symmetric matrices.
* `Papers.«arxiv-2403.09356».rankOneMat`, `rankOneMat_def`, `rankOneMat_apply`, `rankOneMat_isSymm`,
  `rankOneMat_smul`, `mul_rankOneMat_mul_transpose`: symmetric rank-one matrix `ξ ⊗ ξ`.
* `Papers.«arxiv-2403.09356».toEntryFun`, `toEntryFun_def`, `toEntryFun_apply`: entry map from
  `Matrix (Fin n) (Fin n) ℝ` to `Fin n → Fin n → ℝ`.
* `Papers.«arxiv-2403.09356».exists_local_rankOne_decomp`: local smooth rank-one decomposition of
  symmetric matrices in a neighborhood of the identity.
* `Papers.«arxiv-2403.09356».exists_compact_rankOne_decomp`: global smooth rank-one decomposition of
  symmetric matrices on a compact spectral box `[lam * I, Lam * I]`.
* `Papers.«arxiv-2403.09356».exists_comp_iteratedFDeriv_bounds_on_closedBall`: uniform derivative
  bounds of orders `1`, `2`, and `3` for compositions `g ∘ F` on a closed ball.

## Source correspondence

* `main.tex`:
  - Lemma `\label{lem2}` (Conti--De Lellis--Székelyhidi Lemma 5.2, lines 468--477):
    `Papers.«arxiv-2403.09356».exists_local_rankOne_decomp`.
  - Lemma `\label{lem1}` (Nash Lemma 1, lines 357--366):
    `Papers.«arxiv-2403.09356».exists_compact_rankOne_decomp`.

## Formalization notes

None.
-/

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2403_09356

public section

/-! ### 1. Basic Definitions and Rank-One Matrices -/

/-- Dimension `n * (n + 1) / 2` of the vector space of `n × n` real symmetric matrices. -/
@[expose] def symDim (n : ℕ) : ℕ := n * (n + 1) / 2

theorem symDim_def (n : ℕ) : symDim n = n * (n + 1) / 2 := rfl

theorem symDim_pos {n : ℕ} (hn : 0 < n) : 0 < symDim n := by
  rw [symDim_def]
  have h : 2 ≤ n * (n + 1) := by nlinarith
  exact Nat.div_pos h (by decide)

/-- Symmetric rank-one matrix `ξ ⊗ ξ` associated with `ξ : EuclideanSpace ℝ (Fin n)`. -/
@[expose] def rankOneMat {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ξ i * ξ j

theorem rankOneMat_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    rankOneMat ξ = Matrix.of fun i j ↦ ξ i * ξ j := rfl

@[simp] theorem rankOneMat_apply {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    rankOneMat ξ i j = ξ i * ξ j := rfl

/-- Every rank-one matrix `ξ ⊗ ξ` is symmetric. -/
theorem rankOneMat_isSymm {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : (rankOneMat ξ).IsSymm := by
  ext i j; simp [mul_comm]

theorem rankOneMat_smul {n : ℕ} (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    rankOneMat (c • ξ) = (c ^ 2) • rankOneMat ξ := by
  ext i j
  simp only [rankOneMat_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

theorem mul_rankOneMat_mul_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Q * rankOneMat ξ * Qᵀ = rankOneMat (WithLp.toLp 2 (Q *ᵥ ξ)) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  calc
    ∑ k : Fin n, (∑ l : Fin n, Q i l * (ξ l * ξ k)) * Q j k
      = ∑ k : Fin n, ∑ l : Fin n, (Q i l * ξ l) * (Q j k * ξ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : Fin n, ∑ k : Fin n, (Q i l * ξ l) * (Q j k * ξ k) := Finset.sum_comm
    _ = (∑ l : Fin n, Q i l * ξ l) * (∑ k : Fin n, Q j k * ξ k) := by
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]

/-- Canonical view of a real `n × n` matrix as an entry function in `Fin n → Fin n → ℝ`. -/
@[expose] def toEntryFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → Fin n → ℝ :=
  fun i j ↦ A i j

theorem toEntryFun_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    toEntryFun A = fun i j ↦ A i j := rfl

@[simp] theorem toEntryFun_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    toEntryFun A i j = A i j := rfl

/-! ### 2. Symmetric Matrix Basis and Explicit Dual Functionals -/

private abbrev SymPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≤ p.2}

private def symPairEquivSigma (n : ℕ) : SymPair n ≃ (j : Fin n) × Fin (j.1 + 1) where
  toFun p := ⟨p.1.2, ⟨p.1.1.1, Nat.lt_succ_of_le p.2⟩⟩
  invFun q :=
    ⟨(⟨q.2.1, by have h1 := q.2.2; have h2 := q.1.2; omega⟩, q.1),
      by have h1 := q.2.2; change q.2.1 ≤ q.1.1; omega⟩
  left_inv p := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
  right_inv q := by rcases q with ⟨j, ⟨i, hi⟩⟩; rfl

private lemma card_symPair (n : ℕ) : Fintype.card (SymPair n) = symDim n := by
  rw [symDim_def, Fintype.card_congr (symPairEquivSigma n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j + 1) n]
  have h := hsum n; omega

private lemma sum_symPair_eq {n : ℕ} (f : SymPair n → ℝ) :
    (∑ p : SymPair n, f p) =
      ∑ i : Fin n, ∑ j : Fin n, if h : i ≤ j then f ⟨(i, j), h⟩ else 0 := by
  let g : Fin n × Fin n → ℝ := fun q ↦ if h : q.1 ≤ q.2 then f ⟨q, h⟩ else 0
  change (∑ p : SymPair n, f p) = ∑ i : Fin n, ∑ j : Fin n, g (i, j)
  rw [← Fintype.sum_prod_type g]
  have hfilt : (∑ q : Fin n × Fin n, g q) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 ≤ q.2), g q := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [g]; split_ifs <;> rfl
  rw [hfilt]
  refine Finset.sum_bij (fun p _ ↦ p.1) (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
    (fun p _ ↦ by simp [g, p.2])

private lemma sum_symPair_eq_self {n : ℕ} (a : Fin n) (g : SymPair n → ℝ) :
    (∑ p : SymPair n, if p.1.1 = a ∧ p.1.2 = a then g p else 0) = g ⟨(a, a), le_rfl⟩ := by
  rw [Finset.sum_eq_single (⟨(a, a), le_rfl⟩ : SymPair n)]
  · simp
  · intro p _ hp
    split_ifs with h
    · exfalso; apply hp; ext <;> [exact congrArg Fin.val h.1; exact congrArg Fin.val h.2]
    · rfl
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma sum_symPair_row_lt {n : ℕ} (a : Fin n) (g : Fin n → ℝ) :
    (∑ p : SymPair n, if p.1.1 = a ∧ p.1.1 < p.1.2 then g p.1.2 else 0) =
      ∑ j : Fin n, if a < j then g j else 0 := by
  rw [sum_symPair_eq, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h2 : a < j
    · simp only [h2.le, ↓reduceDIte, true_and, h2, ↓reduceIte]
    · by_cases h1 : a ≤ j <;> simp only [h1, h2, ↓reduceDIte, true_and, ↓reduceIte]
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij h <;> [exact False.elim (hia h.1); rfl; rfl]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma sum_symPair_col_lt {n : ℕ} (a : Fin n) (g : Fin n → ℝ) :
    (∑ p : SymPair n, if p.1.2 = a ∧ p.1.1 < p.1.2 then g p.1.1 else 0) =
      ∑ i : Fin n, if i < a then g i else 0 := by
  rw [sum_symPair_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · by_cases h2 : i < a
    · simp only [h2.le, ↓reduceDIte, true_and, h2, ↓reduceIte]
    · by_cases h1 : i ≤ a <;> simp only [h1, h2, ↓reduceDIte, true_and, ↓reduceIte]
  · intro j _ hja; split_ifs with hij h <;> [exact False.elim (hja h.1); rfl; rfl]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma sum_lt_add_gt_eq {n : ℕ} (a : Fin n) (g : Fin n → ℝ) :
    (∑ j : Fin n, if a < j then g j else 0) + (∑ i : Fin n, if i < a then g i else 0) =
      ∑ k : Fin n, if k = a then 0 else g k := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_trichotomy k a with hlt | rfl | hgt
  · simp [hlt.ne, hlt, hlt.not_gt]
  · simp
  · simp [hgt.ne', hgt, hgt.not_gt]

private noncomputable def basisVec {n : ℕ} (p : SymPair n) : EuclideanSpace ℝ (Fin n) :=
  if p.1.1 = p.1.2 then EuclideanSpace.single p.1.1 (1 : ℝ)
  else (1 / Real.sqrt 2) •
    (EuclideanSpace.single p.1.1 (1 : ℝ) + EuclideanSpace.single p.1.2 (1 : ℝ))

private lemma basisVec_ne_zero {n : ℕ} (p : SymPair n) : basisVec p ≠ 0 := by
  intro h
  have hcoord : basisVec p p.1.1 = 0 := by simp [h]
  unfold basisVec at hcoord
  by_cases heq : p.1.1 = p.1.2
  · simp [heq, EuclideanSpace.single] at hcoord
  · simp [heq, EuclideanSpace.single, PiLp.add_apply] at hcoord

private lemma rankOneMat_basisVec_apply {n : ℕ} (p : SymPair n) (a b : Fin n) :
    rankOneMat (basisVec p) a b =
      if p.1.1 = p.1.2 then
        (if a = p.1.1 ∧ b = p.1.1 then (1 : ℝ) else 0)
      else
        (1 / 2 : ℝ) *
          (((if a = p.1.1 then (1 : ℝ) else 0) + (if a = p.1.2 then 1 else 0)) *
           ((if b = p.1.1 then (1 : ℝ) else 0) + (if b = p.1.2 then 1 else 0))) := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  dsimp only
  by_cases heq : i = j
  · subst heq
    simp only [basisVec, ↓reduceIte, rankOneMat_apply, EuclideanSpace.single, PiLp.single_apply]
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
  · simp only [basisVec, heq, ↓reduceIte, rankOneMat_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), ← one_div]
    calc
      1 / Real.sqrt 2 * ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) *
          (1 / Real.sqrt 2 * ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0)))
        = (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) *
            (((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) *
             ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0))) := by ring
      _ = _ := by rw [hsq]

private noncomputable def dualFunc {n : ℕ} (p : SymPair n) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if p.1.1 = p.1.2 then
    M p.1.1 p.1.1 - ∑ k : Fin n, if k = p.1.1 then 0 else M p.1.1 k
  else
    2 * M p.1.1 p.1.2

private noncomputable def dualLinearMap {n : ℕ} (p : SymPair n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun := dualFunc p
  map_add' A B := by
    unfold dualFunc
    split_ifs
    · have hite : ∀ k : Fin n, (if k = p.1.1 then (0 : ℝ) else A p.1.1 k + B p.1.1 k) =
          (if k = p.1.1 then 0 else A p.1.1 k) + (if k = p.1.1 then 0 else B p.1.1 k) :=
        fun k ↦ by split_ifs <;> ring
      simp only [Matrix.add_apply]; simp_rw [hite, Finset.sum_add_distrib]; ring
    · simp only [Matrix.add_apply]; ring
  map_smul' c A := by
    unfold dualFunc
    split_ifs
    · have hite : ∀ k : Fin n, (if k = p.1.1 then (0 : ℝ) else c * A p.1.1 k) =
          c * (if k = p.1.1 then 0 else A p.1.1 k) := fun k ↦ by split_ifs <;> ring
      simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      simp_rw [hite, ← Finset.mul_sum]; ring
    · simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma sum_off_diag_basis_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (∑ r : Fin n, if r = a then (0 : ℝ) else
      (1 / 2 : ℝ) * (1 * ((if r = a then 1 else 0) + (if r = b then 1 else 0)))) = 1 / 2 := by
  rw [Finset.sum_eq_single b]
  · simp [hab.symm]
  · intro r _ hrb; split_ifs <;> simp_all
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

private lemma dualFunc_basisMat {n : ℕ} (q p : SymPair n) :
    dualFunc q (rankOneMat (basisVec p)) = if q = p then 1 else 0 := by
  rcases q with ⟨⟨k, l⟩, hkl⟩
  rcases p with ⟨⟨i, j⟩, hij⟩
  unfold dualFunc; dsimp only; simp only [rankOneMat_basisVec_apply]
  by_cases hkl_eq : k = l <;> by_cases hij_eq : i = j
  · subst hkl_eq hij_eq; simp only [↓reduceIte]
    have hsum0 : (∑ r : Fin n, if r = k then (0 : ℝ) else
        if k = i ∧ r = i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> simp_all
    rw [hsum0, sub_zero]
    by_cases hki : k = i
    · subst hki; simp
    · have hqp : (⟨(k, k), hkl⟩ : SymPair n) ≠ ⟨(i, i), hij⟩ := fun h ↦ hki (by cases h; rfl)
      simp [hki, hqp]
  · subst hkl_eq
    have hij_lt : i < j := lt_of_le_of_ne hij hij_eq
    have hne : (⟨(k, k), hkl⟩ : SymPair n) ≠ ⟨(i, j), hij⟩ := fun h ↦ hij_eq (by cases h; rfl)
    simp only [hij_eq, ↓reduceIte, hne]
    by_cases hki : k = i
    · subst k
      have hsub : (if i = i then (1 : ℝ) else 0) + (if i = j then 1 else 0) = 1 := by
        simp [hij_lt.ne]
      rw [hsub, sum_off_diag_basis_pair hij_lt.ne]; ring
    · by_cases hkj : k = j
      · subst k
        have hsub : (if j = i then (1 : ℝ) else 0) + (if j = j then 1 else 0) = 1 := by
          simp [hij_lt.ne']
        have hsum : (∑ r : Fin n, if r = j then (0 : ℝ) else (1 / 2 : ℝ) *
            (1 * ((if r = i then 1 else 0) + (if r = j then 1 else 0)))) = 1 / 2 := by
          simpa [add_comm] using sum_off_diag_basis_pair hij_lt.ne'
        rw [hsub, hsum]; ring
      · have hz : (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) = 0 := by
          simp [hki, hkj]
        rw [hz]; simp
  · subst hij_eq
    have hkl_lt : k < l := lt_of_le_of_ne hkl hkl_eq
    have hne : (⟨(k, l), hkl⟩ : SymPair n) ≠ ⟨(i, i), hij⟩ := fun h ↦ hkl_eq (by cases h; rfl)
    simp only [hkl_eq, ↓reduceIte, hne]
    split_ifs with hk
    · exfalso; exact hkl_lt.ne (hk.1.trans hk.2.symm)
    · ring
  · have hkl_lt : k < l := lt_of_le_of_ne hkl hkl_eq
    have hij_lt : i < j := lt_of_le_of_ne hij hij_eq
    simp only [hkl_eq, ↓reduceIte, hij_eq]
    have h1 : 2 * ((1 / 2 : ℝ) *
        (((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) *
         ((if l = i then 1 else 0) + (if l = j then 1 else 0)))) =
        ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) *
        ((if l = i then 1 else 0) + (if l = j then 1 else 0)) := by ring
    rw [h1]
    by_cases h_eq : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := h_eq; simp [hij_lt.ne, hij_lt.ne']
    · have hne : (⟨(k, l), hkl⟩ : SymPair n) ≠ ⟨(i, j), hij⟩ :=
        fun h ↦ h_eq (by cases h; exact ⟨rfl, rfl⟩)
      simp only [hne, ↓reduceIte]
      by_cases hki : k = i
      · have hlj : l ≠ j := fun h ↦ h_eq ⟨hki, h⟩
        have hli : l ≠ i := fun h ↦ hkl_lt.ne (hki.trans h.symm)
        simp [hki, hij_lt.ne, hli, hlj]
      · by_cases hkj : k = j
        · have hli : l ≠ i := fun h ↦ absurd hkl_lt (not_lt.mpr (h ▸ hkj ▸ hij_lt.le))
          have hlj : l ≠ j := fun h ↦ hkl_lt.ne (hkj.trans h.symm)
          simp [hkj, hli, hlj]
        · simp [hki, hkj]

private lemma rankOneMat_basisVec_off_diag_zero {n : ℕ} {a b : Fin n} (hab : a < b)
    {p : SymPair n} (hp : p ≠ ⟨(a, b), hab.le⟩) :
    rankOneMat (basisVec p) a b = 0 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  rw [rankOneMat_basisVec_apply]
  by_cases hij_eq : i = j
  · subst hij_eq
    have hnot : ¬(a = i ∧ b = i) := fun h ↦ hab.ne (h.1.trans h.2.symm)
    simp [hnot]
  · have hij_lt : i < j := lt_of_le_of_ne hij hij_eq
    have hne_pair : ¬(i = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ hp (by subst h1 h2; rfl)
    have hprod0 : ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) *
        ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0)) = 0 := by
      by_cases hai : a = i
      · have hbi : b ≠ i := fun h ↦ hab.ne (hai.trans h.symm)
        have hbj : b ≠ j := fun h ↦ hne_pair ⟨hai.symm, h.symm⟩
        simp [hai, hbi, hbj]
      · by_cases haj : a = j
        · have hbi : b ≠ i := fun h ↦ absurd (hab.trans (haj ▸ h ▸ hij_lt)) (lt_irrefl a)
          have hbj : b ≠ j := fun h ↦ hab.ne (haj.trans h.symm)
          simp [haj, hbi, hbj]
        · simp [hai, haj]
    simp [hij_eq, hprod0]

private lemma symm_eq_sum_dualFunc_smul_of_lt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {a b : Fin n} (hab : a < b) :
    (∑ p : SymPair n, dualFunc p M • rankOneMat (basisVec p)) a b = M a b := by
  rw [Matrix.sum_apply]
  let p₀ : SymPair n := ⟨(a, b), hab.le⟩
  rw [Finset.sum_eq_single p₀]
  · simp only [p₀, Matrix.smul_apply, smul_eq_mul, dualFunc, hab.ne, ↓reduceIte,
      rankOneMat_basisVec_apply, hab.ne']; ring
  · intro p _ hp
    rw [Matrix.smul_apply, smul_eq_mul, rankOneMat_basisVec_off_diag_zero hab hp, mul_zero]
  · intro hp0; exact False.elim (hp0 (Finset.mem_univ p₀))

private lemma symm_eq_sum_dualFunc_smul_diag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (a : Fin n) :
    (∑ p : SymPair n, dualFunc p M • rankOneMat (basisVec p)) a a = M a a := by
  rw [Matrix.sum_apply]
  have hterm : ∀ p : SymPair n, (dualFunc p M • rankOneMat (basisVec p)) a a =
      (if p.1.1 = a ∧ p.1.2 = a then dualFunc p M else 0) +
      (if p.1.1 = a ∧ p.1.1 < p.1.2 then M a p.1.2 else 0) +
      (if p.1.2 = a ∧ p.1.1 < p.1.2 then M p.1.1 a else 0) := by
    rintro ⟨⟨i, j⟩, hij⟩
    simp only [Matrix.smul_apply, smul_eq_mul, rankOneMat_basisVec_apply]
    by_cases heq : i = j
    · subst heq; by_cases hia : i = a <;> simp [hia, Ne.symm]
    · have hlt : i < j := lt_of_le_of_ne hij heq
      unfold dualFunc
      simp only [heq, ↓reduceIte, hlt, and_true]
      by_cases hia : i = a
      · subst i; simp [hlt.ne, hlt.ne']; ring
      · by_cases hja : j = a
        · subst j; simp [hlt.ne, hlt.ne']; ring
        · simp [hia, hja, Ne.symm hia, Ne.symm hja]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_symPair_eq_self a (fun p ↦ dualFunc p M),
    sum_symPair_row_lt a (M a), sum_symPair_col_lt a (fun i ↦ M i a)]
  have hsym_col : (∑ i : Fin n, if i < a then M i a else 0) =
      ∑ i : Fin n, if i < a then M a i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> [exact hM.apply a i; rfl]
  rw [hsym_col, add_assoc, sum_lt_add_gt_eq a (M a)]
  simp only [dualFunc, ↓reduceIte]; ring

private lemma symm_eq_sum_dualFunc_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    M = ∑ p : SymPair n, dualFunc p M • rankOneMat (basisVec p) := by
  ext a b; symm
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact symm_eq_sum_dualFunc_smul_of_lt hab
  · exact symm_eq_sum_dualFunc_smul_diag hM a
  · have hsym : (∑ p : SymPair n, dualFunc p M • rankOneMat (basisVec p)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Matrix.transpose_smul, (rankOneMat_isSymm (basisVec p)).eq]
    rw [hsym.apply b a, symm_eq_sum_dualFunc_smul_of_lt hba, hM.apply a b]

/-! ### 3. Explicit Symmetric Square Root of the Basis Gram Matrix and Smooth Floor -/

private def allOnesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)

@[simp] private lemma allOnesMat_apply {n : ℕ} (i j : Fin n) : allOnesMat n i j = 1 := rfl

private lemma allOnesMat_isSymm (n : ℕ) : (allOnesMat n).IsSymm := by ext i j; rfl

private lemma allOnesMat_mul_self (n : ℕ) :
    allOnesMat n * allOnesMat n = (n : ℝ) • allOnesMat n := by
  ext i j; simp [Matrix.mul_apply, allOnesMat_apply]

private lemma add_smul_allOnesMat_mul {n : ℕ} (a b c d : ℝ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • allOnesMat n) *
        (c • 1 + d • allOnesMat n) =
      (a * c) • 1 + (a * d + b * c + (n : ℝ) * b * d) • allOnesMat n := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, smul_mul_smul_comm, one_mul, one_mul, mul_one,
    allOnesMat_mul_self, smul_smul, add_assoc]
  congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allOnesMat_apply]; ring

private lemma sum_rankOneMat_basisVec_off_diag {n : ℕ} {a b : Fin n} (hab : a < b) :
    (∑ p : SymPair n, rankOneMat (basisVec p) a b) = 1 / 2 := by
  let p₀ : SymPair n := ⟨(a, b), hab.le⟩
  rw [Finset.sum_eq_single p₀]
  · rw [rankOneMat_basisVec_apply]; simp only [p₀, hab.ne, ↓reduceIte, hab.ne']; ring
  · intro p _ hp; exact rankOneMat_basisVec_off_diag_zero hab hp
  · intro hp0; exact False.elim (hp0 (Finset.mem_univ p₀))

private lemma sum_rankOneMat_basisVec (n : ℕ) :
    (∑ p : SymPair n, rankOneMat (basisVec p)) =
      ((n : ℝ) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • allOnesMat n := by
  ext a b
  rw [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, allOnesMat_apply, mul_one]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [sum_rankOneMat_basisVec_off_diag hab, Matrix.one_apply_ne hab.ne]; ring
  · simp only [Matrix.one_apply_eq, mul_one]
    have hterm : ∀ p : SymPair n, rankOneMat (basisVec p) a a =
        (if p.1.1 = a ∧ p.1.2 = a then (1 : ℝ) else 0) +
        (if p.1.1 = a ∧ p.1.1 < p.1.2 then (1 / 2 : ℝ) else 0) +
        (if p.1.2 = a ∧ p.1.1 < p.1.2 then (1 / 2 : ℝ) else 0) := by
      rintro ⟨⟨i, j⟩, hij⟩
      simp only [rankOneMat_basisVec_apply]
      by_cases heq : i = j
      · subst heq; by_cases hia : i = a <;> simp [hia, Ne.symm]
      · have hlt : i < j := lt_of_le_of_ne hij heq
        simp only [heq, ↓reduceIte, hlt, and_true]
        by_cases hia : i = a
        · subst i; simp [hlt.ne, hlt.ne']
        · by_cases hja : j = a
          · subst j; simp [hlt.ne, hlt.ne']
          · simp [hia, hja, Ne.symm hia, Ne.symm hja]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [sum_symPair_eq_self a (fun _ ↦ (1 : ℝ)), sum_symPair_row_lt a (fun _ ↦ (1 / 2 : ℝ)),
      sum_symPair_col_lt a (fun _ ↦ (1 / 2 : ℝ)), add_assoc,
      sum_lt_add_gt_eq a (fun _ ↦ (1 / 2 : ℝ))]
    have hsumk : (∑ k : Fin n, if k = a then (0 : ℝ) else 1 / 2) = ((n : ℝ) - 1) * (1 / 2) := by
      have hite : ∀ k : Fin n, (if k = a then (0 : ℝ) else 1 / 2) =
          (1 / 2 : ℝ) - (if k = a then 1 / 2 else 0) := fun k ↦ by split_ifs <;> ring
      simp_rw [hite, Finset.sum_sub_distrib]; simp; ring
    rw [hsumk]; ring
  · have hsym : (∑ p : SymPair n, (rankOneMat (basisVec p)) a b) =
        ∑ p : SymPair n, (rankOneMat (basisVec p)) b a :=
      Finset.sum_congr rfl fun p _ ↦ (rankOneMat_isSymm (basisVec p)).apply b a
    rw [hsym, sum_rankOneMat_basisVec_off_diag hba, Matrix.one_apply_ne hba.ne']; ring

private noncomputable def basisGramSqrt (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Real.sqrt ((n : ℝ) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    ((Real.sqrt n - Real.sqrt ((n : ℝ) / 2)) / n) • allOnesMat n

private noncomputable def basisGramInvSqrt (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Real.sqrt (2 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    ((1 / Real.sqrt n - Real.sqrt (2 / (n : ℝ))) / n) • allOnesMat n

private lemma basisGramSqrt_isSymm (n : ℕ) : (basisGramSqrt n).IsSymm :=
  (Matrix.isSymm_one.smul _).add ((allOnesMat_isSymm n).smul _)

private lemma basisGramInvSqrt_isSymm (n : ℕ) : (basisGramInvSqrt n).IsSymm :=
  (Matrix.isSymm_one.smul _).add ((allOnesMat_isSymm n).smul _)

private lemma basisGramSqrt_mul_self {n : ℕ} (hn : 0 < n) :
    basisGramSqrt n * basisGramSqrt n = ∑ p : SymPair n, rankOneMat (basisVec p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [basisGramSqrt, add_smul_allOnesMat_mul, sum_rankOneMat_basisVec]
  congr 1
  · congr 1; rw [← sq, Real.sq_sqrt (by positivity)]
  · congr 1
    have h1 : Real.sqrt ((n : ℝ) / 2) ^ 2 = (n : ℝ) / 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
    field_simp; nlinarith [h1, h2]

private lemma basisGramInvSqrt_mul_sqrt {n : ℕ} (hn : 0 < n) :
    basisGramInvSqrt n * basisGramSqrt n = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [basisGramInvSqrt, basisGramSqrt, add_smul_allOnesMat_mul]
  set a₁ := Real.sqrt (2 / (n : ℝ))
  set b₁ := (1 / Real.sqrt n - a₁) / n
  set a₂ := Real.sqrt ((n : ℝ) / 2)
  set b₂ := (Real.sqrt n - a₂) / n
  have ha : a₁ * a₂ = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : (2 / (n : ℝ)) * ((n : ℝ) / 2) = 1 := by field_simp
    rw [hmul, Real.sqrt_one]
  have hcomb : (a₁ + (n : ℝ) * b₁) * (a₂ + (n : ℝ) * b₂) = 1 := by
    have h1 : a₁ + (n : ℝ) * b₁ = 1 / Real.sqrt n := by simp [b₁]; field_simp; ring
    have h2 : a₂ + (n : ℝ) * b₂ = Real.sqrt n := by simp [b₂]; field_simp; ring
    rw [h1, h2, one_div_mul_cancel hsqrt_ne]
  have hb : a₁ * b₂ + b₁ * a₂ + (n : ℝ) * b₁ * b₂ = 0 := by
    have hexp : (a₁ + (n : ℝ) * b₁) * (a₂ + (n : ℝ) * b₂) =
        a₁ * a₂ + (n : ℝ) * (a₁ * b₂ + b₁ * a₂ + (n : ℝ) * b₁ * b₂) := by ring
    rw [hexp, ha] at hcomb
    exact (mul_eq_zero.mp (by linarith : (n : ℝ) * _ = 0)).resolve_left hn_ne
  rw [ha, hb, one_smul, zero_smul, add_zero]

private lemma basisGramSqrt_mul_invSqrt {n : ℕ} (hn : 0 < n) :
    basisGramSqrt n * basisGramInvSqrt n = 1 := by
  have hT := congrArg Matrix.transpose (basisGramInvSqrt_mul_sqrt hn)
  rw [Matrix.transpose_mul, (basisGramSqrt_isSymm n).eq, (basisGramInvSqrt_isSymm n).eq,
    Matrix.transpose_one] at hT
  exact hT

private noncomputable def smoothPosFloor (δ t : ℝ) : ℝ :=
  δ / 4 + (t - δ / 4) * Real.smoothTransition ((t - δ / 4) / (δ / 4))

private lemma contDiff_smoothPosFloor (δ : ℝ) : ContDiff ℝ ∞ (smoothPosFloor δ) := by
  unfold smoothPosFloor
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

private lemma smoothPosFloor_ge {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    δ / 4 ≤ smoothPosFloor δ t := by
  unfold smoothPosFloor
  rcases le_or_gt t (δ / 4) with ht | ht
  · have hle : (t - δ / 4) / (δ / 4) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  · exact le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr ht.le) (Real.smoothTransition.nonneg _))

private lemma smoothPosFloor_eq_self {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : δ / 2 ≤ t) :
    smoothPosFloor δ t = t := by
  unfold smoothPosFloor
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)), mul_one]
  ring

private def mulLeftRightLM {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun E := A * Matrix.of E * B
  map_add' E₁ E₂ := by
    change A * (Matrix.of E₁ + Matrix.of E₂) * B = _
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c E := by
    change A * (c • Matrix.of E) * B = _
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

private noncomputable def conjLeftRightCLM {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun E ↦ toEntryFun (A * Matrix.of E * B)
      map_add' := fun E₁ E₂ ↦ by
        change toEntryFun (A * (Matrix.of E₁ + Matrix.of E₂) * B) = _
        rw [Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c E ↦ by
        change toEntryFun (A * (c • Matrix.of E) * B) = _
        rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }

@[simp] private lemma conjLeftRightCLM_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (E : Fin n → Fin n → ℝ) :
    conjLeftRightCLM A B E = toEntryFun (A * Matrix.of E * B) := rfl

private lemma of_toEntryFun {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.of (toEntryFun D) = D := by ext i j; rfl

private lemma unit_vec_of_mulVec_ne_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hBA : B * A = 1) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    WithLp.toLp 2 (A *ᵥ w) ≠ 0 := by
  intro h0; apply hw
  have hmul : B *ᵥ (A *ᵥ w) = 0 := by
    have hfun : (A *ᵥ (w : Fin n → ℝ)) = 0 := by
      ext i; simpa [PiLp.toLp_apply] using congrFun (congrArg WithLp.ofLp h0) i
    simp [hfun]
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at hmul
  ext i; exact congrFun hmul i

/-! ### 4. Local Smooth Rank-One Decomposition (Lemma 3.3 / `\label{lem2}`) -/

/-- Local smooth rank-one decomposition of symmetric matrices in a neighborhood of the identity
(`main.tex`, Lemma `\label{lem2}`, Conti--De Lellis--Székelyhidi
Lemma 5.2). -/
theorem exists_local_rankOne_decomp {n : ℕ} (hn : 0 < n) :
    ∃ (σstar cstar Cstar : ℝ)
      (ξ : Fin (symDim n) → EuclideanSpace ℝ (Fin n))
      (d : Fin (symDim n) → (Fin n → Fin n → ℝ) → ℝ),
      0 < σstar ∧ σstar < 1 / 2 ∧ 0 < cstar ∧ cstar < Cstar ∧
      (∀ k, ‖ξ k‖ = 1) ∧
      (∀ k, ContDiff ℝ ∞ (d k)) ∧
      ∀ D : Matrix (Fin n) (Fin n) ℝ, D.IsSymm →
        (∀ i j, |D i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ σstar) →
        (∀ k, cstar ≤ d k (toEntryFun D) ∧ d k (toEntryFun D) ≤ Cstar) ∧
        D = ∑ k : Fin (symDim n), (d k (toEntryFun D)) ^ 2 • rankOneMat (ξ k) := by
  classical
  let S_sqrt := basisGramSqrt n
  let S_invSqrt := basisGramInvSqrt n
  let v : SymPair n → EuclideanSpace ℝ (Fin n) := fun p ↦ WithLp.toLp 2 (S_invSqrt *ᵥ basisVec p)
  have hv_ne : ∀ p : SymPair n, v p ≠ 0 := fun p ↦
    unit_vec_of_mulVec_ne_zero (basisGramSqrt_mul_invSqrt hn) (basisVec_ne_zero p)
  let α : SymPair n → ℝ := fun p ↦ ‖v p‖ ^ 2
  have hα_pos : ∀ p : SymPair n, 0 < α p := fun p ↦ sq_pos_of_pos (norm_pos_iff.mpr (hv_ne p))
  let ξ₀ : SymPair n → EuclideanSpace ℝ (Fin n) := fun p ↦ (‖v p‖)⁻¹ • v p
  have hξ₀_norm : ∀ p : SymPair n, ‖ξ₀ p‖ = 1 := fun p ↦ by
    simp only [ξ₀, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne p))
  have hrank_v : ∀ p : SymPair n,
      S_invSqrt * rankOneMat (basisVec p) * S_invSqrt = α p • rankOneMat (ξ₀ p) := fun p ↦ calc
    S_invSqrt * rankOneMat (basisVec p) * S_invSqrt
      = S_invSqrt * rankOneMat (basisVec p) * S_invSqrtᵀ := by rw [(basisGramInvSqrt_isSymm n).eq]
    _ = rankOneMat (v p) := mul_rankOneMat_mul_transpose S_invSqrt (basisVec p)
    _ = rankOneMat (‖v p‖ • ξ₀ p) := by
          congr 1; simp [ξ₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv_ne p))]
    _ = α p • rankOneMat (ξ₀ p) := rankOneMat_smul ‖v p‖ (ξ₀ p)
  let ℓL : SymPair n → (Fin n → Fin n → ℝ) →L[ℝ] ℝ := fun p ↦
    α p • ((dualLinearMap p).comp (mulLeftRightLM S_sqrt S_sqrt)).toContinuousLinearMap
  have hℓL_apply : ∀ p E, ℓL p E = α p * dualFunc p (S_sqrt * Matrix.of E * S_sqrt) :=
    fun p E ↦ by dsimp only [ℓL]; simp [dualLinearMap, mulLeftRightLM]
  have hℓL_one : ∀ p : SymPair n, ℓL p (toEntryFun 1) = α p := fun p ↦ by
    rw [hℓL_apply, of_toEntryFun, Matrix.mul_one, basisGramSqrt_mul_self hn]
    have hlin : dualFunc p (∑ q : SymPair n, rankOneMat (basisVec q)) =
        ∑ q : SymPair n, dualFunc p (rankOneMat (basisVec q)) :=
      map_sum (dualLinearMap p) _ _
    rw [hlin]; simp [dualFunc_basisMat]
  have hD_decomp : ∀ D : Matrix (Fin n) (Fin n) ℝ, D.IsSymm →
      D = ∑ p : SymPair n, ℓL p (toEntryFun D) • rankOneMat (ξ₀ p) := fun D hD ↦ by
    have hM_symm : (S_sqrt * D * S_sqrt).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hD.eq,
        (basisGramSqrt_isSymm n).eq, Matrix.mul_assoc]
    calc
      D = 1 * D * 1 := by simp
      _ = (S_invSqrt * S_sqrt) * D * (S_sqrt * S_invSqrt) := by
            rw [basisGramInvSqrt_mul_sqrt hn, basisGramSqrt_mul_invSqrt hn]
      _ = S_invSqrt * (S_sqrt * D * S_sqrt) * S_invSqrt := by simp only [Matrix.mul_assoc]
      _ = S_invSqrt * (∑ p : SymPair n, dualFunc p (S_sqrt * D * S_sqrt) •
            rankOneMat (basisVec p)) * S_invSqrt := by rw [← symm_eq_sum_dualFunc_smul hM_symm]
      _ = ∑ p : SymPair n, dualFunc p (S_sqrt * D * S_sqrt) •
            (S_invSqrt * rankOneMat (basisVec p) * S_invSqrt) := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = ∑ p : SymPair n, ℓL p (toEntryFun D) • rankOneMat (ξ₀ p) :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [hrank_v p, hℓL_apply, of_toEntryFun, smul_smul, mul_comm]
  have hne_pair : (Finset.univ : Finset (SymPair n)).Nonempty :=
    ⟨⟨(⟨0, hn⟩, ⟨0, hn⟩), le_rfl⟩, Finset.mem_univ _⟩
  let αmin : ℝ := Finset.univ.inf' hne_pair α
  let αmax : ℝ := Finset.univ.sup' hne_pair α
  let Lmax : ℝ := max (Finset.univ.sup' hne_pair fun p ↦ ‖ℓL p‖) 1
  have hαmin_pos : 0 < αmin := (Finset.lt_inf'_iff hne_pair).mpr fun p _ ↦ hα_pos p
  have hαmin_le : ∀ p, αmin ≤ α p := fun p ↦ Finset.inf'_le α (Finset.mem_univ p)
  have hle_αmax : ∀ p, α p ≤ αmax := fun p ↦ Finset.le_sup' α (Finset.mem_univ p)
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hle_Lmax : ∀ p, ‖ℓL p‖ ≤ Lmax := fun p ↦
    (Finset.le_sup' (fun q ↦ ‖ℓL q‖) (Finset.mem_univ p)).trans (le_max_left _ _)
  let σstar : ℝ := min (1 / 4) (αmin / (2 * Lmax))
  have hσ_pos : 0 < σstar := lt_min (by norm_num) (by positivity)
  let cstar : ℝ := Real.sqrt (αmin / 2)
  let Cstar : ℝ := Real.sqrt (αmax + αmin / 2)
  have hc_lt_C : cstar < Cstar := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    obtain ⟨p₀, _⟩ := hne_pair; linarith [hαmin_le p₀, hle_αmax p₀]
  let d₀ : SymPair n → (Fin n → Fin n → ℝ) → ℝ :=
    fun p E ↦ Real.sqrt (smoothPosFloor αmin (ℓL p E))
  have hd₀_smooth : ∀ p, ContDiff ℝ ∞ (d₀ p) := fun p ↦
    ((contDiff_smoothPosFloor αmin).comp (ℓL p).contDiff).sqrt fun _ ↦
      ne_of_gt (lt_of_lt_of_le (by positivity) (smoothPosFloor_ge hαmin_pos _))
  let e : SymPair n ≃ Fin (symDim n) := Fintype.equivFinOfCardEq (card_symPair n)
  refine ⟨σstar, cstar, Cstar, fun k ↦ ξ₀ (e.symm k), fun k ↦ d₀ (e.symm k),
    hσ_pos, (min_le_left _ _).trans_lt (by norm_num), Real.sqrt_pos.mpr (by positivity), hc_lt_C,
    fun k ↦ hξ₀_norm (e.symm k), fun k ↦ hd₀_smooth (e.symm k), ?_⟩
  intro D hD hball
  have hnorm : ‖toEntryFun D - toEntryFun (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ σstar := by
    rw [pi_norm_le_iff_of_nonneg hσ_pos.le]; intro i
    rw [pi_norm_le_iff_of_nonneg hσ_pos.le]; intro j
    simpa [toEntryFun_apply, Real.norm_eq_abs] using hball i j
  have hℓ_bound : ∀ p : SymPair n,
      αmin / 2 ≤ ℓL p (toEntryFun D) ∧ ℓL p (toEntryFun D) ≤ αmax + αmin / 2 := fun p ↦ by
    have hdiff : |ℓL p (toEntryFun D) - α p| ≤ αmin / 2 := calc
      |ℓL p (toEntryFun D) - α p|
        = ‖ℓL p (toEntryFun D - toEntryFun 1)‖ := by rw [map_sub, hℓL_one p, Real.norm_eq_abs]
      _ ≤ ‖ℓL p‖ * ‖toEntryFun D - toEntryFun 1‖ := (ℓL p).le_opNorm _
      _ ≤ Lmax * σstar := mul_le_mul (hle_Lmax p) hnorm (norm_nonneg _) hLmax_pos.le
      _ ≤ Lmax * (αmin / (2 * Lmax)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hLmax_pos.le
      _ = αmin / 2 := by field_simp
    obtain ⟨hl, hu⟩ := abs_le.mp hdiff
    exact ⟨by linarith [hαmin_le p], by linarith [hle_αmax p]⟩
  refine ⟨fun k ↦ ?_, ?_⟩
  · obtain ⟨hl, hu⟩ := hℓ_bound (e.symm k)
    dsimp only [d₀]; rw [smoothPosFloor_eq_self hαmin_pos hl]
    exact ⟨Real.sqrt_le_sqrt hl, Real.sqrt_le_sqrt hu⟩
  · conv_lhs => rw [hD_decomp D hD]
    rw [← Equiv.sum_comp e.symm (fun p ↦ ℓL p (toEntryFun D) • rankOneMat (ξ₀ p))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [d₀]
    rw [smoothPosFloor_eq_self hαmin_pos (hℓ_bound (e.symm k)).1,
      Real.sq_sqrt (by linarith [(hℓ_bound (e.symm k)).1])]

/-! ### 5. Global Smooth Rank-One Decomposition on Compact Spectral Boxes (Lemma 3.2) -/

private def spectralBox (n : ℕ) (lam Lam : ℝ) : Set (Fin n → Fin n → ℝ) :=
  {E | (Matrix.of E).IsSymm ∧ ∀ v : EuclideanSpace ℝ (Fin n),
    lam * ‖v‖ ^ 2 ≤ dotProduct v (Matrix.of E *ᵥ v) ∧
    dotProduct v (Matrix.of E *ᵥ v) ≤ Lam * ‖v‖ ^ 2}

private lemma dotProduct_single_mulVec_single {n : ℕ} (E : Fin n → Fin n → ℝ) (i j : Fin n) :
    dotProduct (EuclideanSpace.single i (1 : ℝ))
      (Matrix.of E *ᵥ (EuclideanSpace.single j (1 : ℝ))) = E i j := by
  simp only [dotProduct, Matrix.mulVec, EuclideanSpace.single, PiLp.single_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [hr]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro r _ hr; simp [hr]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma isClosed_spectralBox (n : ℕ) (lam Lam : ℝ) :
    IsClosed (spectralBox n lam Lam) := by
  have h1 : IsClosed {E : Fin n → Fin n → ℝ | (Matrix.of E).IsSymm} := by
    have heq : {E : Fin n → Fin n → ℝ | (Matrix.of E).IsSymm} =
        ⋂ i : Fin n, ⋂ j : Fin n, {E : Fin n → Fin n → ℝ | E j i = E i j} := by
      ext E; simp [Matrix.IsSymm.ext_iff]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply i).comp (continuous_apply j))
        ((continuous_apply j).comp (continuous_apply i))
  have h2 : IsClosed {E : Fin n → Fin n → ℝ | ∀ v : EuclideanSpace ℝ (Fin n),
      lam * ‖v‖ ^ 2 ≤ dotProduct v (Matrix.of E *ᵥ v) ∧
      dotProduct v (Matrix.of E *ᵥ v) ≤ Lam * ‖v‖ ^ 2} := by
    have heq : {E : Fin n → Fin n → ℝ | ∀ v : EuclideanSpace ℝ (Fin n),
        lam * ‖v‖ ^ 2 ≤ dotProduct v (Matrix.of E *ᵥ v) ∧
        dotProduct v (Matrix.of E *ᵥ v) ≤ Lam * ‖v‖ ^ 2} =
        ⋂ v : EuclideanSpace ℝ (Fin n),
          {E | lam * ‖v‖ ^ 2 ≤ dotProduct v (Matrix.of E *ᵥ v)} ∩
          {E | dotProduct v (Matrix.of E *ᵥ v) ≤ Lam * ‖v‖ ^ 2} := by ext E; simp
    rw [heq]
    refine isClosed_iInter fun v ↦ ?_
    have hcont : Continuous fun E : Fin n → Fin n → ℝ ↦ dotProduct v (Matrix.of E *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  exact h1.inter h2

private lemma isCompact_spectralBox {n : ℕ} {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam < Lam) :
    IsCompact (spectralBox n lam Lam) := by
  have hLam_pos : 0 < Lam := hlam.trans hLam
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_spectralBox n lam Lam) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → Fin n → ℝ)]
  refine ⟨2 * Lam, fun E hE ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  have hsingle_norm : ∀ k : Fin n, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
    fun k ↦ by simp [EuclideanSpace.single]
  have hdiag : ∀ k : Fin n, lam ≤ E k k ∧ E k k ≤ Lam := fun k ↦ by
    have hq := hE.2 (EuclideanSpace.single k 1)
    rwa [dotProduct_single_mulVec_single, hsingle_norm k, one_pow, mul_one, mul_one] at hq
  let w : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)
  have hw_norm : ‖w‖ ^ 2 ≤ 4 := by
    have hle : ‖w‖ ≤ 2 :=
      (norm_add_le _ _).trans (by rw [hsingle_norm i, hsingle_norm j]; norm_num)
    nlinarith [norm_nonneg w]
  have hw_quad : dotProduct w (Matrix.of E *ᵥ w) = E i i + 2 * E i j + E j j := by
    have hw_coe : (w : Fin n → ℝ) = (EuclideanSpace.single i (1 : ℝ) : Fin n → ℝ) +
        (EuclideanSpace.single j (1 : ℝ) : Fin n → ℝ) := rfl
    rw [hw_coe, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_single_mulVec_single, dotProduct_single_mulVec_single,
      dotProduct_single_mulVec_single, dotProduct_single_mulVec_single,
      show E j i = E i j from hE.1.apply i j]; ring
  have hqw := hE.2 w; rw [hw_quad] at hqw
  have hlow : 0 ≤ E i i + 2 * E i j + E j j :=
    le_trans (mul_nonneg hlam.le (sq_nonneg _)) hqw.1
  have hupp : E i i + 2 * E i j + E j j ≤ 4 * Lam :=
    hqw.2.trans (by linarith [mul_le_mul_of_nonneg_left hw_norm hLam_pos.le])
  rw [abs_le]
  exact ⟨by linarith [(hdiag i).2, (hdiag j).2], by linarith [(hdiag i).1, (hdiag j).1]⟩

private lemma mem_spectralBox_smul_one {n : ℕ} {lam Lam : ℝ} (hLam : lam < Lam) :
    toEntryFun (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) ∈ spectralBox n lam Lam := by
  refine ⟨Matrix.isSymm_one.smul lam, fun v ↦ ?_⟩
  have hdot : dotProduct v ((lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) = lam * ‖v‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1; rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [of_toEntryFun, hdot]
  exact ⟨le_rfl, mul_le_mul_of_nonneg_right hLam.le (sq_nonneg _)⟩

private lemma exists_symm_sqrt_invSqrt_of_mem_spectralBox {n : ℕ} {lam Lam : ℝ}
    (hlam : 0 < lam) {E : Fin n → Fin n → ℝ} (hE : E ∈ spectralBox n lam Lam) :
    ∃ R Rinv : Matrix (Fin n) (Fin n) ℝ,
      R.IsSymm ∧ Rinv.IsSymm ∧
      R * R = Matrix.of E ∧ Rinv * R = 1 ∧ R * Rinv = 1 := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of E
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hE.1
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using
      hM.spectral_theorem
  have heig_pos : ∀ i : Fin n, 0 < hM.eigenvalues i := fun i ↦ by
    have heq := hM.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at heq
    have hq := (hE.2 (hM.eigenvectorBasis i)).1
    rw [hM.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, ← heq] at hq
    exact lt_of_lt_of_le hlam hq
  let Dsqrt : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (hM.eigenvalues i)
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (hM.eigenvalues i))⁻¹
  have hconj_mul : ∀ D₁ D₂ : Matrix (Fin n) (Fin n) ℝ,
      (U * D₁ * Uᵀ) * (U * D₂ * Uᵀ) = U * (D₁ * D₂) * Uᵀ := fun D₁ D₂ ↦ by
    calc (U * D₁ * Uᵀ) * (U * D₂ * Uᵀ) = U * D₁ * (Uᵀ * U) * D₂ * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (D₁ * D₂) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hdiag_symm : ∀ d : Fin n → ℝ, (U * Matrix.diagonal d * Uᵀ).IsSymm := fun d ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hdiag_mul_eq : ∀ d₁ d₂ d₃ : Fin n → ℝ, (∀ i, d₁ i * d₂ i = d₃ i) →
      Matrix.diagonal d₁ * Matrix.diagonal d₂ = Matrix.diagonal d₃ := fun d₁ d₂ d₃ h ↦ by
    ext i j; simp only [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [h i]
    · simp [hij]
  refine ⟨U * Dsqrt * Uᵀ, U * Dinv * Uᵀ, hdiag_symm _, hdiag_symm _, ?_, ?_, ?_⟩
  · rw [hconj_mul, hdiag_mul_eq _ _ _ fun i ↦ Real.mul_self_sqrt (heig_pos i).le, ← hspec]
  · rw [hconj_mul, hdiag_mul_eq _ _ (fun _ ↦ 1) fun i ↦
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (heig_pos i)).ne',
      Matrix.diagonal_one, Matrix.mul_one, hUU]
  · rw [hconj_mul, hdiag_mul_eq _ _ (fun _ ↦ 1) fun i ↦
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (heig_pos i)).ne',
      Matrix.diagonal_one, Matrix.mul_one, hUU]

private lemma normalized_bump_weights {n m : ℕ}
    (χ : Fin m → (Fin n → Fin n → ℝ) → ℝ)
    (hχ_smooth : ∀ j, ContDiff ℝ ∞ (χ j))
    (hχ_bounds : ∀ j A, 0 ≤ χ j A ∧ χ j A ≤ 1) :
    let w : Fin m → (Fin n → Fin n → ℝ) → ℝ :=
      fun j A ↦ χ j A / Real.sqrt (smoothPosFloor 1 (∑ l : Fin m, (χ l A) ^ 2))
    (∀ j, ContDiff ℝ ∞ (w j)) ∧
    (∀ j A, 0 ≤ w j A) ∧
    (∀ A, 1 ≤ ∑ l : Fin m, (χ l A) ^ 2 →
      (∀ j, w j A ≤ 1) ∧ ∑ j : Fin m, (w j A) ^ 2 = 1) ∧
    (∀ j A, χ j A = 0 → w j A = 0) := by
  intro w
  let S : (Fin n → Fin n → ℝ) → ℝ := fun A ↦ ∑ l : Fin m, (χ l A) ^ 2
  have hS_smooth : ContDiff ℝ ∞ S := ContDiff.sum fun l _ ↦ (hχ_smooth l).pow 2
  have hden_pos : ∀ A, 0 < smoothPosFloor 1 (S A) := fun A ↦
    lt_of_lt_of_le (by norm_num) (smoothPosFloor_ge zero_lt_one (S A))
  have hden_ne : ∀ A, Real.sqrt (smoothPosFloor 1 (S A)) ≠ 0 := fun A ↦
    (Real.sqrt_pos.mpr (hden_pos A)).ne'
  refine ⟨fun j ↦ (hχ_smooth j).div
      (((contDiff_smoothPosFloor 1).comp hS_smooth).sqrt fun A ↦ (hden_pos A).ne') hden_ne,
    fun j A ↦ div_nonneg (hχ_bounds j A).1 (Real.sqrt_nonneg _), ?_, fun j A h0 ↦ by simp [w, h0]⟩
  intro A hS_ge
  have hfl : smoothPosFloor 1 (S A) = S A := smoothPosFloor_eq_self zero_lt_one (by linarith)
  have hsq : (Real.sqrt (smoothPosFloor 1 (S A))) ^ 2 = smoothPosFloor 1 (S A) :=
    Real.sq_sqrt (hden_pos A).le
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hle_S : (χ j A) ^ 2 ≤ S A :=
      Finset.single_le_sum (fun l _ ↦ sq_nonneg (χ l A)) (Finset.mem_univ j)
    dsimp only [w]; rw [hfl]
    exact (div_le_one (Real.sqrt_pos.mpr (by linarith))).mpr (Real.le_sqrt_of_sq_le hle_S)
  · dsimp only [S] at hsq hfl; dsimp only [w]
    simp_rw [div_pow, hsq, ← Finset.sum_div, hfl]
    exact div_self (by linarith)

private lemma exists_spectralBox_cover {n : ℕ} {lam Lam σstar : ℝ}
    (hlam : 0 < lam) (hLam : lam < Lam) (hσ : 0 < σstar) :
    ∃ (m : ℕ) (R Rinv : Fin m → Matrix (Fin n) (Fin n) ℝ)
      (w : Fin m → (Fin n → Fin n → ℝ) → ℝ) (U : Fin m → Set (Fin n → Fin n → ℝ)),
      0 < m ∧
      (∀ j, (R j).IsSymm ∧ (Rinv j).IsSymm ∧ Rinv j * R j = 1 ∧ R j * Rinv j = 1) ∧
      (∀ j, ContDiff ℝ ∞ (w j)) ∧
      (∀ j A, 0 ≤ w j A) ∧
      (∀ A ∈ spectralBox n lam Lam, (∀ j, w j A ≤ 1) ∧ ∑ j : Fin m, (w j A) ^ 2 = 1) ∧
      (∀ j A, A ∉ U j → w j A = 0) ∧
      (∀ j, ∀ A ∈ U j, ∀ a b,
        |(Rinv j * Matrix.of A * Rinv j) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ σstar) := by
  classical
  let K : Set (Fin n → Fin n → ℝ) := spectralBox n lam Lam
  have hcover_pt : ∀ E : K, ∃ (r : ℝ) (R Rinv : Matrix (Fin n) (Fin n) ℝ),
      0 < r ∧ R.IsSymm ∧ Rinv.IsSymm ∧
      R * R = Matrix.of E.1 ∧ Rinv * R = 1 ∧ R * Rinv = 1 ∧
      ∀ A ∈ Metric.ball E.1 (2 * r),
        ∀ a b, |(Rinv * Matrix.of A * Rinv) a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ σstar := by
    rintro ⟨E, hE⟩
    obtain ⟨R, Rinv, hR_s, hRinv_s, hRR, hRinvR, hRRinv⟩ :=
      exists_symm_sqrt_invSqrt_of_mem_spectralBox hlam hE
    let Φ := conjLeftRightCLM Rinv Rinv
    have hΦ_E : Φ E = toEntryFun (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext a b
      rw [conjLeftRightCLM_apply, toEntryFun_apply, ← hRR, ← Matrix.mul_assoc, hRinvR,
        Matrix.one_mul, hRRinv, toEntryFun_apply]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp Φ.continuous E σstar hσ
    refine ⟨δ / 2, R, Rinv, half_pos hδ_pos, hR_s, hRinv_s, hRR, hRinvR, hRRinv, fun A hA a b ↦ ?_⟩
    have hdist : dist (Φ A) (toEntryFun (1 : Matrix (Fin n) (Fin n) ℝ)) < σstar := by
      rw [← hΦ_E]; exact hδ A (by simpa [two_mul] using Metric.mem_ball.mp hA)
    have hpi := (pi_norm_lt_iff hσ).mp (by simpa [dist_eq_norm] using hdist) a
    simpa [Φ, Real.norm_eq_abs] using ((pi_norm_lt_iff hσ).mp hpi b).le
  choose r_pt R_pt Rinv_pt hr_pos hR_s hRinv_s _ hRinvR hRRinv hball_pt using hcover_pt
  obtain ⟨s, hs_cov⟩ := (isCompact_spectralBox hlam hLam).elim_finite_subcover
    (fun E : K ↦ Metric.ball E.1 (r_pt E)) (fun _ ↦ Metric.isOpen_ball)
    fun E hE ↦ Set.mem_iUnion.mpr ⟨⟨E, hE⟩, Metric.mem_ball_self (hr_pos ⟨E, hE⟩)⟩
  have hs_ne : s.Nonempty := by
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hmem := hs_cov (mem_spectralBox_smul_one hLam); simp [h_empty] at hmem
  let m : ℕ := s.card
  let es : s ≃ Fin m := s.equivFin
  let ctr : Fin m → K := fun j ↦ (es.symm j).1
  let r : Fin m → ℝ := fun j ↦ r_pt (ctr j)
  let bump : ∀ j : Fin m, ContDiffBump (ctr j).1 := fun j ↦
    { rIn := r j, rOut := 2 * r j, rIn_pos := hr_pos (ctr j),
      rIn_lt_rOut := lt_two_mul_self (hr_pos (ctr j)) }
  let χ : Fin m → (Fin n → Fin n → ℝ) → ℝ := fun j A ↦ bump j A
  have hw := normalized_bump_weights χ (fun j ↦ (bump j).contDiff)
    (fun j A ↦ ⟨(bump j).nonneg, (bump j).le_one⟩)
  let w : Fin m → (Fin n → Fin n → ℝ) → ℝ :=
    fun j A ↦ χ j A / Real.sqrt (smoothPosFloor 1 (∑ l : Fin m, (χ l A) ^ 2))
  refine ⟨m, fun j ↦ R_pt (ctr j), fun j ↦ Rinv_pt (ctr j), w,
    fun j ↦ Metric.ball (ctr j).1 (2 * r j), Finset.card_pos.mpr hs_ne,
    fun j ↦ ⟨hR_s (ctr j), hRinv_s (ctr j), hRinvR (ctr j), hRRinv (ctr j)⟩,
    hw.1, hw.2.1, ?_, ?_, fun j A hA a b ↦ hball_pt (ctr j) A hA a b⟩
  · intro A hA
    have hcov := hs_cov hA; simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨E, hEs, hAE⟩ := hcov
    let j₀ : Fin m := es ⟨E, hEs⟩
    have hj₀ : A ∈ Metric.closedBall (ctr j₀).1 (r j₀) := by
      have hctr : ctr j₀ = E := by simp [ctr, j₀]
      have hr0 : r j₀ = r_pt E := by simp [r, hctr]
      rw [hctr, hr0]; exact Metric.ball_subset_closedBall hAE
    have hχj₀ : χ j₀ A = 1 := (bump j₀).one_of_mem_closedBall hj₀
    have hsum_ge : 1 ≤ ∑ l : Fin m, (χ l A) ^ 2 := by
      have hle := Finset.single_le_sum (fun l _ ↦ sq_nonneg (χ l A)) (Finset.mem_univ j₀)
      simpa [hχj₀] using hle
    exact hw.2.2.1 A hsum_ge
  · intro j A hnot
    exact hw.2.2.2 j A (Function.notMem_support.mp (by rw [(bump j).support_eq]; exact hnot))

/-- Global smooth rank-one decomposition of symmetric matrices on a compact spectral box
`[lam * I, Lam * I]` (`main.tex`, Lemma `\label{lem1}`,
Nash Lemma 1). -/
theorem exists_compact_rankOne_decomp {n : ℕ} (hn : 0 < n) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam < Lam) :
    ∃ (N : ℕ) (lamStar LamStar : ℝ)
      (ξ : Fin N → EuclideanSpace ℝ (Fin n))
      (d : Fin N → (Fin n → Fin n → ℝ) → ℝ),
      0 < N ∧ 0 ≤ lamStar ∧ lamStar < LamStar ∧
      (∀ k, ‖ξ k‖ = 1) ∧
      (∀ k, ContDiff ℝ ∞ (d k)) ∧
      ∀ D : Matrix (Fin n) (Fin n) ℝ, D.IsSymm →
        (∀ v : EuclideanSpace ℝ (Fin n),
          lam * ‖v‖ ^ 2 ≤ dotProduct v (D *ᵥ v) ∧ dotProduct v (D *ᵥ v) ≤ Lam * ‖v‖ ^ 2) →
        (∀ k, lamStar ≤ d k (toEntryFun D) ∧ d k (toEntryFun D) ≤ LamStar) ∧
        D = ∑ k : Fin N, (d k (toEntryFun D)) ^ 2 • rankOneMat (ξ k) := by
  classical
  obtain ⟨σstar, cstar, Cstar, ξ₀, d₀, hσ_pos, _, hc_pos, hc_lt_C, hξ₀_norm, hd₀_smooth, hloc⟩ :=
    exists_local_rankOne_decomp hn
  obtain ⟨m, R, Rinv, w, U, hm_pos, hR_props, hw_smooth, hw_nonneg, hw_on_K, hw_out, hU_ball⟩ :=
    exists_spectralBox_cover hlam hLam hσ_pos
  let u : Fin m × Fin (symDim n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ WithLp.toLp 2 (R p.1 *ᵥ ξ₀ p.2)
  have hu_ne : ∀ p, u p ≠ 0 := fun p ↦
    unit_vec_of_mulVec_ne_zero (hR_props p.1).2.2.1 fun h0 ↦ by
      have h1 := hξ₀_norm p.2; simp [h0] at h1
  let ξ_prod : Fin m × Fin (symDim n) → EuclideanSpace ℝ (Fin n) := fun p ↦ (‖u p‖)⁻¹ • u p
  have hξ_prod_norm : ∀ p, ‖ξ_prod p‖ = 1 := fun p ↦ by
    simp only [ξ_prod, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne p))
  let d_prod : Fin m × Fin (symDim n) → (Fin n → Fin n → ℝ) → ℝ :=
    fun p A ↦ w p.1 A * ‖u p‖ * d₀ p.2 (conjLeftRightCLM (Rinv p.1) (Rinv p.1) A)
  have hd_prod_smooth : ∀ p, ContDiff ℝ ∞ (d_prod p) := fun p ↦
    ((hw_smooth p.1).mul contDiff_const).mul
      ((hd₀_smooth p.2).comp (conjLeftRightCLM (Rinv p.1) (Rinv p.1)).contDiff)
  have hne_prod : (Finset.univ : Finset (Fin m × Fin (symDim n))).Nonempty :=
    ⟨(⟨0, hm_pos⟩, ⟨0, symDim_pos hn⟩), Finset.mem_univ _⟩
  let Umax : ℝ := Finset.univ.sup' hne_prod fun p ↦ ‖u p‖
  have hUmax_pos : 0 < Umax :=
    lt_of_lt_of_le (norm_pos_iff.mpr (hu_ne (⟨0, hm_pos⟩, ⟨0, symDim_pos hn⟩)))
      (Finset.le_sup' (fun p ↦ ‖u p‖) (Finset.mem_univ _))
  let N : ℕ := m * symDim n
  let LamStar : ℝ := Umax * Cstar
  have hLamStar_pos : 0 < LamStar := mul_pos hUmax_pos (hc_pos.trans hc_lt_C)
  let eprod : Fin m × Fin (symDim n) ≃ Fin N := finProdFinEquiv
  refine ⟨N, 0, LamStar, fun idx ↦ ξ_prod (eprod.symm idx), fun idx ↦ d_prod (eprod.symm idx),
    Nat.mul_pos hm_pos (symDim_pos hn), le_rfl, hLamStar_pos,
    fun idx ↦ hξ_prod_norm (eprod.symm idx), fun idx ↦ hd_prod_smooth (eprod.symm idx), ?_⟩
  intro D hD hquad
  let A : Fin n → Fin n → ℝ := toEntryFun D
  have hAK : A ∈ spectralBox n lam Lam :=
    ⟨by rwa [of_toEntryFun], fun v ↦ by simpa [A, of_toEntryFun] using hquad v⟩
  have hM_loc : ∀ j : Fin m, A ∈ U j →
      let Mj := Rinv j * D * Rinv j
      (∀ k, cstar ≤ d₀ k (toEntryFun Mj) ∧ d₀ k (toEntryFun Mj) ≤ Cstar) ∧
      Mj = ∑ k : Fin (symDim n), (d₀ k (toEntryFun Mj)) ^ 2 • rankOneMat (ξ₀ k) := by
    intro j hmem Mj
    have hMj_symm : Mj.IsSymm := by
      dsimp only [Mj]
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hD.eq,
        (hR_props j).2.1.eq, Matrix.mul_assoc]
    exact hloc Mj hMj_symm fun a b ↦ by
      simpa [Mj, A, of_toEntryFun] using hU_ball j A hmem a b
  have h_piece : ∀ j : Fin m,
      (w j A) ^ 2 • D = ∑ k : Fin (symDim n),
        (d_prod (j, k) A) ^ 2 • rankOneMat (ξ_prod (j, k)) := fun j ↦ by
    by_cases hmem : A ∈ U j
    · let Mj : Matrix (Fin n) (Fin n) ℝ := Rinv j * D * Rinv j
      have hMj_eq : Mj = ∑ k : Fin (symDim n),
          (d₀ k (toEntryFun Mj)) ^ 2 • rankOneMat (ξ₀ k) := (hM_loc j hmem).2
      have hD_j : D = ∑ k : Fin (symDim n),
          (‖u (j, k)‖ * d₀ k (toEntryFun Mj)) ^ 2 • rankOneMat (ξ_prod (j, k)) := calc
        D = (R j * Rinv j) * D * (Rinv j * R j) := by
              rw [(hR_props j).2.2.2, (hR_props j).2.2.1]; simp
        _ = R j * Mj * R j := by simp only [Mj, Matrix.mul_assoc]
        _ = R j * (∑ k : Fin (symDim n), (d₀ k (toEntryFun Mj)) ^ 2 • rankOneMat (ξ₀ k)) * R j := by
              rw [← hMj_eq]
        _ = ∑ k : Fin (symDim n), (d₀ k (toEntryFun Mj)) ^ 2 •
              (R j * rankOneMat (ξ₀ k) * (R j)ᵀ) := by
              rw [(hR_props j).1.eq]
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = ∑ k : Fin (symDim n), (d₀ k (toEntryFun Mj)) ^ 2 • rankOneMat (u (j, k)) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [mul_rankOneMat_mul_transpose]
        _ = ∑ k : Fin (symDim n),
              (‖u (j, k)‖ * d₀ k (toEntryFun Mj)) ^ 2 • rankOneMat (ξ_prod (j, k)) :=
              Finset.sum_congr rfl fun k _ ↦ by
                have hu_eq : u (j, k) = ‖u (j, k)‖ • ξ_prod (j, k) := by
                  simp [ξ_prod, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hu_ne (j, k)))]
                conv_lhs => rw [hu_eq, rankOneMat_smul, smul_smul]
                ring_nf
      rw [hD_j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]; congr 1
      simp only [d_prod, conjLeftRightCLM_apply, Mj, A, of_toEntryFun]; ring
    · simp [hw_out j A hmem, d_prod]
  have hbounds_prod : ∀ p : Fin m × Fin (symDim n), 0 ≤ d_prod p A ∧ d_prod p A ≤ LamStar := by
    intro p
    by_cases hmem : A ∈ U p.1
    · let Mp : Matrix (Fin n) (Fin n) ℝ := Rinv p.1 * D * Rinv p.1
      have hMp_b := (hM_loc p.1 hmem).1 p.2
      dsimp only [d_prod]
      rw [show conjLeftRightCLM (Rinv p.1) (Rinv p.1) A = toEntryFun Mp by
        simp [conjLeftRightCLM_apply, Mp, A, of_toEntryFun]]
      have hd_pos : 0 ≤ d₀ p.2 (toEntryFun Mp) := hc_pos.le.trans hMp_b.1
      refine ⟨mul_nonneg (mul_nonneg (hw_nonneg p.1 A) (norm_nonneg _)) hd_pos, ?_⟩
      calc w p.1 A * ‖u p‖ * d₀ p.2 (toEntryFun Mp)
          ≤ (1 * ‖u p‖) * Cstar :=
              mul_le_mul (mul_le_mul_of_nonneg_right ((hw_on_K A hAK).1 p.1) (norm_nonneg _))
                hMp_b.2 hd_pos (by positivity)
        _ = ‖u p‖ * Cstar := by rw [one_mul]
        _ ≤ Umax * Cstar := mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun q ↦ ‖u q‖) (Finset.mem_univ p)) (hc_pos.trans hc_lt_C).le
    · simp [d_prod, hw_out p.1 A hmem, hLamStar_pos.le]
  refine ⟨fun idx ↦ hbounds_prod (eprod.symm idx), ?_⟩
  calc
    D = (∑ j : Fin m, (w j A) ^ 2) • D := by rw [(hw_on_K A hAK).2, one_smul]
    _ = ∑ j : Fin m, (w j A) ^ 2 • D := Finset.sum_smul
    _ = ∑ j : Fin m, ∑ k : Fin (symDim n), (d_prod (j, k) A) ^ 2 • rankOneMat (ξ_prod (j, k)) :=
          Finset.sum_congr rfl fun j _ ↦ h_piece j
    _ = ∑ p : Fin m × Fin (symDim n), (d_prod p A) ^ 2 • rankOneMat (ξ_prod p) :=
          (Fintype.sum_prod_type fun p ↦ (d_prod p A) ^ 2 • rankOneMat (ξ_prod p)).symm
    _ = ∑ idx : Fin N, (d_prod (eprod.symm idx) A) ^ 2 • rankOneMat (ξ_prod (eprod.symm idx)) :=
          (Equiv.sum_comp eprod.symm _).symm

/-! ### 6. Uniform Third-Order Composition Derivative Bounds -/

private lemma orderedFinpartition_sum_partSize {i : ℕ} (c : OrderedFinpartition i) :
    ∑ m : Fin c.length, c.partSize m = i := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma

private lemma prod_norm_partSize_le_one {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin n → Fin n → ℝ)} {x : EuclideanSpace ℝ (Fin n)}
    {B₁ : ℝ} (hB₁ : ‖fderiv ℝ F x‖ ≤ B₁) (c : OrderedFinpartition 1) :
    (∏ m : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize m) F x‖) ≤ B₁ := by
  have hl : c.length = 1 := le_antisymm c.length_le (c.length_pos Nat.zero_lt_one)
  let e : Fin 1 ≃ Fin c.length := finCongr hl.symm
  have hsum := orderedFinpartition_sum_partSize c
  rw [← Equiv.sum_comp e, Fin.sum_univ_one] at hsum
  rw [← Equiv.prod_comp e, Fin.prod_univ_one, hsum, norm_iteratedFDeriv_one]
  exact hB₁

private lemma prod_norm_partSize_le_two {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin n → Fin n → ℝ)} {x : EuclideanSpace ℝ (Fin n)}
    {B₁ B₂ : ℝ} (hB₂_nn : 0 ≤ B₂) (hB₁ : ‖fderiv ℝ F x‖ ≤ B₁)
    (hB₂ : ‖iteratedFDeriv ℝ 2 F x‖ ≤ B₂) (c : OrderedFinpartition 2) :
    (∏ m : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize m) F x‖) ≤ B₂ + B₁ ^ 2 := by
  have hl_pos : 0 < c.length := c.length_pos (by decide)
  have hl_le : c.length ≤ 2 := c.length_le
  have hsum := orderedFinpartition_sum_partSize c
  rcases (by omega : c.length = 1 ∨ c.length = 2) with hl | hl
  · let e : Fin 1 ≃ Fin c.length := finCongr hl.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_one] at hsum
    rw [← Equiv.prod_comp e, Fin.prod_univ_one, hsum]; linarith [sq_nonneg B₁]
  · let e : Fin 2 ≃ Fin c.length := finCongr hl.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_two] at hsum
    have hp0 := c.partSize_pos (e 0); have hp1 := c.partSize_pos (e 1)
    have h0 : c.partSize (e 0) = 1 := by omega
    have h1 : c.partSize (e 1) = 1 := by omega
    rw [← Equiv.prod_comp e, Fin.prod_univ_two, h0, h1, norm_iteratedFDeriv_one]
    have hsq : ‖fderiv ℝ F x‖ * ‖fderiv ℝ F x‖ ≤ B₁ ^ 2 := by
      rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hB₁ 2
    linarith

private lemma prod_norm_partSize_le_three {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin n → Fin n → ℝ)} {x : EuclideanSpace ℝ (Fin n)}
    {B₁ B₂ B₃ : ℝ} (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂) (hB₃_nn : 0 ≤ B₃)
    (hB₁ : ‖fderiv ℝ F x‖ ≤ B₁) (hB₂ : ‖iteratedFDeriv ℝ 2 F x‖ ≤ B₂)
    (hB₃ : ‖iteratedFDeriv ℝ 3 F x‖ ≤ B₃) (c : OrderedFinpartition 3) :
    (∏ m : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize m) F x‖) ≤ B₃ + B₂ * B₁ + B₁ ^ 3 := by
  have hl_pos : 0 < c.length := c.length_pos (by decide)
  have hl_le : c.length ≤ 3 := c.length_le
  have hsum := orderedFinpartition_sum_partSize c
  rcases (by omega : c.length = 1 ∨ c.length = 2 ∨ c.length = 3) with hl | hl | hl
  · let e : Fin 1 ≃ Fin c.length := finCongr hl.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_one] at hsum
    rw [← Equiv.prod_comp e, Fin.prod_univ_one, hsum]
    linarith [mul_nonneg hB₂_nn hB₁_nn, pow_nonneg hB₁_nn 3]
  · let e : Fin 2 ≃ Fin c.length := finCongr hl.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_two] at hsum
    have hp0 := c.partSize_pos (e 0); have hp1 := c.partSize_pos (e 1)
    rw [← Equiv.prod_comp e, Fin.prod_univ_two]
    have hmul : ‖iteratedFDeriv ℝ (c.partSize (e 0)) F x‖ *
        ‖iteratedFDeriv ℝ (c.partSize (e 1)) F x‖ ≤ B₂ * B₁ := by
      rcases (by omega : (c.partSize (e 0) = 2 ∧ c.partSize (e 1) = 1) ∨
          (c.partSize (e 0) = 1 ∧ c.partSize (e 1) = 2)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1, norm_iteratedFDeriv_one]; exact mul_le_mul hB₂ hB₁ (norm_nonneg _) hB₂_nn
      · rw [h0, h1, norm_iteratedFDeriv_one, mul_comm B₂ B₁]
        exact mul_le_mul hB₁ hB₂ (norm_nonneg _) hB₁_nn
    linarith [pow_nonneg hB₁_nn 3]
  · let e : Fin 3 ≃ Fin c.length := finCongr hl.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_three] at hsum
    have hp0 := c.partSize_pos (e 0); have hp1 := c.partSize_pos (e 1)
    have hp2 := c.partSize_pos (e 2)
    have h0 : c.partSize (e 0) = 1 := by omega
    have h1 : c.partSize (e 1) = 1 := by omega
    have h2 : c.partSize (e 2) = 1 := by omega
    rw [← Equiv.prod_comp e, Fin.prod_univ_three, h0, h1, h2, norm_iteratedFDeriv_one]
    have hpow : ‖fderiv ℝ F x‖ * (‖fderiv ℝ F x‖ * ‖fderiv ℝ F x‖) ≤ B₁ ^ 3 := by
      rw [← mul_assoc, ← sq, ← pow_succ]; exact pow_le_pow_left₀ (norm_nonneg _) hB₁ 3
    linarith [mul_nonneg hB₂_nn hB₁_nn]

private lemma norm_iteratedFDeriv_comp_bound_of_le {n i : ℕ}
    {g : (Fin n → Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 3 g)
    {F : EuclideanSpace ℝ (Fin n) → (Fin n → Fin n → ℝ)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 3 F x) (hi_pos : 0 < i) (hi_le : i ≤ 3)
    {M K bound : ℝ} (hM_nn : 0 ≤ M) (hbound_nn : 0 ≤ bound)
    (hK : (Fintype.card (OrderedFinpartition i) : ℝ) ≤ K)
    (hM : ∀ k, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k g (F x)‖ ≤ M)
    (hpart : ∀ c : OrderedFinpartition i,
      (∏ m : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize m) F x‖) ≤ bound) :
    ‖iteratedFDeriv ℝ i (g ∘ F) x‖ ≤ (M * K) * bound := by
  have hi_cast : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi_le
  rw [iteratedFDeriv_comp hg.contDiffAt hF hi_cast, FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ c : OrderedFinpartition i,
        ‖(ftaylorSeries ℝ g (F x)).compAlongOrderedFinpartition (ftaylorSeries ℝ F x) c‖
      ≤ ∑ c : OrderedFinpartition i, M * bound := Finset.sum_le_sum fun c _ ↦ by
          have h1 := c.norm_compAlongOrderedFinpartition_le
            (ftaylorSeries ℝ g (F x) c.length) (fun m ↦ ftaylorSeries ℝ F x (c.partSize m))
          have hg_bd := hM c.length (c.length_pos hi_pos) (c.length_le.trans hi_le)
          exact h1.trans (mul_le_mul hg_bd (hpart c)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM_nn)
    _ = (Fintype.card (OrderedFinpartition i) : ℝ) * M * bound := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ K * M * bound := by gcongr
    _ = (M * K) * bound := by ring

/-- Uniform derivative bounds of orders `1`, `2`, and `3` for compositions `g ∘ F` when `F x`
ranges over a closed ball in `Fin n → Fin n → ℝ`. -/
theorem exists_comp_iteratedFDeriv_bounds_on_closedBall {n : ℕ}
    {g : (Fin n → Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 3 g)
    {E₀ : Fin n → Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (F : EuclideanSpace ℝ (Fin n) → (Fin n → Fin n → ℝ))
        (x : EuclideanSpace ℝ (Fin n)),
        ContDiffAt ℝ 3 F x → F x ∈ Metric.closedBall E₀ r →
        ∀ (B₁ B₂ B₃ : ℝ), 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ B₃ →
          ‖fderiv ℝ F x‖ ≤ B₁ →
          ‖iteratedFDeriv ℝ 2 F x‖ ≤ B₂ →
          ‖iteratedFDeriv ℝ 3 F x‖ ≤ B₃ →
          ‖fderiv ℝ (g ∘ F) x‖ ≤ C * B₁ ∧
          ‖iteratedFDeriv ℝ 2 (g ∘ F) x‖ ≤ C * (B₂ + B₁ ^ 2) ∧
          ‖iteratedFDeriv ℝ 3 (g ∘ F) x‖ ≤ C * (B₃ + B₂ * B₁ + B₁ ^ 3) := by
  have hMk : ∀ k : Fin 4, ∃ Mk : ℝ,
      ∀ y ∈ Metric.closedBall E₀ r, ‖iteratedFDeriv ℝ k g y‖ ≤ Mk := fun k ↦ by
    have hcont : Continuous fun y ↦ ‖iteratedFDeriv ℝ k g y‖ :=
      (hg.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ k.isLt)).norm
    obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall E₀ r).exists_isMaxOn
      ⟨E₀, Metric.mem_closedBall_self hr⟩ hcont.continuousOn
    exact ⟨‖iteratedFDeriv ℝ k g y₀‖, fun y hy ↦ hy₀ hy⟩
  choose Mk hMk_bd using hMk
  let M : ℝ := max 1 (max (Mk 1) (max (Mk 2) (Mk 3)))
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := by positivity
  have hM_bd : ∀ y ∈ Metric.closedBall E₀ r, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ‖iteratedFDeriv ℝ k g y‖ ≤ M := fun y hy k hk1 hk3 ↦ by
    interval_cases k
    · exact (hMk_bd 1 y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hMk_bd 2 y hy).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    · exact (hMk_bd 3 y hy).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
  let K : ℝ := max (Fintype.card (OrderedFinpartition 1) : ℝ)
    (max (Fintype.card (OrderedFinpartition 2) : ℝ)
      (Fintype.card (OrderedFinpartition 3) : ℝ))
  have hK1 : (Fintype.card (OrderedFinpartition 1) : ℝ) ≤ K := le_max_left _ _
  have hK2 : (Fintype.card (OrderedFinpartition 2) : ℝ) ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : (Fintype.card (OrderedFinpartition 3) : ℝ) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hK_ge : 1 ≤ K := by
    have h1 : 1 ≤ Fintype.card (OrderedFinpartition 1) :=
      Fintype.card_pos_iff.mpr ⟨OrderedFinpartition.atomic 1⟩
    exact (by exact_mod_cast h1 : (1 : ℝ) ≤ Fintype.card (OrderedFinpartition 1)).trans hK1
  refine ⟨M * K, by nlinarith, fun F x hF hx B₁ B₂ B₃ hB₁_nn hB₂_nn hB₃_nn hB₁ hB₂ hB₃ ↦ ?_⟩
  have hgFx := hM_bd (F x) hx
  refine ⟨?_, ?_, ?_⟩
  · simpa [norm_iteratedFDeriv_one] using norm_iteratedFDeriv_comp_bound_of_le hg hF (by decide)
      (by decide) hM_nn hB₁_nn hK1 hgFx (prod_norm_partSize_le_one hB₁)
  · exact norm_iteratedFDeriv_comp_bound_of_le hg hF (by decide) (by decide) hM_nn
      (add_nonneg hB₂_nn (sq_nonneg B₁)) hK2 hgFx (prod_norm_partSize_le_two hB₂_nn hB₁ hB₂)
  · exact norm_iteratedFDeriv_comp_bound_of_le hg hF (by decide) (by decide) hM_nn
      (add_nonneg (add_nonneg hB₃_nn (mul_nonneg hB₂_nn hB₁_nn)) (pow_nonneg hB₁_nn 3)) hK3 hgFx
      (prod_norm_partSize_le_three hB₁_nn hB₂_nn hB₃_nn hB₁ hB₂ hB₃)

end

end Papers.arxiv_2403_09356
