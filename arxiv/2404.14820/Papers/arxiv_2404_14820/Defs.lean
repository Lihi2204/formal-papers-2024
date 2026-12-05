module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori, Kazuyuki Sekitani, "Variants
   of the slacks-based measure with assurance region and zeros in input-output data",
   arXiv:2404.14820, https://arxiv.org/abs/2404.14820. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for SBM-AR and BRWZ-AR DEA Models

Core carriers, assurance-region predicates, efficiency measures, and zero-handling extensions
from Sections 2–4 of Hori and Sekitani (`arXiv:2404.14820`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_14820

section VectorPredicates

/-- Componentwise strict positivity `0 < v i` (`ℝ^k_{++}`). -/
@[expose] def IsPosVec {k : ℕ} (v : Fin k → ℝ) : Prop :=
  ∀ i, 0 < v i

lemma isPosVec_def {k : ℕ} (v : Fin k → ℝ) :
    IsPosVec v = ∀ i, 0 < v i := rfl

@[simp]
lemma isPosVec_iff {k : ℕ} {v : Fin k → ℝ} :
    IsPosVec v ↔ ∀ i, 0 < v i := .rfl

/-- Componentwise nonnegativity `0 ≤ v i` (`ℝ^k_+`). -/
@[expose] def IsNonnegVec {k : ℕ} (v : Fin k → ℝ) : Prop :=
  ∀ i, 0 ≤ v i

lemma isNonnegVec_def {k : ℕ} (v : Fin k → ℝ) :
    IsNonnegVec v = ∀ i, 0 ≤ v i := rfl

@[simp]
lemma isNonnegVec_iff {k : ℕ} {v : Fin k → ℝ} :
    IsNonnegVec v ↔ ∀ i, 0 ≤ v i := .rfl

lemma IsPosVec.to_isNonnegVec {k : ℕ} {v : Fin k → ℝ} (hv : IsPosVec v) :
    IsNonnegVec v := fun i ↦ (hv i).le

lemma IsPosVec.ne_zero {k : ℕ} [NeZero k] {v : Fin k → ℝ} (hv : IsPosVec v) : v ≠ 0 := by
  intro h0
  have h := hv 0
  rw [h0] at h
  exact lt_irrefl (0 : ℝ) h

/-- Positive-coordinate index set `I(z) = {l | 0 < z l}` (Section 4). -/
@[expose] noncomputable def supportIdx {k : ℕ} (z : Fin k → ℝ) : Finset (Fin k) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun l ↦ 0 < z l

lemma supportIdx_def {k : ℕ} (z : Fin k → ℝ) :
    supportIdx z =
      let _ := Classical.propDecidable
      Finset.univ.filter fun l ↦ 0 < z l := rfl

@[simp]
lemma mem_supportIdx_iff {k : ℕ} {z : Fin k → ℝ} {l : Fin k} :
    l ∈ supportIdx z ↔ 0 < z l := by
  classical
  simp [supportIdx]

lemma supportIdx_eq_univ_of_isPosVec {k : ℕ} {z : Fin k → ℝ} (hz : IsPosVec z) :
    supportIdx z = Finset.univ := by
  ext l
  simp [hz l]

lemma supportIdx_nonempty_of_isNonnegVec_ne_zero {k : ℕ} {z : Fin k → ℝ}
    (hz : IsNonnegVec z) (hne : z ≠ 0) : (supportIdx z).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  apply hne
  ext l
  have hl : ¬ 0 < z l := by
    intro hpos
    have hmem : l ∈ supportIdx z := mem_supportIdx_iff.mpr hpos
    rw [hEmpty] at hmem
    exact Finset.notMem_empty l hmem
  exact le_antisymm (not_lt.mp hl) (hz l)

lemma supportIdx_subset_of_le {k : ℕ} {z z' : Fin k → ℝ} (hle : z ≤ z') :
    supportIdx z ⊆ supportIdx z' := by
  intro l hl
  rw [mem_supportIdx_iff] at hl ⊢
  exact lt_of_lt_of_le hl (hle l)

end VectorPredicates

section AssuranceRegions

/-- Input assurance-region condition `(17)` (`Vcon`): `{v ≥ 0 | v P ≤ 0} ⊆ ℝ^m_{++} ∪ {0}`. -/
@[expose] def SatisfiesVcon {m p : ℕ} (P : Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ v : Fin m → ℝ, IsNonnegVec v → (∀ a, (Pᵀ *ᵥ v) a ≤ 0) → IsPosVec v ∨ v = 0

lemma satisfiesVcon_def {m p : ℕ} (P : Matrix (Fin m) (Fin p) ℝ) :
    SatisfiesVcon P =
      (∀ v : Fin m → ℝ, IsNonnegVec v → (∀ a, (Pᵀ *ᵥ v) a ≤ 0) → IsPosVec v ∨ v = 0) := rfl

@[simp]
lemma satisfiesVcon_iff {m p : ℕ} {P : Matrix (Fin m) (Fin p) ℝ} :
    SatisfiesVcon P ↔
      ∀ v : Fin m → ℝ, IsNonnegVec v → (∀ a, (Pᵀ *ᵥ v) a ≤ 0) → IsPosVec v ∨ v = 0 := .rfl

/-- Repaired nonemptiness condition for `P`: `∅ ≠ {v ≥ 0 | v P ≤ 0, v ≠ 0}`. -/
@[expose] def SatisfiesVconNonempty {m p : ℕ} (P : Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∃ v : Fin m → ℝ, IsNonnegVec v ∧ (∀ a, (Pᵀ *ᵥ v) a ≤ 0) ∧ v ≠ 0

lemma satisfiesVconNonempty_def {m p : ℕ} (P : Matrix (Fin m) (Fin p) ℝ) :
    SatisfiesVconNonempty P =
      (∃ v : Fin m → ℝ, IsNonnegVec v ∧ (∀ a, (Pᵀ *ᵥ v) a ≤ 0) ∧ v ≠ 0) := rfl

@[simp]
lemma satisfiesVconNonempty_iff {m p : ℕ} {P : Matrix (Fin m) (Fin p) ℝ} :
    SatisfiesVconNonempty P ↔
      ∃ v : Fin m → ℝ, IsNonnegVec v ∧ (∀ a, (Pᵀ *ᵥ v) a ≤ 0) ∧ v ≠ 0 := .rfl

/-- Output assurance-region condition `(18)` (`Ucon`):
`∅ ≠ {u ≥ 0 | u Q ≤ 0, u ≠ 0} ⊆ ℝ^s_{++}`. -/
@[expose] def SatisfiesUcon {s q : ℕ} (Q : Matrix (Fin s) (Fin q) ℝ) : Prop :=
  (∃ u : Fin s → ℝ, IsNonnegVec u ∧ (∀ b, (Qᵀ *ᵥ u) b ≤ 0) ∧ u ≠ 0) ∧
    (∀ u : Fin s → ℝ, IsNonnegVec u → (∀ b, (Qᵀ *ᵥ u) b ≤ 0) → u ≠ 0 → IsPosVec u)

lemma satisfiesUcon_def {s q : ℕ} (Q : Matrix (Fin s) (Fin q) ℝ) :
    SatisfiesUcon Q =
      ((∃ u : Fin s → ℝ, IsNonnegVec u ∧ (∀ b, (Qᵀ *ᵥ u) b ≤ 0) ∧ u ≠ 0) ∧
        (∀ u : Fin s → ℝ, IsNonnegVec u → (∀ b, (Qᵀ *ᵥ u) b ≤ 0) → u ≠ 0 → IsPosVec u)) := rfl

@[simp]
lemma satisfiesUcon_iff {s q : ℕ} {Q : Matrix (Fin s) (Fin q) ℝ} :
    SatisfiesUcon Q ↔
      (∃ u : Fin s → ℝ, IsNonnegVec u ∧ (∀ b, (Qᵀ *ᵥ u) b ≤ 0) ∧ u ≠ 0) ∧
        (∀ u : Fin s → ℝ, IsNonnegVec u → (∀ b, (Qᵀ *ᵥ u) b ≤ 0) → u ≠ 0 → IsPosVec u) := .rfl

/-- Thompson et al. (1986) assurance-region matrix `P` of size `m × (2*(m-1))` (`\eqref{MatP}`),
encoding `low i ≤ v i / v 0 ≤ up i` for `i ≥ 1` (`0`-based indexing). -/
@[expose] def thompsonARMat {m : ℕ} (low up : Fin m → ℝ) :
    Matrix (Fin m) (Fin (2 * (m - 1))) ℝ :=
  Matrix.of fun i j ↦
    let k := j.1 / 2 + 1
    if i.1 = 0 then
      if j.1 % 2 = 0 then low ⟨k, by omega⟩ else -up ⟨k, by omega⟩
    else if i.1 = k then
      if j.1 % 2 = 0 then -1 else 1
    else 0

lemma thompsonARMat_def {m : ℕ} (low up : Fin m → ℝ) :
    thompsonARMat low up =
      Matrix.of fun i j ↦
        let k := j.1 / 2 + 1
        if i.1 = 0 then
          if j.1 % 2 = 0 then low ⟨k, by omega⟩ else -up ⟨k, by omega⟩
        else if i.1 = k then
          if j.1 % 2 = 0 then -1 else 1
        else 0 := rfl

@[simp]
lemma thompsonARMat_apply {m : ℕ} (low up : Fin m → ℝ) (i : Fin m)
    (j : Fin (2 * (m - 1))) :
    thompsonARMat low up i j =
      let k := j.1 / 2 + 1
      if i.1 = 0 then
        if j.1 % 2 = 0 then low ⟨k, by omega⟩ else -up ⟨k, by omega⟩
      else if i.1 = k then
        if j.1 % 2 = 0 then -1 else 1
      else 0 := rfl

end AssuranceRegions

section PPSAndFrontiers

/-- Production possibility set `T` under production trade-offs `P, Q` (`\eqref{PPS}`). -/
@[expose] def pps {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ) :
    Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {xy | ∃ (lam : Fin n → ℝ) (alpha : Fin p → ℝ) (beta : Fin q → ℝ),
    IsNonnegVec lam ∧ IsNonnegVec alpha ∧ IsNonnegVec beta ∧
      (∀ i, (∑ j, lam j * X j i) - (P *ᵥ alpha) i ≤ xy.1 i) ∧
      (∀ r, xy.2 r ≤ (∑ j, lam j * Y j r) + (Q *ᵥ beta) r)}

lemma pps_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ) :
    pps X Y P Q =
      {xy | ∃ (lam : Fin n → ℝ) (alpha : Fin p → ℝ) (beta : Fin q → ℝ),
        IsNonnegVec lam ∧ IsNonnegVec alpha ∧ IsNonnegVec beta ∧
          (∀ i, (∑ j, lam j * X j i) - (P *ᵥ alpha) i ≤ xy.1 i) ∧
          (∀ r, xy.2 r ≤ (∑ j, lam j * Y j r) + (Q *ᵥ beta) r)} := rfl

@[simp]
lemma mem_pps_iff {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {xy : (Fin m → ℝ) × (Fin s → ℝ)} :
    xy ∈ pps X Y P Q ↔
      ∃ (lam : Fin n → ℝ) (alpha : Fin p → ℝ) (beta : Fin q → ℝ),
        IsNonnegVec lam ∧ IsNonnegVec alpha ∧ IsNonnegVec beta ∧
          (∀ i, (∑ j, lam j * X j i) - (P *ᵥ alpha) i ≤ xy.1 i) ∧
          (∀ r, xy.2 r ≤ (∑ j, lam j * Y j r) + (Q *ᵥ beta) r) := .rfl

/-- Every observed DMU `(X j₀, Y j₀)` belongs to `pps X Y P Q`. -/
lemma dmu_mem_pps {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ) (j₀ : Fin n) :
    (X j₀, Y j₀) ∈ pps X Y P Q := by
  classical
  refine ⟨Pi.single j₀ 1, 0, 0, ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_, ?_⟩
  · intro j
    by_cases h : j = j₀ <;> simp [h]
  · intro i
    simp [Pi.single_apply]
  · intro r
    simp [Pi.single_apply]

/-- Free disposability of `pps`: increasing inputs and decreasing outputs preserves membership. -/
lemma pps_mono {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {xy xy' : (Fin m → ℝ) × (Fin s → ℝ)}
    (hxy : xy ∈ pps X Y P Q) (hx : xy.1 ≤ xy'.1) (hy : xy'.2 ≤ xy.2) :
    xy' ∈ pps X Y P Q := by
  obtain ⟨lam, alpha, beta, hlam, ha, hb, hxle, hyle⟩ := hxy
  exact ⟨lam, alpha, beta, hlam, ha, hb,
    fun i ↦ (hxle i).trans (hx i), fun r ↦ (hy r).trans (hyle r)⟩

/-- `pps X Y P Q` is closed under nonnegative scaling. -/
lemma smul_mem_pps {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {xy : (Fin m → ℝ) × (Fin s → ℝ)} {t : ℝ} (ht : 0 ≤ t) (hxy : xy ∈ pps X Y P Q) :
    (t • xy.1, t • xy.2) ∈ pps X Y P Q := by
  obtain ⟨lam, alpha, beta, hlam, ha, hb, hxle, hyle⟩ := hxy
  refine ⟨t • lam, t • alpha, t • beta, fun j ↦ mul_nonneg ht (hlam j),
    fun a ↦ mul_nonneg ht (ha a), fun b ↦ mul_nonneg ht (hb b), fun i ↦ ?_, fun r ↦ ?_⟩
  · have h1 : (∑ j, (t • lam) j * X j i) - (P *ᵥ (t • alpha)) i =
        t * ((∑ j, lam j * X j i) - (P *ᵥ alpha) i) := by
      simp [Matrix.mulVec_smul, Finset.mul_sum, mul_assoc, mul_sub]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hxle i) ht
  · have h2 : (∑ j, (t • lam) j * Y j r) + (Q *ᵥ (t • beta)) r =
        t * ((∑ j, lam j * Y j r) + (Q *ᵥ beta) r) := by
      simp [Matrix.mulVec_smul, Finset.mul_sum, mul_assoc, mul_add]
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hyle r) ht

/-- `pps X Y P Q` is convex. -/
theorem convex_pps {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ) :
    Convex ℝ (pps X Y P Q) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb _
  obtain ⟨lam₁, α₁, β₁, hl₁, ha₁, hb₁, hx₁, hy₁⟩ := h₁
  obtain ⟨lam₂, α₂, β₂, hl₂, ha₂, hb₂, hx₂, hy₂⟩ := h₂
  refine ⟨a • lam₁ + b • lam₂, a • α₁ + b • α₂, a • β₁ + b • β₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; exact add_nonneg (mul_nonneg ha (hl₁ j)) (mul_nonneg hb (hl₂ j))
  · intro k; exact add_nonneg (mul_nonneg ha (ha₁ k)) (mul_nonneg hb (ha₂ k))
  · intro k; exact add_nonneg (mul_nonneg ha (hb₁ k)) (mul_nonneg hb (hb₂ k))
  · intro i
    have hcalc : (∑ j, (a • lam₁ + b • lam₂) j * X j i) -
        (P *ᵥ (a • α₁ + b • α₂)) i =
        a * ((∑ j, lam₁ j * X j i) - (P *ᵥ α₁) i) +
        b * ((∑ j, lam₂ j * X j i) - (P *ᵥ α₂) i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Matrix.mulVec_add, Matrix.mulVec_smul, mul_assoc, ← Finset.mul_sum]
      ring
    rw [hcalc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx₁ i) ha)
      (mul_le_mul_of_nonneg_left (hx₂ i) hb)
  · intro r
    have hcalc : (∑ j, (a • lam₁ + b • lam₂) j * Y j r) +
        (Q *ᵥ (a • β₁ + b • β₂)) r =
        a * ((∑ j, lam₁ j * Y j r) + (Q *ᵥ β₁) r) +
        b * ((∑ j, lam₂ j * Y j r) + (Q *ᵥ β₂) r) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Matrix.mulVec_add, Matrix.mulVec_smul, mul_assoc, ← Finset.mul_sum]
      ring
    rw [hcalc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy₁ r) ha)
      (mul_le_mul_of_nonneg_left (hy₂ r) hb)

/-- Strongly efficient frontier `∂^s(T)` (`\eqref{partialS}`). -/
@[expose] def strongFrontier {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {xy ∈ T | ∀ xy', xy'.1 ≤ xy.1 → xy.2 ≤ xy'.2 → (xy'.1 ≠ xy.1 ∨ xy'.2 ≠ xy.2) → xy' ∉ T}

lemma strongFrontier_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    strongFrontier T =
      {xy ∈ T | ∀ xy', xy'.1 ≤ xy.1 → xy.2 ≤ xy'.2 → (xy'.1 ≠ xy.1 ∨ xy'.2 ≠ xy.2) → xy' ∉ T} :=
  rfl

@[simp]
lemma mem_strongFrontier_iff {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {xy : (Fin m → ℝ) × (Fin s → ℝ)} :
    xy ∈ strongFrontier T ↔
      xy ∈ T ∧ ∀ xy', xy'.1 ≤ xy.1 → xy.2 ≤ xy'.2 →
        (xy'.1 ≠ xy.1 ∨ xy'.2 ≠ xy.2) → xy' ∉ T := .rfl

/-- Weakly efficient frontier `∂^w(T)` (`\eqref{partialW}`). -/
@[expose] def weakFrontier {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {xy ∈ T | ∀ xy', (∀ i, xy'.1 i < xy.1 i) → (∀ r, xy.2 r < xy'.2 r) → xy' ∉ T}

lemma weakFrontier_def {m s : ℕ} (T : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    weakFrontier T =
      {xy ∈ T | ∀ xy', (∀ i, xy'.1 i < xy.1 i) → (∀ r, xy.2 r < xy'.2 r) → xy' ∉ T} := rfl

@[simp]
lemma mem_weakFrontier_iff {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {xy : (Fin m → ℝ) × (Fin s → ℝ)} :
    xy ∈ weakFrontier T ↔
      xy ∈ T ∧ ∀ xy', (∀ i, xy'.1 i < xy.1 i) → (∀ r, xy.2 r < xy'.2 r) → xy' ∉ T := .rfl

/-- Always `∂^s(T) ⊆ ∂^w(T)` (`m ≥ 1`). -/
theorem strongFrontier_subset_weakFrontier {m s : ℕ} [NeZero m]
    (T : Set ((Fin m → ℝ) × (Fin s → ℝ))) :
    strongFrontier T ⊆ weakFrontier T := by
  rintro ⟨x, y⟩ ⟨hxT, hStrong⟩
  refine ⟨hxT, fun ⟨x', y'⟩ hx' hy' ↦ hStrong ⟨x', y'⟩ ?_ ?_ ?_⟩
  · exact fun i ↦ (hx' i).le
  · exact fun r ↦ (hy' r).le
  · left
    intro hEq
    have h0 := hx' (0 : Fin m)
    rw [hEq] at h0
    exact lt_irrefl _ h0

end PPSAndFrontiers

section ObjectivesAndModels

/-- Input efficiency factor `g_-(d^-) = 1 - (1/m) ∑ d^-_i / x_i`. -/
@[expose] noncomputable def gMinus {m : ℕ} (x dMinus : Fin m → ℝ) : ℝ :=
  1 - (∑ i : Fin m, dMinus i / x i) / (m : ℝ)

lemma gMinus_def {m : ℕ} (x dMinus : Fin m → ℝ) :
    gMinus x dMinus = 1 - (∑ i : Fin m, dMinus i / x i) / (m : ℝ) := rfl

@[simp]
lemma gMinus_zero {m : ℕ} (x : Fin m → ℝ) : gMinus x 0 = 1 := by
  simp [gMinus]

/-- SBM output efficiency factor `g_+(d^+) = s / ∑ (1 + d^+_r / y_r)`. -/
@[expose] noncomputable def gPlus {s : ℕ} (y dPlus : Fin s → ℝ) : ℝ :=
  (s : ℝ) / ∑ r : Fin s, (1 + dPlus r / y r)

lemma gPlus_def {s : ℕ} (y dPlus : Fin s → ℝ) :
    gPlus y dPlus = (s : ℝ) / ∑ r : Fin s, (1 + dPlus r / y r) := rfl

@[simp]
lemma gPlus_zero {s : ℕ} [NeZero s] (y : Fin s → ℝ) : gPlus y 0 = 1 := by
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  simp [gPlus, div_self hs]

/-- BRWZ output efficiency factor `h_+(d^+) = (1/s) ∑ 1 / (1 + d^+_r / y_r)`. -/
@[expose] noncomputable def hPlus {s : ℕ} (y dPlus : Fin s → ℝ) : ℝ :=
  (∑ r : Fin s, 1 / (1 + dPlus r / y r)) / (s : ℝ)

lemma hPlus_def {s : ℕ} (y dPlus : Fin s → ℝ) :
    hPlus y dPlus = (∑ r : Fin s, 1 / (1 + dPlus r / y r)) / (s : ℝ) := rfl

@[simp]
lemma hPlus_zero {s : ℕ} [NeZero s] (y : Fin s → ℝ) : hPlus y 0 = 1 := by
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  simp [hPlus, div_self hs]

/-- Natural zero-handling input factor `g_x^♮(δ^-) = 1 - (1/m) ∑_{i ∈ I(x)} δ^-_i`. -/
@[expose] noncomputable def gNatMinus {m : ℕ} (x deltaMinus : Fin m → ℝ) : ℝ :=
  1 - (∑ i ∈ supportIdx x, deltaMinus i) / (m : ℝ)

lemma gNatMinus_def {m : ℕ} (x deltaMinus : Fin m → ℝ) :
    gNatMinus x deltaMinus = 1 - (∑ i ∈ supportIdx x, deltaMinus i) / (m : ℝ) := rfl

@[simp]
lemma gNatMinus_zero {m : ℕ} (x : Fin m → ℝ) : gNatMinus x 0 = 1 := by
  simp [gNatMinus]

/-- Natural zero-handling SBM output factor `g_y^♮(δ^+) = s / (s + ∑_{r ∈ I(y)} δ^+_r)`. -/
@[expose] noncomputable def gNatPlus {s : ℕ} (y deltaPlus : Fin s → ℝ) : ℝ :=
  (s : ℝ) / ((s : ℝ) + ∑ r ∈ supportIdx y, deltaPlus r)

lemma gNatPlus_def {s : ℕ} (y deltaPlus : Fin s → ℝ) :
    gNatPlus y deltaPlus = (s : ℝ) / ((s : ℝ) + ∑ r ∈ supportIdx y, deltaPlus r) := rfl

@[simp]
lemma gNatPlus_zero {s : ℕ} [NeZero s] (y : Fin s → ℝ) : gNatPlus y 0 = 1 := by
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  simp [gNatPlus, div_self hs]

/-- Natural zero-handling BRWZ output factor
`h_y^♮(δ^+) = (1/s) ∑_{r ∈ I(y)} 1/(1 + δ^+_r) + 1 - |I(y)|/s`. -/
@[expose] noncomputable def hNatPlus {s : ℕ} (y deltaPlus : Fin s → ℝ) : ℝ :=
  (∑ r ∈ supportIdx y, 1 / (1 + deltaPlus r)) / (s : ℝ) + 1 -
    ((supportIdx y).card : ℝ) / (s : ℝ)

lemma hNatPlus_def {s : ℕ} (y deltaPlus : Fin s → ℝ) :
    hNatPlus y deltaPlus =
      (∑ r ∈ supportIdx y, 1 / (1 + deltaPlus r)) / (s : ℝ) + 1 -
        ((supportIdx y).card : ℝ) / (s : ℝ) := rfl

@[simp]
lemma hNatPlus_zero {s : ℕ} (y : Fin s → ℝ) : hNatPlus y 0 = 1 := by
  simp [hNatPlus]

/-- Feasibility predicate for SBM-AR `\eqref{P1}`–`\eqref{P3}` and BRWZ-AR `\eqref{BRWZ-AR}`. -/
@[expose] def SBMARFeasible {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ)
    (lam : Fin n → ℝ) (alpha : Fin p → ℝ) (beta : Fin q → ℝ)
    (dMinus : Fin m → ℝ) (dPlus : Fin s → ℝ) : Prop :=
  IsNonnegVec lam ∧ IsNonnegVec alpha ∧ IsNonnegVec beta ∧
    IsNonnegVec dMinus ∧ IsNonnegVec dPlus ∧
    (∀ i, (∑ j, lam j * X j i) - (P *ᵥ alpha) i + dMinus i = x i) ∧
    (∀ r, (∑ j, lam j * Y j r) + (Q *ᵥ beta) r - dPlus r = y r)

lemma sbmARFeasible_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ)
    (lam : Fin n → ℝ) (alpha : Fin p → ℝ) (beta : Fin q → ℝ)
    (dMinus : Fin m → ℝ) (dPlus : Fin s → ℝ) :
    SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus =
      (IsNonnegVec lam ∧ IsNonnegVec alpha ∧ IsNonnegVec beta ∧
        IsNonnegVec dMinus ∧ IsNonnegVec dPlus ∧
        (∀ i, (∑ j, lam j * X j i) - (P *ᵥ alpha) i + dMinus i = x i) ∧
        (∀ r, (∑ j, lam j * Y j r) + (Q *ᵥ beta) r - dPlus r = y r)) := rfl

@[simp]
lemma sbmARFeasible_iff {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    {lam : Fin n → ℝ} {alpha : Fin p → ℝ} {beta : Fin q → ℝ}
    {dMinus : Fin m → ℝ} {dPlus : Fin s → ℝ} :
    SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus ↔
      IsNonnegVec lam ∧ IsNonnegVec alpha ∧ IsNonnegVec beta ∧
        IsNonnegVec dMinus ∧ IsNonnegVec dPlus ∧
        (∀ i, (∑ j, lam j * X j i) - (P *ᵥ alpha) i + dMinus i = x i) ∧
        (∀ r, (∑ j, lam j * Y j r) + (Q *ᵥ beta) r - dPlus r = y r) := .rfl

/-- Optimality predicate for SBM-AR (`\eqref{P0}`–`\eqref{P3}`). -/
@[expose] def IsSBMAROptimal {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ)
    (lam : Fin n → ℝ) (alpha : Fin p → ℝ) (beta : Fin q → ℝ)
    (dMinus : Fin m → ℝ) (dPlus : Fin s → ℝ) : Prop :=
  SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus ∧
    ∀ lam' alpha' beta' dM' dP',
      SBMARFeasible X Y P Q x y lam' alpha' beta' dM' dP' →
      gMinus x dMinus * gPlus y dPlus ≤ gMinus x dM' * gPlus y dP'

lemma isSBMAROptimal_iff {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    {lam : Fin n → ℝ} {alpha : Fin p → ℝ} {beta : Fin q → ℝ}
    {dMinus : Fin m → ℝ} {dPlus : Fin s → ℝ} :
    IsSBMAROptimal X Y P Q x y lam alpha beta dMinus dPlus ↔
      SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus ∧
        ∀ lam' alpha' beta' dM' dP',
          SBMARFeasible X Y P Q x y lam' alpha' beta' dM' dP' →
          gMinus x dMinus * gPlus y dPlus ≤ gMinus x dM' * gPlus y dP' := .rfl

/-- Optimality predicate for BRWZ-AR (`\eqref{BRWZ-AR}`). -/
@[expose] def IsBRWZAROptimal {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ)
    (lam : Fin n → ℝ) (alpha : Fin p → ℝ) (beta : Fin q → ℝ)
    (dMinus : Fin m → ℝ) (dPlus : Fin s → ℝ) : Prop :=
  SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus ∧
    ∀ lam' alpha' beta' dM' dP',
      SBMARFeasible X Y P Q x y lam' alpha' beta' dM' dP' →
      gMinus x dMinus * hPlus y dPlus ≤ gMinus x dM' * hPlus y dP'

lemma isBRWZAROptimal_iff {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    {lam : Fin n → ℝ} {alpha : Fin p → ℝ} {beta : Fin q → ℝ}
    {dMinus : Fin m → ℝ} {dPlus : Fin s → ℝ} :
    IsBRWZAROptimal X Y P Q x y lam alpha beta dMinus dPlus ↔
      SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus ∧
        ∀ lam' alpha' beta' dM' dP',
          SBMARFeasible X Y P Q x y lam' alpha' beta' dM' dP' →
          gMinus x dMinus * hPlus y dPlus ≤ gMinus x dM' * hPlus y dP' := .rfl

/-- Dual feasibility for SBM-AR (`\eqref{D1}`–`\eqref{D3}`). -/
@[expose] def SBMARDualFeasible {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (v : Fin m → ℝ) (u : Fin s → ℝ) : Prop :=
  (∀ j, u ⬝ᵥ Y j - v ⬝ᵥ X j ≤ 0) ∧
    (∀ i, 1 / ((m : ℝ) * x i) ≤ v i) ∧
    (∀ r, (1 + u ⬝ᵥ y - v ⬝ᵥ x) / ((s : ℝ) * y r) ≤ u r) ∧
    (∀ a, (Pᵀ *ᵥ v) a ≤ 0) ∧
    (∀ b, (Qᵀ *ᵥ u) b ≤ 0)

lemma sbmARDualFeasible_iff {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {v : Fin m → ℝ} {u : Fin s → ℝ} :
    SBMARDualFeasible X Y P Q x y v u ↔
      (∀ j, u ⬝ᵥ Y j - v ⬝ᵥ X j ≤ 0) ∧
        (∀ i, 1 / ((m : ℝ) * x i) ≤ v i) ∧
        (∀ r, (1 + u ⬝ᵥ y - v ⬝ᵥ x) / ((s : ℝ) * y r) ≤ u r) ∧
        (∀ a, (Pᵀ *ᵥ v) a ≤ 0) ∧
        (∀ b, (Qᵀ *ᵥ u) b ≤ 0) := .rfl

/-- Optimal value of SBM-AR (`\eqref{P0}`–`\eqref{P3}`). -/
@[expose] noncomputable def sbmARVal {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ lam alpha beta dMinus dPlus,
    SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus ∧
    val = gMinus x dMinus * gPlus y dPlus}

lemma sbmARVal_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    sbmARVal X Y P Q x y =
      sInf {val : ℝ | ∃ lam alpha beta dMinus dPlus,
        SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus ∧
        val = gMinus x dMinus * gPlus y dPlus} := rfl

/-- Optimal value of BRWZ-AR (`\eqref{BRWZ-AR}`). -/
@[expose] noncomputable def brwzARVal {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ lam alpha beta dMinus dPlus,
    SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus ∧
    val = gMinus x dMinus * hPlus y dPlus}

lemma brwzARVal_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    brwzARVal X Y P Q x y =
      sInf {val : ℝ | ∃ lam alpha beta dMinus dPlus,
        SBMARFeasible X Y P Q x y lam alpha beta dMinus dPlus ∧
        val = gMinus x dMinus * hPlus y dPlus} := rfl

/-- Feasible slack pairs `(d^-, d^+)` for closest-target max SBM-AR and max BRWZ-AR
(`\eqref{maxSBM-AR}`, `\eqref{maxBRWZ-AR}`). -/
@[expose] def FrontierSlackFeasible {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) (dMinus : Fin m → ℝ) (dPlus : Fin s → ℝ) : Prop :=
  IsNonnegVec dMinus ∧ IsNonnegVec dPlus ∧ (x - dMinus, y + dPlus) ∈ strongFrontier (pps X Y P Q)

@[simp]
lemma frontierSlackFeasible_iff {n m s p q : ℕ} {X : Fin n → Fin m → ℝ}
    {Y : Fin n → Fin s → ℝ} {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {dMinus : Fin m → ℝ} {dPlus : Fin s → ℝ} :
    FrontierSlackFeasible X Y P Q x y dMinus dPlus ↔
      IsNonnegVec dMinus ∧ IsNonnegVec dPlus ∧
        (x - dMinus, y + dPlus) ∈ strongFrontier (pps X Y P Q) := .rfl

/-- Closer-target max SBM-AR efficiency measure `F_S(x, y)` (`\eqref{maxSBM-AR}`). -/
@[expose] noncomputable def F_S {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ dMinus dPlus,
    FrontierSlackFeasible X Y P Q x y dMinus dPlus ∧
    val = gMinus x dMinus * gPlus y dPlus}

lemma F_S_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    F_S X Y P Q x y =
      sSup {val : ℝ | ∃ dMinus dPlus,
        FrontierSlackFeasible X Y P Q x y dMinus dPlus ∧
        val = gMinus x dMinus * gPlus y dPlus} := rfl

/-- Closer-target max BRWZ-AR efficiency measure `F_B(x, y)` (`\eqref{maxBRWZ-AR}`). -/
@[expose] noncomputable def F_B {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ dMinus dPlus,
    FrontierSlackFeasible X Y P Q x y dMinus dPlus ∧
    val = gMinus x dMinus * hPlus y dPlus}

lemma F_B_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    F_B X Y P Q x y =
      sSup {val : ℝ | ∃ dMinus dPlus,
        FrontierSlackFeasible X Y P Q x y dMinus dPlus ∧
        val = gMinus x dMinus * hPlus y dPlus} := rfl

/-- Input-oriented least distance inefficiency measure `D^-(x, y)` (`\eqref{LeastInput}`). -/
@[expose] noncomputable def DMinus {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ dMinus : Fin m → ℝ,
    IsNonnegVec dMinus ∧ (x - dMinus, y) ∈ strongFrontier (pps X Y P Q) ∧
    val = ∑ i : Fin m, dMinus i / x i}

lemma DMinus_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    DMinus X Y P Q x y =
      sInf {val : ℝ | ∃ dMinus : Fin m → ℝ,
        IsNonnegVec dMinus ∧ (x - dMinus, y) ∈ strongFrontier (pps X Y P Q) ∧
        val = ∑ i : Fin m, dMinus i / x i} := rfl

/-- Output-oriented least distance inefficiency measure `D^+(x, y)` (`\eqref{LeastOutput}`). -/
@[expose] noncomputable def DPlus {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ dPlus : Fin s → ℝ,
    IsNonnegVec dPlus ∧ (x, y + dPlus) ∈ strongFrontier (pps X Y P Q) ∧
    val = ∑ r : Fin s, dPlus r / y r}

lemma DPlus_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    DPlus X Y P Q x y =
      sInf {val : ℝ | ∃ dPlus : Fin s → ℝ,
        IsNonnegVec dPlus ∧ (x, y + dPlus) ∈ strongFrontier (pps X Y P Q) ∧
        val = ∑ r : Fin s, dPlus r / y r} := rfl

/-- Feasible normalized rate pairs `(δ^-, δ^+)` for natural zero-handling models
(`\eqref{maxSBM-ARnatural}`, `\eqref{maxBRWZ-ARnatural}`). -/
@[expose] def NatSlackFeasible {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ)
    (deltaMinus : Fin m → ℝ) (deltaPlus : Fin s → ℝ) : Prop :=
  IsNonnegVec deltaMinus ∧ IsNonnegVec deltaPlus ∧
    (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
    (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
    (fun i ↦ x i - deltaMinus i * x i, fun r ↦ y r + deltaPlus r * y r) ∈
      strongFrontier (pps X Y P Q)

@[simp]
lemma natSlackFeasible_iff {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    {deltaMinus : Fin m → ℝ} {deltaPlus : Fin s → ℝ} :
    NatSlackFeasible X Y P Q x y deltaMinus deltaPlus ↔
      IsNonnegVec deltaMinus ∧ IsNonnegVec deltaPlus ∧
        (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
        (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
        (fun i ↦ x i - deltaMinus i * x i, fun r ↦ y r + deltaPlus r * y r) ∈
          strongFrontier (pps X Y P Q) := .rfl

/-- Natural zero-handling max SBM-AR measure `F_S^♮(x, y)` (`\eqref{maxSBM-ARnatural}`). -/
@[expose] noncomputable def F_SNat {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ deltaMinus deltaPlus,
    NatSlackFeasible X Y P Q x y deltaMinus deltaPlus ∧
    val = gNatMinus x deltaMinus * gNatPlus y deltaPlus}

lemma F_SNat_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    F_SNat X Y P Q x y =
      sSup {val : ℝ | ∃ deltaMinus deltaPlus,
        NatSlackFeasible X Y P Q x y deltaMinus deltaPlus ∧
        val = gNatMinus x deltaMinus * gNatPlus y deltaPlus} := rfl

/-- Natural zero-handling max BRWZ-AR measure `F_B^♮(x, y)` (`\eqref{maxBRWZ-ARnatural}`). -/
@[expose] noncomputable def F_BNat {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ deltaMinus deltaPlus,
    NatSlackFeasible X Y P Q x y deltaMinus deltaPlus ∧
    val = gNatMinus x deltaMinus * hNatPlus y deltaPlus}

lemma F_BNat_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    F_BNat X Y P Q x y =
      sSup {val : ℝ | ∃ deltaMinus deltaPlus,
        NatSlackFeasible X Y P Q x y deltaMinus deltaPlus ∧
        val = gNatMinus x deltaMinus * hNatPlus y deltaPlus} := rfl

/-- Natural zero-handling input least distance `D^{♮-}(x, y)` (`\eqref{LeastInputS}`). -/
@[expose] noncomputable def DNatMinus {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ deltaMinus : Fin m → ℝ,
    IsNonnegVec deltaMinus ∧
    (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
    (fun i ↦ x i - deltaMinus i * x i, y) ∈ strongFrontier (pps X Y P Q) ∧
    val = ∑ i ∈ supportIdx x, deltaMinus i}

lemma DNatMinus_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    DNatMinus X Y P Q x y =
      sInf {val : ℝ | ∃ deltaMinus : Fin m → ℝ,
        IsNonnegVec deltaMinus ∧
        (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
        (fun i ↦ x i - deltaMinus i * x i, y) ∈ strongFrontier (pps X Y P Q) ∧
        val = ∑ i ∈ supportIdx x, deltaMinus i} := rfl

/-- Natural zero-handling output least distance `D^{♮+}(x, y)` (`\eqref{LeastOutputS}`). -/
@[expose] noncomputable def DNatPlus {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ deltaPlus : Fin s → ℝ,
    IsNonnegVec deltaPlus ∧
    (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
    (x, fun r ↦ y r + deltaPlus r * y r) ∈ strongFrontier (pps X Y P Q) ∧
    val = ∑ r ∈ supportIdx y, deltaPlus r}

lemma DNatPlus_def {n m s p q : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    DNatPlus X Y P Q x y =
      sInf {val : ℝ | ∃ deltaPlus : Fin s → ℝ,
        IsNonnegVec deltaPlus ∧
        (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
        (x, fun r ↦ y r + deltaPlus r * y r) ∈ strongFrontier (pps X Y P Q) ∧
        val = ∑ r ∈ supportIdx y, deltaPlus r} := rfl

end ObjectivesAndModels

section AxiomsOfEfficiency

/-- Indication of Efficiency (I) on domain `S` with respect to PPS `T` (Section 2). -/
@[expose] def HasIndication {m s : ℕ} (T S : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (F : (Fin m → ℝ) → (Fin s → ℝ) → ℝ) : Prop :=
  ∀ xy ∈ S, F xy.1 xy.2 = 1 ↔ xy ∈ strongFrontier T

@[simp]
lemma hasIndication_iff {m s : ℕ} {T S : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {F : (Fin m → ℝ) → (Fin s → ℝ) → ℝ} :
    HasIndication T S F ↔ ∀ xy ∈ S, F xy.1 xy.2 = 1 ↔ xy ∈ strongFrontier T := .rfl

/-- Weak Monotonicity (WM) on domain `S` (Section 2). -/
@[expose] def IsWeaklyMonotoneOn {m s : ℕ} (S : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (F : (Fin m → ℝ) → (Fin s → ℝ) → ℝ) : Prop :=
  ∀ xy ∈ S, ∀ xy' ∈ S, xy.1 ≤ xy'.1 → xy'.2 ≤ xy.2 → F xy'.1 xy'.2 ≤ F xy.1 xy.2

@[simp]
lemma isWeaklyMonotoneOn_iff {m s : ℕ} {S : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {F : (Fin m → ℝ) → (Fin s → ℝ) → ℝ} :
    IsWeaklyMonotoneOn S F ↔
      ∀ xy ∈ S, ∀ xy' ∈ S, xy.1 ≤ xy'.1 → xy'.2 ≤ xy.2 → F xy'.1 xy'.2 ≤ F xy.1 xy.2 := .rfl

/-- Strong Monotonicity (SM) on domain `S` (Section 2). -/
@[expose] def IsStronglyMonotoneOn {m s : ℕ} (S : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (F : (Fin m → ℝ) → (Fin s → ℝ) → ℝ) : Prop :=
  ∀ xy ∈ S, ∀ xy' ∈ S, xy.1 ≤ xy'.1 → xy'.2 ≤ xy.2 →
    (xy.1 ≠ xy'.1 ∨ xy.2 ≠ xy'.2) → F xy'.1 xy'.2 < F xy.1 xy.2

@[simp]
lemma isStronglyMonotoneOn_iff {m s : ℕ} {S : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {F : (Fin m → ℝ) → (Fin s → ℝ) → ℝ} :
    IsStronglyMonotoneOn S F ↔
      ∀ xy ∈ S, ∀ xy' ∈ S, xy.1 ≤ xy'.1 → xy'.2 ≤ xy.2 →
        (xy.1 ≠ xy'.1 ∨ xy.2 ≠ xy'.2) → F xy'.1 xy'.2 < F xy.1 xy.2 := .rfl

lemma IsStronglyMonotoneOn.to_isWeaklyMonotoneOn {m s : ℕ}
    {S : Set ((Fin m → ℝ) × (Fin s → ℝ))} {F : (Fin m → ℝ) → (Fin s → ℝ) → ℝ}
    (hSM : IsStronglyMonotoneOn S F) : IsWeaklyMonotoneOn S F := by
  intro xy hxy xy' hxy' hx hy
  by_cases hEq : xy.1 = xy'.1 ∧ xy.2 = xy'.2
  · rw [hEq.1, hEq.2]
  · rw [not_and_or] at hEq
    exact (hSM xy hxy xy' hxy' hx hy hEq).le

/-- Positive-data subdomain `T ∩ ℝ^{m+s}_{++}`. -/
@[expose] def posDomain {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ) :
    Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {xy ∈ pps X Y P Q | IsPosVec xy.1 ∧ IsPosVec xy.2}

@[simp]
lemma mem_posDomain_iff {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {xy : (Fin m → ℝ) × (Fin s → ℝ)} :
    xy ∈ posDomain X Y P Q ↔ xy ∈ pps X Y P Q ∧ IsPosVec xy.1 ∧ IsPosVec xy.2 := .rfl

/-- Nonnegative nonzero-data subdomain `T ∩ ((ℝ^m_+ \ {0}) × (ℝ^s_+ \ {0}))`. -/
@[expose] def nonnegNzDomain {n m s p q : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ) :
    Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {xy ∈ pps X Y P Q | IsNonnegVec xy.1 ∧ xy.1 ≠ 0 ∧ IsNonnegVec xy.2 ∧ xy.2 ≠ 0}

@[simp]
lemma mem_nonnegNzDomain_iff {n m s p q : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    {xy : (Fin m → ℝ) × (Fin s → ℝ)} :
    xy ∈ nonnegNzDomain X Y P Q ↔
      xy ∈ pps X Y P Q ∧ IsNonnegVec xy.1 ∧ xy.1 ≠ 0 ∧ IsNonnegVec xy.2 ∧ xy.2 ≠ 0 := .rfl

lemma posDomain_subset_nonnegNzDomain {n m s p q : ℕ} [NeZero m] [NeZero s]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ) :
    posDomain X Y P Q ⊆ nonnegNzDomain X Y P Q := by
  rintro ⟨x, y⟩ ⟨hT, hx, hy⟩
  exact ⟨hT, hx.to_isNonnegVec, hx.ne_zero, hy.to_isNonnegVec, hy.ne_zero⟩

end AxiomsOfEfficiency

end Papers.arxiv_2404_14820
