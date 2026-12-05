module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Line-Point Error, Chebyshev Bootstrap, Total-Degree Reduction, and 3-Space Skew-Line Bounds

This module provides the foundational finite-field line-point combinatorics and algebraic
reductions shared by the Friedl–Sudan low-degree test (`LowDegreeBivariate.lean`,
`LowDegreeTest.lean`) and the `PDQMA`/`DQMA` soundness proofs:

- `nonzeroDirs`, `pointError`, `linePointError`: line-point disagreement statistics over `F^n`.
- `sum_line_hits`, `sum_line_hits_pairs`: exact first- and second-moment identities for random
  affine lines in `F^n`.
- `ldt_zero_degree`: exact `d = 0` low-degree test for all `n ≥ 1` and all finite fields `F`.
- `chebyshev_bootstrap_error`: sharpens any coarse proximity bound (`≤ 9 / 20`) to
  `(21 / 20) * linePointError f G`.
- `totalDegree_le_of_close_to_line_table`: upgrades `totalDegree ≤ 2 * d` to `totalDegree ≤ d`
  using `MvPolynomial.homogeneousComponent` and Schwartz–Zippel.
- `affine3Space_skewLine_chebyshev`: Chebyshev bound for a random affine 3-space catching
  low-degree violations via its `q^2` pairwise-independent skew lines.

## Main results

* `Papers.arxiv_2403_02543.ldt_zero_degree`: exact degree-`0` low-degree test.
* `Papers.arxiv_2403_02543.chebyshev_bootstrap_error`: Chebyshev error sharpening.
* `Papers.arxiv_2403_02543.totalDegree_le_of_close_to_line_table`: total-degree reduction.
* `Papers.arxiv_2403_02543.affine3Space_skewLine_chebyshev`: 3-space skew-line Chebyshev bound.
-/

public section

namespace Papers.arxiv_2403_02543

open Finset Polynomial
open scoped BigOperators

/-! ### Line-Point Error Definitions and Exact Pairwise-Independence Variance -/

/-- Nonzero direction vectors in `Fin n → F`. -/
@[expose] def nonzeroDirs (n : ℕ) (F : Type*) [Zero F] [Fintype F] [DecidableEq F] :
    Finset (Fin n → F) :=
  Finset.univ.filter (· ≠ 0)

theorem nonzeroDirs_eq (n : ℕ) (F : Type*) [Zero F] [Fintype F] [DecidableEq F] :
    nonzeroDirs n F = Finset.univ.filter (· ≠ 0) := rfl

@[simp]
theorem mem_nonzeroDirs {n : ℕ} {F : Type*} [Zero F] [Fintype F] [DecidableEq F]
    {v : Fin n → F} : v ∈ nonzeroDirs n F ↔ v ≠ 0 := by
  simp [nonzeroDirs]

theorem card_nonzeroDirs (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (nonzeroDirs n F).card = Fintype.card F ^ n - 1 := by
  unfold nonzeroDirs
  have h1 : (Finset.univ.filter fun v : Fin n → F => v = 0).card = 1 := by
    rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ _), Finset.card_singleton]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → F)))
    (fun v => v = 0)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, h1] at htot
  change 1 + (Finset.univ.filter fun v : Fin n → F => v ≠ 0).card = Fintype.card F ^ n at htot
  omega

/-- Fraction of points `z ∈ F^n` where `f z ≠ g z`. -/
@[expose] noncomputable def pointError {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (f g : (Fin n → F) → F) : ℝ :=
  ((Finset.univ.filter fun z : Fin n → F => f z ≠ g z).card : ℝ) / (Fintype.card F ^ n : ℝ)

theorem pointError_eq_card_div {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (f g : (Fin n → F) → F) :
    pointError f g =
      ((Finset.univ.filter fun z : Fin n → F => f z ≠ g z).card : ℝ) /
        (Fintype.card F ^ n : ℝ) := rfl

/-- Fraction of line-point triples `(u, v, t)` (`v ≠ 0`) where `f (u + t • v) ≠ (G u v).eval t`. -/
@[expose] noncomputable def linePointError {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F) : ℝ :=
  (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
    ((Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) /
    ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ))

theorem linePointError_eq_sum_div {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F) :
    linePointError f G =
      (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
        ((Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) /
        ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ)) := rfl

theorem pointError_nonneg {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (f g : (Fin n → F) → F) : 0 ≤ pointError f g := by
  unfold pointError
  positivity

theorem linePointError_nonneg {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F) :
    0 ≤ linePointError f G := by
  unfold linePointError
  positivity

/-- For any fixed `t₁ ≠ t₂` in a field `F`, the map `(u, v) ↦ (u + t₁ • v, u + t₂ • v)` is a
bijection from `(Fin n → F) × (nonzeroDirs n F)` onto distinct pairs `z₁ ≠ z₂`. -/
private def linePairEquiv {n : ℕ} {F : Type*} [Field F] {t₁ t₂ : F}
    (ht : t₁ ≠ t₂) :
    ((Fin n → F) × {v : Fin n → F // v ≠ 0}) ≃
      {p : (Fin n → F) × (Fin n → F) // p.1 ≠ p.2} where
  toFun uv :=
    ⟨(uv.1 + t₁ • uv.2.1, uv.1 + t₂ • uv.2.1), by
      intro heq
      have hsub : (t₁ - t₂) • uv.2.1 = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel heq)
      exact uv.2.2 ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht))⟩
  invFun pq :=
    let v := (t₂ - t₁)⁻¹ • (pq.1.2 - pq.1.1)
    (pq.1.1 - t₁ • v, ⟨v, by
      intro hv
      have hsub : pq.1.2 - pq.1.1 = 0 :=
        (smul_eq_zero.mp hv).resolve_left (inv_ne_zero (sub_ne_zero.mpr ht.symm))
      exact pq.2 (sub_eq_zero.mp hsub).symm⟩)
  left_inv uv := by
    ext : 1
    · dsimp only
      have hv : (t₂ - t₁)⁻¹ • ((uv.1 + t₂ • uv.2.1) - (uv.1 + t₁ • uv.2.1)) = uv.2.1 := by
        have h1 : (uv.1 + t₂ • uv.2.1) - (uv.1 + t₁ • uv.2.1) = (t₂ - t₁) • uv.2.1 := by
          rw [sub_smul]; abel
        rw [h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ht.symm), one_smul]
      rw [hv]; abel
    · apply Subtype.ext
      dsimp only
      have h1 : (uv.1 + t₂ • uv.2.1) - (uv.1 + t₁ • uv.2.1) = (t₂ - t₁) • uv.2.1 := by
        rw [sub_smul]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ht.symm), one_smul]
  right_inv pq := by
    apply Subtype.ext
    ext1
    · dsimp only; abel
    · dsimp only
      have h1 : pq.1.1 - t₁ • ((t₂ - t₁)⁻¹ • (pq.1.2 - pq.1.1)) +
          t₂ • ((t₂ - t₁)⁻¹ • (pq.1.2 - pq.1.1)) =
          pq.1.1 + ((t₂ - t₁) * (t₂ - t₁)⁻¹) • (pq.1.2 - pq.1.1) := by
        rw [sub_mul, sub_smul, smul_smul, smul_smul]; abel
      rw [h1, mul_inv_cancel₀ (sub_ne_zero.mpr ht.symm), one_smul]; abel

/-- First-moment identity for line-point counts of a subset `S ⊆ F^n`. -/
theorem sum_line_hits {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset (Fin n → F)) :
    (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
      (Finset.univ.filter fun t : F => u + t • v ∈ S).card) =
    Fintype.card F * (nonzeroDirs n F).card * S.card := by
  have h1 : ∀ v ∈ nonzeroDirs n F,
      (∑ u : Fin n → F, (Finset.univ.filter fun t : F => u + t • v ∈ S).card) =
      Fintype.card F * S.card := by
    intro v _
    calc ∑ u : Fin n → F, (Finset.univ.filter fun t : F => u + t • v ∈ S).card
        = ∑ u : Fin n → F, ∑ t : F, if u + t • v ∈ S then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ t : F, ∑ u : Fin n → F, if u + t • v ∈ S then 1 else 0 := Finset.sum_comm
      _ = ∑ _t : F, S.card := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have hbij :
                (∑ u : Fin n → F, if u + t • v ∈ S then 1 else 0) =
                ∑ z : Fin n → F, if z ∈ S then 1 else 0 :=
              Fintype.sum_equiv (Equiv.addRight (t • v))
                (fun u => if u + t • v ∈ S then 1 else 0)
                (fun z => if z ∈ S then 1 else 0) (fun _ => rfl)
            rw [hbij, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = Fintype.card F * S.card := by simp
  rw [Finset.sum_comm]
  calc ∑ v ∈ nonzeroDirs n F, ∑ u : Fin n → F,
        (Finset.univ.filter fun t : F => u + t • v ∈ S).card
      = ∑ _v ∈ nonzeroDirs n F, Fintype.card F * S.card := Finset.sum_congr rfl h1
    _ = Fintype.card F * (nonzeroDirs n F).card * S.card := by
        rw [Finset.sum_const, smul_eq_mul]; ring

/-- Second-moment (off-diagonal) identity for line-point counts of a subset `S ⊆ F^n`. -/
theorem sum_line_hits_pairs {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset (Fin n → F)) :
    (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
      (Finset.univ.filter fun t : F => u + t • v ∈ S).card *
        ((Finset.univ.filter fun t : F => u + t • v ∈ S).card - 1)) =
    Fintype.card F * (Fintype.card F - 1) * (S.card * (S.card - 1)) := by
  have hdiag (A : Finset F) :
      A.card * (A.card - 1) =
        ∑ t₁ : F, ∑ t₂ : F, if t₁ ≠ t₂ ∧ t₁ ∈ A ∧ t₂ ∈ A then 1 else 0 := by
    have h1 : (∑ t₁ ∈ A, ∑ _t₂ ∈ A.erase t₁, (1 : ℕ)) = A.card * (A.card - 1) := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      have : ∀ t₁ ∈ A, (A.erase t₁).card = A.card - 1 := fun t₁ ht₁ => Finset.card_erase_of_mem ht₁
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    rw [← h1]
    have h2 : ∀ t₁ : F,
        (∑ t₂ : F, if t₁ ≠ t₂ ∧ t₁ ∈ A ∧ t₂ ∈ A then 1 else 0) =
        if t₁ ∈ A then (∑ _t₂ ∈ A.erase t₁, (1 : ℕ)) else 0 := by
      intro t₁
      by_cases ht₁ : t₁ ∈ A
      · simp only [ht₁, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext t₂
        simp [Finset.mem_erase, ne_comm]
      · simp [ht₁]
    simp_rw [h2, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hterm (u v : Fin n → F) :
      (Finset.univ.filter fun t : F => u + t • v ∈ S).card *
        ((Finset.univ.filter fun t : F => u + t • v ∈ S).card - 1) =
      ∑ t₁ : F, ∑ t₂ : F,
        if t₁ ≠ t₂ ∧ u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then 1 else 0 := by
    rw [hdiag]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hterm]
  have hswap :
      (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, ∑ t₁ : F, ∑ t₂ : F,
        if t₁ ≠ t₂ ∧ u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then 1 else 0) =
      ∑ t₁ : F, ∑ t₂ : F,
        if t₁ ≠ t₂ then
          ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
            if u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then 1 else 0
        else 0 := by
    calc _ = ∑ u : Fin n → F, ∑ t₁ : F, ∑ t₂ : F, ∑ v ∈ nonzeroDirs n F,
              if t₁ ≠ t₂ ∧ u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t₁ : F, ∑ u : Fin n → F, ∑ t₂ : F, ∑ v ∈ nonzeroDirs n F,
            if t₁ ≠ t₂ ∧ u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then 1 else 0 := Finset.sum_comm
      _ = ∑ t₁ : F, ∑ t₂ : F, ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
            if t₁ ≠ t₂ ∧ u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
          by_cases ht : t₁ ≠ t₂ <;> simp [ht]
  rw [hswap]
  have hinner : ∀ t₁ t₂ : F, t₁ ≠ t₂ →
      (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
        if u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then 1 else 0) = S.card * (S.card - 1) := by
    intro t₁ t₂ ht
    have hbij :
        (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
          if u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then 1 else 0) =
        ∑ uv : (Fin n → F) × {v : Fin n → F // v ≠ 0},
          if uv.1 + t₁ • uv.2.1 ∈ S ∧ uv.1 + t₂ • uv.2.1 ∈ S then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Finset.sum_subtype (nonzeroDirs n F) (p := fun v => v ≠ 0)
        (fun v => by simp [nonzeroDirs])
        (fun v => if u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then 1 else 0)
    have hbij2 :
        (∑ uv : (Fin n → F) × {v : Fin n → F // v ≠ 0},
          if uv.1 + t₁ • uv.2.1 ∈ S ∧ uv.1 + t₂ • uv.2.1 ∈ S then 1 else 0) =
        ∑ pq : {p : (Fin n → F) × (Fin n → F) // p.1 ≠ p.2},
          if pq.1.1 ∈ S ∧ pq.1.2 ∈ S then 1 else 0 :=
      Fintype.sum_equiv (linePairEquiv ht) _ _ (fun _ => rfl)
    rw [hbij, hbij2]
    have hS :
        (∑ pq : {p : (Fin n → F) × (Fin n → F) // p.1 ≠ p.2},
          if pq.1.1 ∈ S ∧ pq.1.2 ∈ S then 1 else 0) =
        ∑ z₁ ∈ S, ∑ _z₂ ∈ S.erase z₁, (1 : ℕ) := by
      rw [← Finset.sum_subtype (p := fun p : (Fin n → F) × (Fin n → F) => p.1 ≠ p.2)
        (Finset.univ.filter fun p : (Fin n → F) × (Fin n → F) => p.1 ≠ p.2)
        (fun _ => by simp) (fun p => if p.1 ∈ S ∧ p.2 ∈ S then (1 : ℕ) else 0)]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have h3 (z₁ : Fin n → F) :
          (∑ z₂ : Fin n → F, if z₁ ≠ z₂ then if z₁ ∈ S ∧ z₂ ∈ S then 1 else 0 else 0) =
          if z₁ ∈ S then ∑ _z₂ ∈ S.erase z₁, (1 : ℕ) else 0 := by
        by_cases hz₁ : z₁ ∈ S
        · simp only [hz₁, true_and, ↓reduceIte]
          have : ∀ z₂ : Fin n → F,
              (if z₁ ≠ z₂ then if z₂ ∈ S then 1 else 0 else 0) =
              if z₂ ∈ S.erase z₁ then 1 else 0 := by
            intro z₂
            by_cases hne : z₁ ≠ z₂ <;> by_cases hz₂ : z₂ ∈ S <;>
              simp [hne, hz₂, Finset.mem_erase, ne_comm]
          simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp [hz₁]
      simp_rw [h3, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hS]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have : ∀ z₁ ∈ S, (S.erase z₁).card = S.card - 1 := fun z₁ hz₁ => Finset.card_erase_of_mem hz₁
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have hpair : (∑ t₁ : F, ∑ t₂ : F, if t₁ ≠ t₂ then (1 : ℕ) else 0) =
      Fintype.card F * (Fintype.card F - 1) := by
    have := hdiag (Finset.univ : Finset F)
    simpa only [Finset.card_univ, Finset.mem_univ, and_true] using this.symm
  calc (∑ t₁ : F, ∑ t₂ : F,
        if t₁ ≠ t₂ then
          ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
            if u + t₁ • v ∈ S ∧ u + t₂ • v ∈ S then (1 : ℕ) else 0
        else 0)
      = ∑ t₁ : F, ∑ t₂ : F, (if t₁ ≠ t₂ then (1 : ℕ) else 0) * (S.card * (S.card - 1)) := by
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
          split_ifs with ht
          · rw [one_mul, hinner t₁ t₂ ht]
          · simp
    _ = Fintype.card F * (Fintype.card F - 1) * (S.card * (S.card - 1)) := by
          rw [Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
            ← Finset.sum_mul, hpair]

/-! ### Degree-`0` Low-Degree Test (Exact for All Finite Fields) -/

/-- Exact degree-`0` (`d = 0`) low-degree test: works over every finite field `F` and every
dimension `n ≥ 1` with no lower bound on `|F|`. -/
theorem ldt_zero_degree {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (hG : ∀ u v, (G u v).natDegree ≤ 0) {δ : ℝ} (hδ : linePointError f G ≤ δ) :
    ∃ h : MvPolynomial (Fin n) F, h.totalDegree ≤ 0 ∧
      pointError f (fun z => MvPolynomial.eval z h) ≤ 4 * δ := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqn_gt1 : 1 < Fintype.card F ^ n := by
    calc 1 < 2 := by norm_num
      _ ≤ Fintype.card F := hq2
      _ = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right (by omega) hn
  have hnd_pos : (0 : ℝ) < ((nonzeroDirs n F).card : ℝ) := by
    rw [card_nonzeroDirs]; exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have hqn_pos : (0 : ℝ) < (Fintype.card F ^ n : ℝ) := by positivity
  obtain ⟨c, -, hcmax⟩ := Finset.exists_max_image (Finset.univ : Finset F)
    (fun a => (Finset.univ.filter fun z : Fin n → F => f z = a).card) Finset.univ_nonempty
  refine ⟨MvPolynomial.C c, by simp, ?_⟩
  simp only [MvPolynomial.eval_C]
  let cnt (a : F) : ℕ := (Finset.univ.filter fun z : Fin n → F => f z = a).card
  have hsum_cnt : ∑ a : F, cnt a = Fintype.card F ^ n := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n → F)))
      (t := (Finset.univ : Finset F)) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa [cnt, Fintype.card_fun, Fintype.card_fin] using this.symm
  have hsum_sq : ∑ a : F, cnt a ^ 2 ≤ cnt c * Fintype.card F ^ n := by
    calc ∑ a : F, cnt a ^ 2
        = ∑ a : F, cnt a * cnt a := by simp [sq]
      _ ≤ ∑ a : F, cnt c * cnt a :=
          Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (hcmax a (Finset.mem_univ a))
      _ = cnt c * ∑ a : F, cnt a := (Finset.mul_sum _ _ _).symm
      _ = cnt c * Fintype.card F ^ n := by rw [hsum_cnt]
  have hline_pair (u v : Fin n → F) :
      (∑ t₁ : F, ∑ t₂ : F, if t₁ ≠ t₂ ∧ f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0) ≤
      2 * Fintype.card F *
        (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card := by
    let cL : F := (G u v).coeff 0
    have hGeq : ∀ t : F, (G u v).eval t = cL := fun t => by
      rw [Polynomial.eq_C_of_natDegree_le_zero (hG u v), Polynomial.eval_C]
    have htri : ∀ t₁ t₂ : F,
        (if t₁ ≠ t₂ ∧ f (u + t₁ • v) ≠ f (u + t₂ • v) then (1 : ℕ) else 0) ≤
        (if f (u + t₁ • v) ≠ cL then 1 else 0) + (if f (u + t₂ • v) ≠ cL then 1 else 0) := by
      intro t₁ t₂
      by_cases h1 : f (u + t₁ • v) = cL <;> by_cases h2 : f (u + t₂ • v) = cL
      · simp [h1, h2]
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
    calc (∑ t₁ : F, ∑ t₂ : F,
            if t₁ ≠ t₂ ∧ f (u + t₁ • v) ≠ f (u + t₂ • v) then (1 : ℕ) else 0)
        ≤ ∑ t₁ : F, ∑ t₂ : F,
            ((if f (u + t₁ • v) ≠ cL then (1 : ℕ) else 0) +
              (if f (u + t₂ • v) ≠ cL then 1 else 0)) :=
          Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => htri t₁ t₂
      _ = 2 * Fintype.card F *
            (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card := by
          simp_rw [hGeq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Finset.mul_sum, ← Finset.card_filter]
          ring
  have hLHS :
      (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
        ∑ t₁ : F, ∑ t₂ : F, if t₁ ≠ t₂ ∧ f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0) =
      Fintype.card F * (Fintype.card F - 1) *
        (Fintype.card F ^ n * Fintype.card F ^ n - ∑ a : F, cnt a ^ 2) := by
    have hdiff_pairs :
        (∑ p : {p : (Fin n → F) × (Fin n → F) // p.1 ≠ p.2},
          if f p.1.1 ≠ f p.1.2 then (1 : ℕ) else 0) =
        Fintype.card F ^ n * Fintype.card F ^ n - ∑ a : F, cnt a ^ 2 := by
      have htot_eq :
          (∑ z₁ : Fin n → F, ∑ z₂ : Fin n → F, if f z₁ = f z₂ then (1 : ℕ) else 0) =
          ∑ a : F, cnt a ^ 2 := by
        have hpart : ∀ z₁ : Fin n → F,
            (∑ z₂ : Fin n → F, if f z₁ = f z₂ then (1 : ℕ) else 0) = cnt (f z₁) := fun z₁ => by
          simp only [cnt, Finset.card_filter, eq_comm]
        simp_rw [hpart]
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        calc ∑ z₁ ∈ Finset.univ.filter (fun z => f z = a), cnt (f z₁)
            = ∑ _z₁ ∈ Finset.univ.filter (fun z => f z = a), cnt a :=
              Finset.sum_congr rfl fun z₁ hz₁ => by rw [(Finset.mem_filter.mp hz₁).2]
          _ = cnt a ^ 2 := by simp [cnt, sq]
      have htot_ne :
          (∑ z₁ : Fin n → F, ∑ z₂ : Fin n → F, if f z₁ ≠ f z₂ then (1 : ℕ) else 0) +
          (∑ z₁ : Fin n → F, ∑ z₂ : Fin n → F, if f z₁ = f z₂ then (1 : ℕ) else 0) =
          Fintype.card F ^ n * Fintype.card F ^ n := by
        simp_rw [← Finset.sum_add_distrib]
        have : ∀ z₁ z₂ : Fin n → F,
            (if f z₁ ≠ f z₂ then (1 : ℕ) else 0) + (if f z₁ = f z₂ then 1 else 0) = 1 := by
          intro z₁ z₂; by_cases h : f z₁ = f z₂ <;> simp [h]
        simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          smul_eq_mul, mul_one]
      have hsub_eq :
          (∑ p : {p : (Fin n → F) × (Fin n → F) // p.1 ≠ p.2},
            if f p.1.1 ≠ f p.1.2 then (1 : ℕ) else 0) =
          ∑ z₁ : Fin n → F, ∑ z₂ : Fin n → F, if f z₁ ≠ f z₂ then 1 else 0 := by
        rw [← Finset.sum_subtype (p := fun p : (Fin n → F) × (Fin n → F) => p.1 ≠ p.2)
          (Finset.univ.filter fun p : (Fin n → F) × (Fin n → F) => p.1 ≠ p.2)
          (fun _ => by simp) (fun p => if f p.1 ≠ f p.2 then (1 : ℕ) else 0),
          Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
        by_cases hz : z₁ = z₂
        · subst hz; simp
        · simp [hz]
      rw [hsub_eq]; omega
    have hswap :
        (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
          ∑ t₁ : F, ∑ t₂ : F, if t₁ ≠ t₂ ∧ f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0) =
        ∑ t₁ : F, ∑ t₂ : F,
          if t₁ ≠ t₂ then
            ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
              if f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0
          else 0 := by
      calc _ = ∑ u : Fin n → F, ∑ t₁ : F, ∑ t₂ : F, ∑ v ∈ nonzeroDirs n F,
                if t₁ ≠ t₂ ∧ f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t₁ : F, ∑ u : Fin n → F, ∑ t₂ : F, ∑ v ∈ nonzeroDirs n F,
              if t₁ ≠ t₂ ∧ f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0 := Finset.sum_comm
        _ = ∑ t₁ : F, ∑ t₂ : F, ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
              if t₁ ≠ t₂ ∧ f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
            by_cases ht : t₁ ≠ t₂ <;> simp [ht]
    rw [hswap]
    have hinner : ∀ t₁ t₂ : F, t₁ ≠ t₂ →
        (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
          if f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0) =
        Fintype.card F ^ n * Fintype.card F ^ n - ∑ a : F, cnt a ^ 2 := by
      intro t₁ t₂ ht
      rw [← hdiff_pairs]
      have hbij :
          (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
            if f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0) =
          ∑ uv : (Fin n → F) × {v : Fin n → F // v ≠ 0},
            if f (uv.1 + t₁ • uv.2.1) ≠ f (uv.1 + t₂ • uv.2.1) then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        exact Finset.sum_subtype (nonzeroDirs n F) (p := fun v => v ≠ 0)
          (fun v => by simp [nonzeroDirs])
          (fun v => if f (u + t₁ • v) ≠ f (u + t₂ • v) then 1 else 0)
      rw [hbij]
      exact Fintype.sum_equiv (linePairEquiv ht) _ _ (fun _ => rfl)
    have hpair : (∑ t₁ : F, ∑ t₂ : F, if t₁ ≠ t₂ then (1 : ℕ) else 0) =
        Fintype.card F * (Fintype.card F - 1) := by
      have h1 : ∀ t₁ : F, (∑ t₂ : F, if t₁ ≠ t₂ then (1 : ℕ) else 0) = Fintype.card F - 1 := by
        intro t₁
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun t₂ : F => t₁ ≠ t₂) = Finset.univ.erase t₁ := by
          ext t₂; simp [Finset.mem_erase, ne_comm]
        rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    calc (∑ t₁ : F, ∑ t₂ : F,
          if t₁ ≠ t₂ then
            ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
              if f (u + t₁ • v) ≠ f (u + t₂ • v) then (1 : ℕ) else 0
          else 0)
        = ∑ t₁ : F, ∑ t₂ : F,
            (if t₁ ≠ t₂ then (1 : ℕ) else 0) *
              (Fintype.card F ^ n * Fintype.card F ^ n - ∑ a : F, cnt a ^ 2) := by
            refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
            split_ifs with ht
            · rw [one_mul, hinner t₁ t₂ ht]
            · simp
      _ = _ := by
            rw [Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
              ← Finset.sum_mul, hpair]
  have hineq_nat :
      Fintype.card F * (Fintype.card F - 1) *
        (Fintype.card F ^ n * Fintype.card F ^ n - ∑ a : F, cnt a ^ 2) ≤
      2 * Fintype.card F *
        ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
          (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card := by
    rw [← hLHS, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hline_pair u v
  have hne_cnt :
      (Finset.univ.filter fun z : Fin n → F => f z ≠ c).card + cnt c = Fintype.card F ^ n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → F)))
      (fun z => f z = c)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
    change cnt c + (Finset.univ.filter fun z : Fin n → F => f z ≠ c).card = Fintype.card F ^ n
      at this
    omega
  have hlb :
      (Finset.univ.filter fun z : Fin n → F => f z ≠ c).card * Fintype.card F ^ n ≤
      Fintype.card F ^ n * Fintype.card F ^ n - ∑ a : F, cnt a ^ 2 := by
    have h1 : (Finset.univ.filter fun z : Fin n → F => f z ≠ c).card * Fintype.card F ^ n +
        cnt c * Fintype.card F ^ n = Fintype.card F ^ n * Fintype.card F ^ n := by
      rw [← add_mul, hne_cnt]
    omega
  have hineq_real :
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) *
        (((Finset.univ.filter fun z : Fin n → F => f z ≠ c).card : ℝ) * (Fintype.card F ^ n : ℝ)) ≤
      2 * (Fintype.card F : ℝ) *
        (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
          ((Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) := by
    have hnat := (Nat.mul_le_mul_left _ hlb).trans hineq_nat
    have hcast :
        ((Fintype.card F * (Fintype.card F - 1) *
          ((Finset.univ.filter fun z : Fin n → F => f z ≠ c).card * Fintype.card F ^ n) : ℕ) : ℝ) ≤
        ((2 * Fintype.card F *
          ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
            (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    have hsub1 : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, hsub1] using hcast
  have hsum_eq :
      (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
        ((Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) =
      linePointError f G *
        ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ)) := by
    unfold linePointError
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [hsum_eq] at hineq_real
  have hnd_le : ((nonzeroDirs n F).card : ℝ) ≤ (Fintype.card F ^ n : ℝ) := by
    rw [card_nonzeroDirs]; exact_mod_cast Nat.sub_le _ _
  have hq_sub : (1 : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    linarith
  have hq_div : (Fintype.card F : ℝ) ≤ 2 * ((Fintype.card F : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    linarith
  unfold pointError
  rw [div_le_iff₀ hqn_pos]
  have h1 :
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) *
        (((Finset.univ.filter fun z : Fin n → F => f z ≠ c).card : ℝ) * (Fintype.card F ^ n : ℝ)) ≤
      4 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) *
        (δ * (Fintype.card F ^ n : ℝ) * (Fintype.card F ^ n : ℝ)) := by
    calc _ ≤ 2 * (Fintype.card F : ℝ) *
              (linePointError f G *
                ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ))) :=
            hineq_real
      _ ≤ 2 * (Fintype.card F : ℝ) *
              (δ * ((Fintype.card F ^ n : ℝ) * (Fintype.card F ^ n : ℝ) * (Fintype.card F : ℝ)))
                := by
            have hδ0 : 0 ≤ δ := (linePointError_nonneg f G).trans hδ
            gcongr
      _ ≤ 2 * (Fintype.card F : ℝ) *
              (δ * ((Fintype.card F ^ n : ℝ) * (Fintype.card F ^ n : ℝ) *
                (2 * ((Fintype.card F : ℝ) - 1)))) := by
            have hδ0 : 0 ≤ δ := (linePointError_nonneg f G).trans hδ
            gcongr
      _ = 4 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) *
            (δ * (Fintype.card F ^ n : ℝ) * (Fintype.card F ^ n : ℝ)) := by ring
  have hfac_pos :
      0 < (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) * (Fintype.card F ^ n : ℝ) := by
    positivity
  nlinarith

/-! ### Chebyshev Bootstrap for Any Dimension `n ≥ 1` -/

/-- **Chebyshev bootstrap**: if `h : MvPolynomial (Fin n) F` has total degree `≤ d`, agrees with
`f` on at least `55%` of `F^n` (`pointError f h ≤ 9 / 20`), `100 * d ≤ |F|`, and
`25000 < |F|`, then `pointError f h ≤ (21 / 20) * linePointError f G`. -/
theorem chebyshev_bootstrap_error {n d : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (hG : ∀ u v, (G u v).natDegree ≤ d)
    (h : MvPolynomial (Fin n) F) (hh : h.totalDegree ≤ d)
    (hcoarse : pointError f (fun z => MvPolynomial.eval z h) ≤ 9 / 20)
    (hdq : 100 * d ≤ Fintype.card F) (hq : 25000 < Fintype.card F) :
    pointError f (fun z => MvPolynomial.eval z h) ≤ (21 / 20 : ℝ) * linePointError f G := by
  let S : Finset (Fin n → F) := Finset.univ.filter fun z => f z ≠ MvPolynomial.eval z h
  let γ : ℝ := pointError f (fun z => MvPolynomial.eval z h)
  let q : ℝ := (Fintype.card F : ℝ)
  let qn : ℝ := (Fintype.card F ^ n : ℝ)
  let nd : ℝ := ((nonzeroDirs n F).card : ℝ)
  have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast (by omega : 0 < Fintype.card F)
  have hqn_gt1 : 1 < Fintype.card F ^ n := by
    calc 1 < 25000 := by norm_num
      _ < Fintype.card F := hq
      _ = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right (by omega) hn
  have hnd_pos : 0 < nd := by
    dsimp only [nd]; rw [card_nonzeroDirs]; exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hqn_pos : 0 < qn := by positivity
  have hγ_eq : γ = (S.card : ℝ) / qn := rfl
  have hγ_nn : 0 ≤ γ := pointError_nonneg _ _
  let X (u v : Fin n → F) : ℕ := (Finset.univ.filter fun t : F => u + t • v ∈ S).card
  let Y (u v : Fin n → F) : ℕ :=
    (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card
  have hline_dom (u v : Fin n → F) (hX : (X u v : ℝ) ≤ (48 / 100 : ℝ) * q) :
      X u v ≤ Y u v := by
    let pH : Polynomial F := h.restrictAffineLine u v
    by_cases heq : G u v = pH
    · apply le_of_eq
      dsimp only [X, Y]
      congr 1; ext t; simp [S, heq, pH, MvPolynomial.eval_restrictAffineLine]
    · have hdiff_ne : G u v - pH ≠ 0 := sub_ne_zero.mpr heq
      have hdiff_deg : (G u v - pH).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le (hG u v) ((MvPolynomial.natDegree_restrictAffineLine_le h u v).trans hh))
      have hagree_le :
          (Finset.univ.filter fun t : F => (G u v).eval t = pH.eval t).card ≤ d := by
        refine (Polynomial.card_le_degree_of_subset_roots (p := G u v - pH) ?_).trans hdiff_deg
        intro t ht
        rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
        exact (Finset.mem_filter.mp ht).2
      have hcov :
          Fintype.card F ≤ Y u v + X u v +
            (Finset.univ.filter fun t : F => (G u v).eval t = pH.eval t).card := by
        have hsub :
            (Finset.univ : Finset F) ⊆
              (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t) ∪
              (Finset.univ.filter fun t : F => u + t • v ∈ S) ∪
              (Finset.univ.filter fun t : F => (G u v).eval t = pH.eval t) := by
          intro t _
          by_cases h1 : (G u v).eval t = pH.eval t
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · by_cases h2 : f (u + t • v) = MvPolynomial.eval (u + t • v) h
            · refine Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
              rw [h2, ← MvPolynomial.eval_restrictAffineLine h u v t]
              exact Ne.symm h1
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩))
        calc Fintype.card F = (Finset.univ : Finset F).card := Finset.card_univ.symm
          _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := (Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hdq_real : 100 * (d : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hdq
      have hcov_real : q ≤ (Y u v : ℝ) + (X u v : ℝ) + (d : ℝ) := by
        have : Fintype.card F ≤ Y u v + X u v + d := hcov.trans (Nat.add_le_add_left hagree_le _)
        dsimp only [q]; exact_mod_cast this
      exact_mod_cast (by linarith : (X u v : ℝ) ≤ (Y u v : ℝ))
  have hpointwise (u v : Fin n → F) :
      (X u v : ℝ) ≤ (Y u v : ℝ) + (10000 / 9 : ℝ) * q * ((X u v : ℝ) / q - γ) ^ 2 := by
    by_cases hX : (X u v : ℝ) ≤ (48 / 100 : ℝ) * q
    · have h1 : (X u v : ℝ) ≤ (Y u v : ℝ) := by exact_mod_cast hline_dom u v hX
      have h2 : 0 ≤ (10000 / 9 : ℝ) * q * ((X u v : ℝ) / q - γ) ^ 2 := by positivity
      linarith
    · push Not at hX
      have hgap : (3 / 100 : ℝ) ≤ (X u v : ℝ) / q - γ := by
        have h1 : (48 / 100 : ℝ) < (X u v : ℝ) / q := (lt_div_iff₀ hq_pos).mpr hX
        linarith
      have hsq : (9 / 10000 : ℝ) ≤ ((X u v : ℝ) / q - γ) ^ 2 := by nlinarith
      have hXle : (X u v : ℝ) ≤ q := by
        dsimp only [q, X]
        exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset F) _).trans_eq Finset.card_univ
      have hYnn : (0 : ℝ) ≤ (Y u v : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hsum_X : (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, (X u v : ℝ)) = q * nd * (S.card : ℝ) := by
    dsimp only [X, q, nd]; exact_mod_cast sum_line_hits S
  have hsum_Xsq :
      (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, (X u v : ℝ) ^ 2) =
      q * nd * (S.card : ℝ) + q * (q - 1) * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    have hnat :
        (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, (X u v * (X u v - 1) + X u v)) =
        Fintype.card F * (Fintype.card F - 1) * (S.card * (S.card - 1)) +
          Fintype.card F * (nonzeroDirs n F).card * S.card := by
      simp_rw [Finset.sum_add_distrib]
      rw [sum_line_hits_pairs S, sum_line_hits S]
    have hsq_eq : ∀ u v : Fin n → F, X u v * (X u v - 1) + X u v = X u v ^ 2 := fun u v => by
      cases h : X u v with
      | zero => simp
      | succ k => simp [sq]; ring
    simp_rw [hsq_eq] at hnat
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    have hq1 : ((Fintype.card F - 1 : ℕ) : ℝ) = q - 1 := by
      dsimp only [q]; rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    by_cases hS0 : S.card = 0
    · simp only [hS0, Nat.cast_zero, mul_zero, add_zero, zero_mul] at hcast ⊢
      simpa [q, nd] using hcast
    · have hS1 : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, hq1, hS1] at hcast
      dsimp only [q, nd]
      linarith
  have hvar :
      (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, ((X u v : ℝ) / q - γ) ^ 2) ≤
      qn * nd * (γ / q) := by
    have hexp :
        (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, ((X u v : ℝ) / q - γ) ^ 2) =
        (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, (X u v : ℝ) ^ 2) / q ^ 2 -
          2 * γ * ((∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, (X u v : ℝ)) / q) +
          qn * nd * γ ^ 2 := by
      have hterm (u v : Fin n → F) :
          ((X u v : ℝ) / q - γ) ^ 2 =
          (X u v : ℝ) ^ 2 / q ^ 2 - 2 * γ * ((X u v : ℝ) / q) + γ ^ 2 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [qn, nd]
      push_cast
      ring
    rw [hexp, hsum_Xsq, hsum_X]
    have hS_eq : (S.card : ℝ) = γ * qn := by rw [hγ_eq, div_mul_cancel₀ _ hqn_pos.ne']
    have hnd_eq : nd = qn - 1 := by
      dsimp only [nd, qn]
      rw [card_nonzeroDirs, Nat.cast_sub (le_of_lt hqn_gt1), Nat.cast_pow, Nat.cast_one]
    rw [hS_eq]
    have hkey :
        ((q * nd * (γ * qn) + q * (q - 1) * (γ * qn * (γ * qn - 1))) / q ^ 2 -
          2 * γ * (q * nd * (γ * qn) / q) + qn * nd * γ ^ 2) * q ^ 2 ≤
        (qn * nd * (γ / q)) * q ^ 2 := by
      have h1 :
          ((q * nd * (γ * qn) + q * (q - 1) * (γ * qn * (γ * qn - 1))) / q ^ 2 -
            2 * γ * (q * nd * (γ * qn) / q) + qn * nd * γ ^ 2) * q ^ 2 =
          q * nd * (γ * qn) + q * (q - 1) * (γ * qn * (γ * qn - 1)) -
            q ^ 2 * qn * nd * γ ^ 2 := by
        field_simp [hq_pos.ne']; ring
      have h2 : (qn * nd * (γ / q)) * q ^ 2 = q * nd * (γ * qn) := by field_simp [hq_pos.ne']
      rw [h1, h2, hnd_eq]
      have hid :
          q * (q - 1) * (γ * qn * (γ * qn - 1)) - q ^ 2 * qn * (qn - 1) * γ ^ 2 =
          -(q * γ * qn * (q - 1) * (1 - γ) + q * γ ^ 2 * qn * (qn - 1)) := by ring
      have hnonneg : 0 ≤ q * γ * qn * (q - 1) * (1 - γ) + q * γ ^ 2 * qn * (qn - 1) := by
        have hq1' : 0 ≤ q - 1 := by
          have : (25000 : ℝ) < q := by dsimp only [q]; exact_mod_cast hq
          linarith
        have h1γ : 0 ≤ 1 - γ := by linarith
        have hqn1 : 0 ≤ qn - 1 := by
          have : (1 : ℝ) < qn := by dsimp only [qn]; exact_mod_cast hqn_gt1
          linarith
        positivity
      linarith
    exact le_of_mul_le_mul_right hkey (by positivity : 0 < q ^ 2)
  have hsum_all :
      q * nd * (S.card : ℝ) ≤
      (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, (Y u v : ℝ)) +
        (10000 / 9 : ℝ) * q * (qn * nd * (γ / q)) := by
    calc q * nd * (S.card : ℝ)
        = ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, (X u v : ℝ) := hsum_X.symm
      _ ≤ ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
            ((Y u v : ℝ) + (10000 / 9 : ℝ) * q * ((X u v : ℝ) / q - γ) ^ 2) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpointwise u v
      _ = (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, (Y u v : ℝ)) +
            (10000 / 9 : ℝ) * q *
              (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, ((X u v : ℝ) / q - γ) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hY_eq :
      (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F, (Y u v : ℝ)) =
      linePointError f G * (qn * nd * q) := by
    unfold linePointError; dsimp only [Y, qn, nd, q]; rw [div_mul_cancel₀ _ (by positivity)]
  rw [hY_eq] at hsum_all
  have hS_eq : (S.card : ℝ) = γ * qn := by rw [hγ_eq, div_mul_cancel₀ _ hqn_pos.ne']
  rw [hS_eq] at hsum_all
  have hcancel : (10000 / 9 : ℝ) * q * (qn * nd * (γ / q)) =
      (10000 / 9 : ℝ) * (qn * nd * q) * (γ / q) := by ring
  have hmain : (qn * nd * q) * γ ≤
      (qn * nd * q) * (linePointError f G + (10000 / 9 : ℝ) * (γ / q)) := by linarith
  have hdiv : γ ≤ linePointError f G + (10000 / 9 : ℝ) * (γ / q) :=
    le_of_mul_le_mul_left hmain (mul_pos (mul_pos hqn_pos hnd_pos) hq_pos)
  have hq_big : (25000 : ℝ) < q := by dsimp only [q]; exact_mod_cast hq
  have hfrac : (10000 / 9 : ℝ) * (γ / q) ≤ (1 / 21 : ℝ) * γ := by
    rw [mul_div_assoc', div_le_iff₀ hq_pos]; nlinarith
  linarith

/-! ### Total-Degree Reduction via `homogeneousComponent` and Schwartz–Zippel -/

private theorem coeff_mul_of_natDegree_le_aux {R : Type*} [CommRing R]
    {p q : Polynomial R} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m, n) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases him : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt him), zero_mul]
    · have hjn : n < j := by
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hjn), mul_zero]
  · intro hnot
    simp at hnot

/-- The coefficient of `X^k` in `P.restrictAffineLine u v` when `P.totalDegree ≤ k` equals
`MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P)`. -/
theorem coeff_restrictAffineLine_top {n k : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (hP : P.totalDegree ≤ k) (u v : Fin n → F) :
    (P.restrictAffineLine u v).coeff k =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) := by
  classical
  rw [MvPolynomial.restrictAffineLine, MvPolynomial.as_sum P, map_sum, Polynomial.finsetSum_coeff,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_le : s.sum (fun _ e => e) ≤ k := by
    have : s.sum (fun _ e => e) ≤ P.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hs
    exact this.trans hP
  rw [MvPolynomial.homogeneousComponent_apply, MvPolynomial.affineLineHom,
    MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  simp_rw [mul_comm (Polynomial.C (v _)) Polynomial.X]
  have hlin (i : Fin n) :
      (Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp)
        (Polynomial.natDegree_mul_le.trans
          (by simpa [Polynomial.natDegree_C] using Polynomial.natDegree_X_le (R := F))))
  have hmon_lhs :
      (Polynomial.C (P.coeff s) *
        s.prod fun i e => (Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)) ^ e).coeff k =
      if s.sum (fun _ e => e) = k then
        P.coeff s * s.prod fun i e => v i ^ e
      else 0 := by
    have hdeg : (s.prod fun i e =>
        (Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)) ^ e).natDegree ≤
        s.sum (fun _ e => e) := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      rw [Finsupp.sum]
      refine Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans ?_
      simpa using Nat.mul_le_mul_left (s i) (hlin i)
    split_ifs with hsk
    · rw [Polynomial.coeff_C_mul]
      congr 1
      rw [← hsk]
      have hprod_coeff : ∀ (t : Finset (Fin n)) (e : Fin n → ℕ),
          (∏ i ∈ t, (Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)) ^ e i).coeff
            (∑ i ∈ t, e i) = ∏ i ∈ t, v i ^ e i := by
        intro t e
        induction t using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons]
          have h1 : ((Polynomial.C (u a) + Polynomial.X * Polynomial.C (v a)) ^ e a).natDegree ≤
            e a :=
            Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (e a) (hlin a))
          have h2 : (∏ i ∈ t, (Polynomial.C (u i) +
            Polynomial.X * Polynomial.C (v i)) ^ e i).natDegree ≤
              ∑ i ∈ t, e i :=
            (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ =>
              Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (e i) (hlin i)))
          rw [coeff_mul_of_natDegree_le_aux h1 h2, ih]
          congr 1
          have hpow_c : ∀ m : ℕ,
              ((Polynomial.C (u a) + Polynomial.X * Polynomial.C (v a)) ^ m).coeff m = v a ^ m := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ, pow_succ]
              have hm1 : ((Polynomial.C (u a) + Polynomial.X * Polynomial.C (v a)) ^ m).natDegree ≤
                m :=
                Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left m (hlin a))
              rw [coeff_mul_of_natDegree_le_aux hm1 (hlin a), ihm]
              simp [Polynomial.coeff_C]
          exact hpow_c (e a)
      exact hprod_coeff s.support s
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [hmon_lhs]
  have hcs_ne : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hsup : (MvPolynomial.monomial s (P.coeff s)).support = {s} := by
    rw [MvPolynomial.support_monomial, ite_eq_right hcs_ne]
  rw [hsup]
  have hdeg_s : s.degree = s.sum (fun _ e => e) := rfl
  split_ifs with hsk
  · rw [Finset.filter_singleton, ite_eq_left (by rw [hdeg_s, hsk]), Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl, MvPolynomial.eval_monomial]
  · rw [Finset.filter_singleton, ite_eq_right (by rw [hdeg_s]; exact hsk), Finset.sum_empty,
      map_zero]

/-- If `P : MvPolynomial (Fin n) F` has `P.totalDegree ≤ 2 * d`, `40 * d < |F|`, and
`pointError f P + linePointError f G ≤ 1 / 2` (with `deg (G u v) ≤ d`), then `P.totalDegree ≤ d`. -/
theorem totalDegree_le_of_close_to_line_table {n d : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin n → F) → F) (G : (Fin n → F) → (Fin n → F) → Polynomial F)
    (hG : ∀ u v, (G u v).natDegree ≤ d)
    (P : MvPolynomial (Fin n) F) (hP2d : P.totalDegree ≤ 2 * d)
    (hclose : pointError f (fun z => MvPolynomial.eval z P) + linePointError f G ≤ 1 / 2)
    (hdq : 40 * d < Fintype.card F) :
    P.totalDegree ≤ d := by
  by_contra hgt
  push Not at hgt
  set k := P.totalDegree
  have hk_pos : 0 < k := by omega
  have hcomp_ne : MvPolynomial.homogeneousComponent k P ≠ 0 := by
    intro h0
    have hlt : P.totalDegree < k := by
      by_cases hP0 : P = 0
      · subst hP0; rw [MvPolynomial.totalDegree_zero]; exact hk_pos
      · rw [MvPolynomial.totalDegree]
        rw [Finset.sup_lt_iff hk_pos]
        intro s hs
        have hle : s.sum (fun _ e => e) ≤ k :=
          Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ e => e) hs
        rcases hle.eq_or_lt with hEq | hLt
        · have hcoeff :
              (MvPolynomial.homogeneousComponent k P).coeff s = P.coeff s := by
            rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (show s.degree = k from hEq)]
          rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
          exact absurd hcoeff.symm (MvPolynomial.mem_support_iff.mp hs)
        · exact hLt
    omega
  have hcomp_deg : (MvPolynomial.homogeneousComponent k P).totalDegree ≤ k := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs => ?_
    have hne := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_homogeneousComponent] at hne
    split_ifs at hne with hsk
    · exact le_of_eq hsk
    · exact absurd rfl hne
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hcomp_ne hcomp_deg
  let goodDirs : Finset (Fin n → F) :=
    (nonzeroDirs n F).filter fun v => MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) ≠
      0
  have hgood_card : (Fintype.card F ^ n - 1) * Fintype.card F - k * Fintype.card F ^ n ≤
      goodDirs.card * Fintype.card F := by
    have hbad_le :
        ((nonzeroDirs n F).filter fun v =>
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) = 0).card *
          Fintype.card F ≤ k * Fintype.card F ^ n :=
      (Nat.mul_le_mul_right _ (Finset.card_le_card fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)).trans hsz
    have hsplit := Finset.card_filter_add_card_filter_not (s := nonzeroDirs n F)
      (fun v => MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) = 0)
    rw [card_nonzeroDirs] at hsplit
    change ((nonzeroDirs n F).filter fun v =>
        MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) = 0).card +
      goodDirs.card = Fintype.card F ^ n - 1 at hsplit
    have := congrArg (· * Fintype.card F) hsplit
    rw [add_mul] at this
    omega
  have hgood_line (u v : Fin n → F) (hv : v ∈ goodDirs) :
      Fintype.card F - k ≤
        (Finset.univ.filter fun t : F =>
          MvPolynomial.eval (u + t • v) P ≠ (G u v).eval t).card := by
    have hv_ne : MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) ≠ 0 :=
      (Finset.mem_filter.mp hv).2
    have hdiff_ne : P.restrictAffineLine u v - G u v ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial F => p.coeff k) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_zero, coeff_restrictAffineLine_top P le_rfl u v,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG u v) hgt), sub_zero] at hc
      exact hv_ne hc
    have hdiff_deg : (P.restrictAffineLine u v - G u v).natDegree ≤ k :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (MvPolynomial.natDegree_restrictAffineLine_le P u v) ((hG u v).trans hgt.le))
    have hroots :
        (Finset.univ.filter fun t : F =>
          MvPolynomial.eval (u + t • v) P = (G u v).eval t).card ≤ k := by
      refine (Polynomial.card_le_degree_of_subset_roots
        (p := P.restrictAffineLine u v - G u v) ?_).trans hdiff_deg
      intro t ht
      rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero,
        MvPolynomial.eval_restrictAffineLine]
      exact (Finset.mem_filter.mp ht).2
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (fun t => MvPolynomial.eval (u + t • v) P = (G u v).eval t)
    rw [Finset.card_univ] at htot
    change (Finset.univ.filter fun t : F =>
        MvPolynomial.eval (u + t • v) P = (G u v).eval t).card +
      (Finset.univ.filter fun t : F =>
        MvPolynomial.eval (u + t • v) P ≠ (G u v).eval t).card = Fintype.card F at htot
    omega
  let S : Finset (Fin n → F) := Finset.univ.filter fun z => f z ≠ MvPolynomial.eval z P
  have htri_sum :
      Fintype.card F ^ n * goodDirs.card * (Fintype.card F - k) ≤
      Fintype.card F * (nonzeroDirs n F).card * S.card +
        ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
          (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card := by
    rw [← sum_line_hits S, ← Finset.sum_add_distrib]
    have hsub :
        Fintype.card F ^ n * goodDirs.card * (Fintype.card F - k) ≤
        ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
          (Finset.univ.filter fun t : F =>
            MvPolynomial.eval (u + t • v) P ≠ (G u v).eval t).card := by
      calc Fintype.card F ^ n * goodDirs.card * (Fintype.card F - k)
          = ∑ _u : Fin n → F, ∑ _v ∈ goodDirs, (Fintype.card F - k) := by
            simp [Finset.sum_const, Fintype.card_fin, mul_assoc]
        _ ≤ ∑ u : Fin n → F, ∑ v ∈ goodDirs,
              (Finset.univ.filter fun t : F =>
                MvPolynomial.eval (u + t • v) P ≠ (G u v).eval t).card :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => hgood_line u v hv
        _ ≤ ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
              (Finset.univ.filter fun t : F =>
                MvPolynomial.eval (u + t • v) P ≠ (G u v).eval t).card :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine hsub.trans (Finset.sum_le_sum fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    calc (Finset.univ.filter fun t : F =>
            MvPolynomial.eval (u + t • v) P ≠ (G u v).eval t).card
        ≤ ((Finset.univ.filter fun t : F => u + t • v ∈ S) ∪
            (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t)).card := by
          refine Finset.card_le_card fun t ht => ?_
          have hne := (Finset.mem_filter.mp ht).2
          by_cases hfe : f (u + t • v) = MvPolynomial.eval (u + t • v) P
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfe ▸ hne⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfe⟩⟩)
      _ ≤ _ := Finset.card_union_le _ _
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have hqn_gt1 : 1 < Fintype.card F ^ n := by
    calc 1 < 40 * d := by omega
      _ < Fintype.card F := hdq
      _ = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right (by omega) hn
  have hnd_pos : (0 : ℝ) < ((nonzeroDirs n F).card : ℝ) := by
    rw [card_nonzeroDirs]; exact_mod_cast Nat.sub_pos_of_lt hqn_gt1
  have hqn_pos : (0 : ℝ) < (Fintype.card F ^ n : ℝ) := by positivity
  have htri_real :
      (Fintype.card F ^ n : ℝ) * (goodDirs.card : ℝ) * ((Fintype.card F : ℝ) - (k : ℝ)) ≤
      (pointError f (fun z => MvPolynomial.eval z P) + linePointError f G) *
        ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ)) := by
    have hcast :
        ((Fintype.card F ^ n * goodDirs.card * (Fintype.card F - k) : ℕ) : ℝ) ≤
        ((Fintype.card F * (nonzeroDirs n F).card * S.card +
          ∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
            (Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr htri_sum
    have hqk : ((Fintype.card F - k : ℕ) : ℝ) = (Fintype.card F : ℝ) - (k : ℝ) :=
      Nat.cast_sub (by omega : k ≤ Fintype.card F)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sum, hqk] at hcast
    have hpe :
        (S.card : ℝ) =
          pointError f (fun z => MvPolynomial.eval z P) * (Fintype.card F ^ n : ℝ) := by
      unfold pointError; rw [div_mul_cancel₀ _ hqn_pos.ne']
    have hle :
        (∑ u : Fin n → F, ∑ v ∈ nonzeroDirs n F,
          ((Finset.univ.filter fun t : F => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) =
        linePointError f G *
          ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ)) := by
      unfold linePointError; rw [div_mul_cancel₀ _ (by positivity)]
    rw [hpe, hle] at hcast
    linarith
  have hgood_real :
      ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ) - (k : ℝ) * (Fintype.card F ^ n : ℝ) ≤
      (goodDirs.card : ℝ) * (Fintype.card F : ℝ) := by
    have h1 : (Fintype.card F ^ n - 1) * Fintype.card F ≤
        goodDirs.card * Fintype.card F + k * Fintype.card F ^ n := by omega
    have h2 : (((Fintype.card F ^ n - 1) * Fintype.card F : ℕ) : ℝ) ≤
        ((goodDirs.card * Fintype.card F + k * Fintype.card F ^ n : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rw [← card_nonzeroDirs] at h2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at h2
    linarith
  have hqn_le : (Fintype.card F ^ n : ℝ) ≤ (40 / 39 : ℝ) * ((nonzeroDirs n F).card : ℝ) := by
    rw [card_nonzeroDirs, Nat.cast_sub (le_of_lt hqn_gt1), Nat.cast_pow, Nat.cast_one]
    have h40 : (40 : ℝ) < (Fintype.card F ^ n : ℝ) := by
      have : 40 < Fintype.card F ^ n := by
        calc 40 ≤ 40 * d := by omega
          _ < Fintype.card F := hdq
          _ = Fintype.card F ^ 1 := (pow_one _).symm
          _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right (by omega) hn
      exact_mod_cast this
    linarith
  have hk_le : (20 : ℝ) * (k : ℝ) < (Fintype.card F : ℝ) := by
    have : 20 * k < Fintype.card F := by omega
    exact_mod_cast this
  have hgd_lb : (17 / 20 : ℝ) * ((nonzeroDirs n F).card : ℝ) ≤ (goodDirs.card : ℝ) := by
    have h1 : (k : ℝ) * (Fintype.card F ^ n : ℝ) ≤
        (3 / 20 : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ) := by nlinarith
    have h2 : (17 / 20 : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ) ≤
        (goodDirs.card : ℝ) * (Fintype.card F : ℝ) := by linarith
    exact le_of_mul_le_mul_right h2 hq_pos
  have hqk_lb : (19 / 20 : ℝ) * (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) - (k : ℝ) := by linarith
  have hprod_lb :
      (17 / 20 : ℝ) * (19 / 20 : ℝ) *
        ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ)) ≤
      (Fintype.card F ^ n : ℝ) * (goodDirs.card : ℝ) * ((Fintype.card F : ℝ) - (k : ℝ)) := by
    have : (17 / 20 : ℝ) * ((nonzeroDirs n F).card : ℝ) * ((19 / 20 : ℝ) * (Fintype.card F : ℝ)) ≤
        (goodDirs.card : ℝ) * ((Fintype.card F : ℝ) - (k : ℝ)) :=
      mul_le_mul hgd_lb hqk_lb (by positivity) (by positivity)
    nlinarith
  have hprod_ub :
      (Fintype.card F ^ n : ℝ) * (goodDirs.card : ℝ) * ((Fintype.card F : ℝ) - (k : ℝ)) ≤
      (1 / 2 : ℝ) *
        ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ)) := by
    have : (pointError f (fun z => MvPolynomial.eval z P) + linePointError f G) *
        ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ)) ≤
        (1 / 2 : ℝ) *
          ((Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ)) :=
      mul_le_mul_of_nonneg_right hclose (by positivity)
    exact htri_real.trans this
  have hpos_tot :
      0 < (Fintype.card F ^ n : ℝ) * ((nonzeroDirs n F).card : ℝ) * (Fintype.card F : ℝ) := by
    positivity
  nlinarith

/-! ### Affine 3-Space Skew-Line Chebyshev Lemma -/

/-- For any fixed `c₁ ≠ c₂` and `d₁ ≠ d₂` in a field `F`, the map sending `(a, v₁, v₂, v₃)` to the
two skew lines `((a + c₁ • v₁, v₂ + d₁ • v₃), (a + c₂ • v₁, v₂ + d₂ • v₃))` is a bijection on
`(Fin n → F)^4`. -/
private def skewLinePairEquiv {n : ℕ} {F : Type*} [Field F] {c₁ c₂ d₁ d₂ : F}
    (hc : c₁ ≠ c₂) (hd : d₁ ≠ d₂) :
    ((Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F)) ≃
      (((Fin n → F) × (Fin n → F)) × ((Fin n → F) × (Fin n → F))) where
  toFun p :=
    ((p.1 + c₁ • p.2.1, p.2.2.1 + d₁ • p.2.2.2), (p.1 + c₂ • p.2.1, p.2.2.1 + d₂ • p.2.2.2))
  invFun q :=
    let v₁ := (c₂ - c₁)⁻¹ • (q.2.1 - q.1.1)
    let a := q.1.1 - c₁ • v₁
    let v₃ := (d₂ - d₁)⁻¹ • (q.2.2 - q.1.2)
    let v₂ := q.1.2 - d₁ • v₃
    (a, v₁, v₂, v₃)
  left_inv := fun ⟨a, v₁, v₂, v₃⟩ => by
    have hv₁ : (c₂ - c₁)⁻¹ • ((a + c₂ • v₁) - (a + c₁ • v₁)) = v₁ := by
      have h : (a + c₂ • v₁) - (a + c₁ • v₁) = (c₂ - c₁) • v₁ := by rw [sub_smul]; abel
      rw [h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc.symm), one_smul]
    have hv₃ : (d₂ - d₁)⁻¹ • ((v₂ + d₂ • v₃) - (v₂ + d₁ • v₃)) = v₃ := by
      have h : (v₂ + d₂ • v₃) - (v₂ + d₁ • v₃) = (d₂ - d₁) • v₃ := by rw [sub_smul]; abel
      rw [h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hd.symm), one_smul]
    ext : 1
    · dsimp only; rw [hv₁]; abel
    · ext : 1
      · exact hv₁
      · ext : 1
        · dsimp only; rw [hv₃]; abel
        · exact hv₃
  right_inv := fun ⟨⟨u₁, w₁⟩, ⟨u₂, w₂⟩⟩ => by
    have hu₂ : u₁ - c₁ • ((c₂ - c₁)⁻¹ • (u₂ - u₁)) + c₂ • ((c₂ - c₁)⁻¹ • (u₂ - u₁)) = u₂ := by
      have h : u₁ - c₁ • ((c₂ - c₁)⁻¹ • (u₂ - u₁)) + c₂ • ((c₂ - c₁)⁻¹ • (u₂ - u₁)) =
          u₁ + ((c₂ - c₁) * (c₂ - c₁)⁻¹) • (u₂ - u₁) := by
        rw [sub_mul, sub_smul, smul_smul, smul_smul]; abel
      rw [h, mul_inv_cancel₀ (sub_ne_zero.mpr hc.symm), one_smul]; abel
    have hw₂ : w₁ - d₁ • ((d₂ - d₁)⁻¹ • (w₂ - w₁)) + d₂ • ((d₂ - d₁)⁻¹ • (w₂ - w₁)) = w₂ := by
      have h : w₁ - d₁ • ((d₂ - d₁)⁻¹ • (w₂ - w₁)) + d₂ • ((d₂ - d₁)⁻¹ • (w₂ - w₁)) =
          w₁ + ((d₂ - d₁) * (d₂ - d₁)⁻¹) • (w₂ - w₁) := by
        rw [sub_mul, sub_smul, smul_smul, smul_smul]; abel
      rw [h, mul_inv_cancel₀ (sub_ne_zero.mpr hd.symm), one_smul]; abel
    ext : 1
    · ext : 1
      · dsimp only; abel
      · dsimp only; abel
    · ext : 1
      · exact hu₂
      · exact hw₂

/-- **Affine 3-space skew-line Chebyshev bound**: given any bad-line predicate `Bad : (Fin n → F) →
(Fin n → F) → Prop` whose density over all pairs `(u, w) ∈ F^n × F^n` is `μ > 0`, the probability
over uniform `(a, v₁, v₂, v₃) ∈ (F^n)^4` that none of the `q^2` lines
`ℓ_{c, d} = (a + c • v₁, v₂ + d • v₃)` satisfies `Bad` is at most `2 / (μ^2 * q)`. -/
theorem affine3Space_skewLine_chebyshev {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (Bad : (Fin n → F) → (Fin n → F) → Prop) [∀ u w, Decidable (Bad u w)]
    {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ : μ * ((Fintype.card F ^ n : ℝ) ^ 2) ≤
      ((Finset.univ.filter fun uw : (Fin n → F) × (Fin n → F) => Bad uw.1 uw.2).card : ℝ)) :
    ((Finset.univ.filter fun p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F) =>
        ∀ c d : F, ¬ Bad (p.1 + c • p.2.1) (p.2.2.1 + d • p.2.2.2)).card : ℝ) /
      ((Fintype.card F ^ n : ℝ) ^ 4) ≤
    2 / (μ ^ 2 * (Fintype.card F : ℝ)) := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  let qn : ℝ := (Fintype.card F ^ n : ℝ)
  have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hqn_pos : 0 < qn := by positivity
  let B : ℕ := (Finset.univ.filter fun uw : (Fin n → F) × (Fin n → F) => Bad uw.1 uw.2).card
  let μ₀ : ℝ := (B : ℝ) / (qn ^ 2)
  have hμ_le : μ ≤ μ₀ := by
    dsimp only [μ₀, B, qn]
    rw [le_div_iff₀ (by positivity)]
    exact hμ
  have hμ₀_pos : 0 < μ₀ := hμ_pos.trans_le hμ_le
  let Z (p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F)) : ℕ :=
    (Finset.univ.filter fun cd : F × F => Bad (p.1 + cd.1 • p.2.1) (p.2.2.1 + cd.2 • p.2.2.2)).card
  -- First moment: `∑ p, Z p = q^2 * qn^2 * B`
  have hfirst : (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), (Z p : ℝ)) =
      q ^ 2 * qn ^ 4 * μ₀ := by
    have hnat : (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), Z p) =
        Fintype.card F ^ 2 * Fintype.card F ^ (2 * n) * B := by
      simp_rw [Z, Finset.card_filter]
      rw [Finset.sum_comm]
      have hcd (cd : F × F) :
          (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F),
            if Bad (p.1 + cd.1 • p.2.1) (p.2.2.1 + cd.2 • p.2.2.2) then 1 else 0) =
          Fintype.card F ^ (2 * n) * B := by
        let e : ((Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F)) ≃
            (((Fin n → F) × (Fin n → F)) × ((Fin n → F) × (Fin n → F))) :=
          { toFun := fun p => ((p.1 + cd.1 • p.2.1, p.2.2.1 + cd.2 • p.2.2.2), (p.2.1, p.2.2.2))
            invFun := fun r => (r.1.1 - cd.1 • r.2.1, r.2.1, r.1.2 - cd.2 • r.2.2, r.2.2)
            left_inv := fun ⟨a, v₁, v₂, v₃⟩ => by
              ext : 1; · dsimp only; abel
              ext : 1; · rfl
              ext : 1; · dsimp only; abel
              rfl
            right_inv := fun ⟨⟨u, w⟩, ⟨v₁, v₃⟩⟩ => by
              ext : 1
              · ext : 1 <;> (dsimp only; abel)
              · rfl }
        rw [Fintype.sum_equiv e
          (fun p => if Bad (p.1 + cd.1 • p.2.1) (p.2.2.1 + cd.2 • p.2.2.2) then 1 else 0)
          (fun r => if Bad r.1.1 r.1.2 then 1 else 0) (fun _ => rfl),
          Fintype.sum_prod_type]
        have hconst (x : (Fin n → F) × (Fin n → F)) :
            (∑ _y : (Fin n → F) × (Fin n → F), if Bad x.1 x.2 then (1 : ℕ) else 0) =
              Fintype.card F ^ (2 * n) * (if Bad x.1 x.2 then 1 else 0) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, smul_eq_mul, ← pow_add, two_mul]
        simp_rw [hconst, ← Finset.mul_sum, ← Finset.card_filter]
        rfl
      simp_rw [hcd, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul, sq]
      ring
    have hcast : (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), (Z p : ℝ)) =
        q ^ 2 * qn ^ 2 * (B : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hnat
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at this
      dsimp only [q, qn]
      rw [pow_mul', sq] at this
      linarith
    rw [hcast]
    have hB_eq : (B : ℝ) = μ₀ * qn ^ 2 := by dsimp only [μ₀]; rw [div_mul_cancel₀ _ (by positivity)]
    rw [hB_eq]; ring
  -- Second moment: `∑ p, (Z p)^2 ≤ q^2 * (q - 1)^2 * qn^4 * μ₀^2 + 2 * q^3 * qn^4`
  have hsecond : (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), (Z p : ℝ) ^ 2) ≤
      q ^ 4 * qn ^ 4 * μ₀ ^ 2 + 2 * q ^ 3 * qn ^ 4 := by
    have hnat :
        (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), Z p ^ 2) =
        ∑ cd₁ : F × F, ∑ cd₂ : F × F,
          ∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F),
            if Bad (p.1 + cd₁.1 • p.2.1) (p.2.2.1 + cd₁.2 • p.2.2.2) ∧
              Bad (p.1 + cd₂.1 • p.2.1) (p.2.2.1 + cd₂.2 • p.2.2.2) then 1 else 0 := by
      have hsq (p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F)) :
          Z p ^ 2 = ∑ cd₁ : F × F, ∑ cd₂ : F × F,
            if Bad (p.1 + cd₁.1 • p.2.1) (p.2.2.1 + cd₁.2 • p.2.2.2) ∧
              Bad (p.1 + cd₂.1 • p.2.1) (p.2.2.1 + cd₂.2 • p.2.2.2) then 1 else 0 := by
        dsimp only [Z]
        rw [sq, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun cd₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun cd₂ _ => ?_
        by_cases h1 : Bad (p.1 + cd₁.1 • p.2.1) (p.2.2.1 + cd₁.2 • p.2.2.2) <;>
          by_cases h2 : Bad (p.1 + cd₂.1 • p.2.1) (p.2.2.1 + cd₂.2 • p.2.2.2) <;>
          simp [h1, h2]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hindep (cd₁ cd₂ : F × F) (hc : cd₁.1 ≠ cd₂.1) (hd : cd₁.2 ≠ cd₂.2) :
        (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F),
          if Bad (p.1 + cd₁.1 • p.2.1) (p.2.2.1 + cd₁.2 • p.2.2.2) ∧
            Bad (p.1 + cd₂.1 • p.2.1) (p.2.2.1 + cd₂.2 • p.2.2.2) then 1 else 0) = B ^ 2 := by
      rw [Fintype.sum_equiv (skewLinePairEquiv hc hd)
        (fun p => if Bad (p.1 + cd₁.1 • p.2.1) (p.2.2.1 + cd₁.2 • p.2.2.2) ∧
          Bad (p.1 + cd₂.1 • p.2.1) (p.2.2.1 + cd₂.2 • p.2.2.2) then 1 else 0)
        (fun r => if Bad r.1.1 r.1.2 ∧ Bad r.2.1 r.2.2 then 1 else 0) (fun _ => rfl),
        Fintype.sum_prod_type]
      have hfac (r₁ r₂ : (Fin n → F) × (Fin n → F)) :
          (if Bad r₁.1 r₁.2 ∧ Bad r₂.1 r₂.2 then (1 : ℕ) else 0) =
          (if Bad r₁.1 r₁.2 then 1 else 0) * (if Bad r₂.1 r₂.2 then 1 else 0) := by
        by_cases h1 : Bad r₁.1 r₁.2 <;> by_cases h2 : Bad r₂.1 r₂.2 <;> simp [h1, h2]
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.card_filter, sq]
      rfl
    have htriv (cd₁ cd₂ : F × F) :
        (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F),
          if Bad (p.1 + cd₁.1 • p.2.1) (p.2.2.1 + cd₁.2 • p.2.2.2) ∧
            Bad (p.1 + cd₂.1 • p.2.1) (p.2.2.1 + cd₂.2 • p.2.2.2) then 1 else 0) ≤
        Fintype.card F ^ (4 * n) := by
      calc _ ≤ ∑ _p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), (1 : ℕ) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = Fintype.card F ^ (4 * n) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
              Fintype.card_fin, smul_eq_mul, mul_one]
            ring
    have hbound_nat :
        (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), Z p ^ 2) ≤
        Fintype.card F ^ 4 * B ^ 2 + 2 * Fintype.card F ^ 3 * Fintype.card F ^ (4 * n) := by
      rw [hnat]
      have hterm (cd₁ cd₂ : F × F) :
          (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F),
            if Bad (p.1 + cd₁.1 • p.2.1) (p.2.2.1 + cd₁.2 • p.2.2.2) ∧
              Bad (p.1 + cd₂.1 • p.2.1) (p.2.2.1 + cd₂.2 • p.2.2.2) then 1 else 0) ≤
          B ^ 2 + (if cd₁.1 = cd₂.1 ∨ cd₁.2 = cd₂.2 then Fintype.card F ^ (4 * n) else 0) := by
        by_cases h : cd₁.1 = cd₂.1 ∨ cd₁.2 = cd₂.2
        · rw [ite_eq_left h]; exact (htriv cd₁ cd₂).trans (Nat.le_add_left _ _)
        · rw [ite_eq_right h, add_zero]
          push Not at h
          exact le_of_eq (hindep cd₁ cd₂ h.1 h.2)
      calc _ ≤ ∑ cd₁ : F × F, ∑ cd₂ : F × F,
                (B ^ 2 + (if cd₁.1 = cd₂.1 ∨ cd₁.2 = cd₂.2 then Fintype.card F ^ (4 * n) else 0)) :=
              Finset.sum_le_sum fun cd₁ _ => Finset.sum_le_sum fun cd₂ _ => hterm cd₁ cd₂
        _ = Fintype.card F ^ 4 * B ^ 2 +
              (∑ cd₁ : F × F, ∑ cd₂ : F × F,
                if cd₁.1 = cd₂.1 ∨ cd₁.2 = cd₂.2 then Fintype.card F ^ (4 * n) else 0) := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_prod,
                smul_eq_mul]
              ring_nf
        _ ≤ Fintype.card F ^ 4 * B ^ 2 + 2 * Fintype.card F ^ 3 * Fintype.card F ^ (4 * n) := by
              refine Nat.add_le_add_left ?_ _
              have hbad_pair (cd₁ : F × F) :
                  (∑ cd₂ : F × F,
                    if cd₁.1 = cd₂.1 ∨ cd₁.2 = cd₂.2 then Fintype.card F ^ (4 * n) else 0) ≤
                  2 * Fintype.card F * Fintype.card F ^ (4 * n) := by
                have hle (cd₂ : F × F) :
                    (if cd₁.1 = cd₂.1 ∨ cd₁.2 = cd₂.2 then Fintype.card F ^ (4 * n) else 0) ≤
                    (if cd₁.1 = cd₂.1 then Fintype.card F ^ (4 * n) else 0) +
                      (if cd₁.2 = cd₂.2 then Fintype.card F ^ (4 * n) else 0) := by
                  by_cases h1 : cd₁.1 = cd₂.1 <;> by_cases h2 : cd₁.2 = cd₂.2 <;> simp [h1, h2]
                calc _ ≤ ∑ cd₂ : F × F,
                          ((if cd₁.1 = cd₂.1 then Fintype.card F ^ (4 * n) else 0) +
                            (if cd₁.2 = cd₂.2 then Fintype.card F ^ (4 * n) else 0)) :=
                        Finset.sum_le_sum fun cd₂ _ => hle cd₂
                  _ = 2 * Fintype.card F * Fintype.card F ^ (4 * n) := by
                        rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
                        have hs1 : (∑ x : F, ∑ _y : F,
                            if cd₁.1 = x then Fintype.card F ^ (4 * n) else 0) =
                            Fintype.card F * Fintype.card F ^ (4 * n) := by
                          simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
                        have hs2 : (∑ _x : F, ∑ y : F,
                            if cd₁.2 = y then Fintype.card F ^ (4 * n) else 0) =
                            Fintype.card F * Fintype.card F ^ (4 * n) := by
                          simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
                        rw [hs1, hs2]; ring
              calc _ ≤ ∑ _cd₁ : F × F, (2 * Fintype.card F * Fintype.card F ^ (4 * n)) :=
                    Finset.sum_le_sum fun cd₁ _ => hbad_pair cd₁
                _ = 2 * Fintype.card F ^ 3 * Fintype.card F ^ (4 * n) := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
                    ring
    have hcast :
        (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), (Z p : ℝ) ^ 2) ≤
        q ^ 4 * (B : ℝ) ^ 2 + 2 * q ^ 3 * qn ^ 4 := by
      have := Nat.cast_le (α := ℝ).mpr hbound_nat
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this
      dsimp only [q, qn]
      have h4n : ((Fintype.card F : ℝ) ^ (4 * n)) = ((Fintype.card F : ℝ) ^ n) ^ 4 := by
        rw [← pow_mul, mul_comm]
      rw [h4n] at this
      linarith
    have hB_eq : (B : ℝ) = μ₀ * qn ^ 2 := by dsimp only [μ₀]; rw [div_mul_cancel₀ _ (by positivity)]
    rw [hB_eq] at hcast
    linarith
  -- Chebyshev: for every `p` with `Z p = 0`, `(Z p - q^2 * μ₀)^2 = q^4 * μ₀^2`
  let zeroSet : Finset ((Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F)) :=
    Finset.univ.filter fun p => ∀ c d : F, ¬ Bad (p.1 + c • p.2.1) (p.2.2.1 + d • p.2.2.2)
  have hvar_sum :
      (zeroSet.card : ℝ) * (q ^ 2 * μ₀) ^ 2 ≤
      ∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n →
        F), ((Z p : ℝ) - q ^ 2 * μ₀) ^ 2 := by
    calc (zeroSet.card : ℝ) * (q ^ 2 * μ₀) ^ 2
        = ∑ _p ∈ zeroSet, (q ^ 2 * μ₀) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ zeroSet, ((Z p : ℝ) - q ^ 2 * μ₀) ^ 2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hZ0 : Z p = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro cd _
            exact (Finset.mem_filter.mp hp).2 cd.1 cd.2
          simp [hZ0]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hvar_ub :
      (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F),
        ((Z p : ℝ) - q ^ 2 * μ₀) ^ 2) ≤ 2 * q ^ 3 * qn ^ 4 := by
    have hexp :
        (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F),
          ((Z p : ℝ) - q ^ 2 * μ₀) ^ 2) =
        (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), (Z p : ℝ) ^ 2) -
          2 * (q ^ 2 * μ₀) *
            (∑ p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F), (Z p : ℝ)) +
          qn ^ 4 * (q ^ 2 * μ₀) ^ 2 := by
      have hterm (p : (Fin n → F) × (Fin n → F) × (Fin n → F) × (Fin n → F)) :
          ((Z p : ℝ) - q ^ 2 * μ₀) ^ 2 =
          (Z p : ℝ) ^ 2 - 2 * (q ^ 2 * μ₀) * (Z p : ℝ) + (q ^ 2 * μ₀) ^ 2 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [qn]; push_cast; ring
    rw [hexp, hfirst]
    linarith
  have hcomb : (zeroSet.card : ℝ) * (q ^ 2 * μ₀) ^ 2 ≤ 2 * q ^ 3 * qn ^ 4 :=
    hvar_sum.trans hvar_ub
  change (zeroSet.card : ℝ) / qn ^ 4 ≤ 2 / (μ ^ 2 * q)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hμ_sq : μ ^ 2 ≤ μ₀ ^ 2 := by nlinarith
  have h1 : (zeroSet.card : ℝ) * (μ ^ 2 * q) * q ^ 3 ≤ 2 * qn ^ 4 * q ^ 3 := by
    calc (zeroSet.card : ℝ) * (μ ^ 2 * q) * q ^ 3
        = (zeroSet.card : ℝ) * (q ^ 2 * μ) ^ 2 := by ring
      _ ≤ (zeroSet.card : ℝ) * (q ^ 2 * μ₀) ^ 2 := by
          have : (q ^ 2 * μ) ^ 2 ≤ (q ^ 2 * μ₀) ^ 2 := by nlinarith [pow_nonneg hq_pos.le 4]
          exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ ≤ 2 * q ^ 3 * qn ^ 4 := hcomb
      _ = 2 * qn ^ 4 * q ^ 3 := by ring
  exact le_of_mul_le_mul_right h1 (by positivity : 0 < q ^ 3)

end Papers.arxiv_2403_02543
