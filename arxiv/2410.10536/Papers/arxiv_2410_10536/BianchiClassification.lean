module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhikhareva Ekaterina Sergeevna,
   "Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators",
   arXiv:2410.10536, https://arxiv.org/abs/2410.10536v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10536.BianchiReduction

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bianchi Classification of 3-Dimensional Real and Complex Lie Algebras

Proves the complete Bianchi classification of all 3-dimensional Lie algebras over $\mathbb{R}$ and
$\mathbb{C}$ (Section 2 of `arXiv:2410.10536`), matching the exact structural relations for
$\mathfrak{a}_{3,1}, \dots, \mathfrak{a}_{3,8}$ over $\mathbb{R}$ and
$\mathfrak{b}_{3,1}, \dots, \mathfrak{b}_{3,6}$ over $\mathbb{C}$:

* `exists_lieEquiv_realBianchi`: every 3-dimensional real Lie algebra (`Module.finrank ℝ L = 3`) is
  Lie-isomorphic to one of `A31`, `A32`, `A33`, `A34`, `A35`, `A36`, `A37 a`, or `A38 b`.
* `exists_lieEquiv_complexBianchi`: every 3-dimensional complex Lie algebra
  (`Module.finrank ℂ L = 3`) is Lie-isomorphic to one of `B31`, `B32`, `B33`, `B34`, `B35`, or
  `B36 a`.

This enables Theorems 2 and 3 of `arXiv:2410.10536` to be stated and proved both on the explicit
Bianchi lists and for arbitrary 3-dimensional real or complex Lie algebras.

## Main declarations

* `Papers.arxiv_2410_10536.RealBianchiClass`,
  `Papers.arxiv_2410_10536.exists_lieEquiv_realBianchi`: full Bianchi classification over `ℝ`.
* `Papers.arxiv_2410_10536.ComplexBianchiClass`,
  `Papers.arxiv_2410_10536.exists_lieEquiv_complexBianchi`: full Bianchi classification over `ℂ`.

## Source correspondence

* Section 2 (`\label{sec2}`, `main.tex:150-168`, `main.tex:211-227`): real and complex Bianchi
  classifications.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_10536

open Matrix
open scoped Matrix

/-! ### 1. Classification of Real 3-Dimensional Lie Algebras -/

section RealClassification

/-- Disjunction stating that a 3-dimensional real Lie algebra `L` is isomorphic to one of the
eight Bianchi types $\mathfrak{a}_{3,1}, \dots, \mathfrak{a}_{3,8}$ from Section 2
(`main.tex:155-168`). -/
def RealBianchiClass (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  Nonempty (L ≃ₗ⁅ℝ⁆ A31) ∨
  Nonempty (L ≃ₗ⁅ℝ⁆ A32) ∨
  Nonempty (L ≃ₗ⁅ℝ⁆ A33) ∨
  Nonempty (L ≃ₗ⁅ℝ⁆ A34) ∨
  Nonempty (L ≃ₗ⁅ℝ⁆ A35) ∨
  Nonempty (L ≃ₗ⁅ℝ⁆ A36) ∨
  (∃ a : ℝ, Nonempty (L ≃ₗ⁅ℝ⁆ A37 a)) ∨
  (∃ b : ℝ, Nonempty (L ≃ₗ⁅ℝ⁆ A38 b))

/-- Definitional unfolding of `RealBianchiClass`. -/
theorem realBianchiClass_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    RealBianchiClass L =
      (Nonempty (L ≃ₗ⁅ℝ⁆ A31) ∨ Nonempty (L ≃ₗ⁅ℝ⁆ A32) ∨ Nonempty (L ≃ₗ⁅ℝ⁆ A33) ∨
       Nonempty (L ≃ₗ⁅ℝ⁆ A34) ∨ Nonempty (L ≃ₗ⁅ℝ⁆ A35) ∨ Nonempty (L ≃ₗ⁅ℝ⁆ A36) ∨
       (∃ a : ℝ, Nonempty (L ≃ₗ⁅ℝ⁆ A37 a)) ∨ (∃ b : ℝ, Nonempty (L ≃ₗ⁅ℝ⁆ A38 b))) := by
  rfl

private theorem realBianchiClass_of_equiv {L L' : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L'] [LieAlgebra ℝ L'] (e : L ≃ₗ⁅ℝ⁆ L') (h : RealBianchiClass L') :
    RealBianchiClass L := by
  rcases h with h | h | h | h | h | h | ⟨a, h⟩ | ⟨b, h⟩
  · exact Or.inl ⟨e.trans h.some⟩
  · exact Or.inr (Or.inl ⟨e.trans h.some⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.trans h.some⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans h.some⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans h.some⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans h.some⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ⟨e.trans h.some⟩⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, ⟨e.trans h.some⟩⟩))))))

/-- Helper: classify a real `2 × 2` plane action `matPlaneAction p q r s` into `A31, A32, A35, A36,
A37 a, A38 b`. -/
private theorem real_planeAction_classify (p q r s : ℝ) :
    RealBianchiClass (Bianchi3 ℝ (matPlaneAction p q r s)
      (isJacobiMatrix_matPlaneAction p q r s)) := by
  let Δ : ℝ := (p - s) ^ 2 + 4 * q * r
  by_cases hA0 : p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0
  · rcases hA0 with ⟨rfl, rfl, rfl, rfl⟩
    have h0 : matPlaneAction (0 : ℝ) 0 0 0 = matAbelian ℝ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matAbelian_def]
    exact Or.inl ⟨bianchi3EquivOfEq _ _ h0⟩
  · by_cases hscalar : q = 0 ∧ r = 0 ∧ p = s
    · rcases hscalar with ⟨rfl, rfl, rfl⟩
      have hp : p ≠ 0 := fun h ↦ hA0 ⟨h, rfl, rfl, h⟩
      obtain ⟨e⟩ := planeAction_lieEquiv (K := ℝ) (p := p) (q := 0) (r := 0) (s := p)
        (p' := 1) (q' := 0) (r' := 0) (s' := 1) p hp 1 0 0 1 1 0 0 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by ring) (by ring) (by ring) (by ring)
      have he5 : matPlaneAction (1 : ℝ) 0 0 1 = matTypeV ℝ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      exact realBianchiClass_of_equiv (e.trans (bianchi3EquivOfEq _ _ he5))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨LieEquiv.refl⟩)))))
    · rcases lt_trichotomy Δ 0 with hΔneg | hΔzero | hΔpos
      · have hqr : q * r < 0 := by nlinarith [sq_nonneg (p - s)]
        have hqne : q ≠ 0 := fun h ↦ by simp [h] at hqr
        let ω : ℝ := Real.sqrt (-Δ) / 2
        have hnegΔ : 0 < -Δ := by linarith
        have hωne : ω ≠ 0 := ne_of_gt (div_pos (Real.sqrt_pos.mpr hnegΔ) (by norm_num))
        have hωsq : 4 * ω ^ 2 = -Δ := by
          have hsq : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt (le_of_lt hnegΔ)
          dsimp [ω]; linarith
        let a : ℝ := (p + s) / (2 * ω)
        let detC : ℝ := -4 * ω * q
        have hdetC : detC ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hωne) hqne
        obtain ⟨e⟩ := planeAction_lieEquiv (K := ℝ) (p := p) (q := q) (r := r) (s := s)
          (p' := a) (q' := -1) (r' := 1) (s' := a) ω hωne
          (2 * ω) 0 (s - p) (-2 * q)
          (-2 * q / detC) 0 (-(s - p) / detC) (2 * ω / detC)
          (by dsimp [detC]; field_simp [hωne, hqne]; ring)
          (by dsimp [detC]; field_simp [hωne, hqne]; ring)
          (by dsimp [detC]; field_simp [hωne, hqne]; ring)
          (by dsimp [detC]; field_simp [hωne, hqne]; ring)
          (by dsimp [detC]; field_simp [hωne, hqne]; ring)
          (by dsimp [detC]; field_simp [hωne, hqne]; ring)
          (by dsimp [detC]; field_simp [hωne, hqne]; ring)
          (by dsimp [detC]; field_simp [hωne, hqne]; ring)
          (by dsimp [a]; field_simp [hωne]; ring)
          (by dsimp [a]; field_simp [hωne]; ring)
          (by dsimp [a]; field_simp [hωne]; nlinarith [hωsq])
          (by dsimp [a]; field_simp [hωne]; ring)
        have he7 : matPlaneAction a (-1) 1 a = matTypeVII a := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        exact realBianchiClass_of_equiv (e.trans (bianchi3EquivOfEq _ _ he7))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ⟨LieEquiv.refl⟩⟩)))))))
      · let lam : ℝ := (p + s) / 2
        have hN_jordan : Nonempty (Bianchi3 ℝ (matPlaneAction p q r s)
            (isJacobiMatrix_matPlaneAction p q r s) ≃ₗ⁅ℝ⁆
            Bianchi3 ℝ (matPlaneAction lam 0 1 lam)
              (isJacobiMatrix_matPlaneAction lam 0 1 lam)) := by
          by_cases hr : r ≠ 0
          · exact planeAction_lieEquiv (K := ℝ) (p := p) (q := q) (r := r) (s := s)
              (p' := lam) (q' := 0) (r' := 1) (s' := lam) 1 one_ne_zero
              r ((s - p) / 2) 0 1 r⁻¹ ((p - s) / (2 * r)) 0 1
              (by field_simp [hr]; ring) (by field_simp [hr]; ring)
              (by ring) (by ring)
              (by field_simp [hr]; ring) (by field_simp [hr]; ring)
              (by ring) (by ring)
              (by dsimp [lam]; ring)
              (by dsimp [lam]; linarith [hΔzero])
              (by ring)
              (by dsimp [lam]; ring)
          · push Not at hr
            have hps : p = s := by
              have hsq : (p - s) ^ 2 = 0 := by dsimp [Δ] at hΔzero; rw [hr] at hΔzero; linarith
              linarith [sq_eq_zero_iff.mp hsq]
            have hq : q ≠ 0 := fun hq0 ↦ hscalar ⟨hq0, hr, hps⟩
            subst hr hps
            exact planeAction_lieEquiv (K := ℝ) (p := p) (q := q) (r := 0) (s := p)
              (p' := lam) (q' := 0) (r' := 1) (s' := lam) 1 one_ne_zero
              0 q 1 0 0 1 q⁻¹ 0
              (by simp [mul_inv_cancel₀ hq]) (by ring) (by ring) (by ring)
              (by ring) (by ring) (by ring) (by simp [inv_mul_cancel₀ hq])
              (by dsimp [lam]; ring) (by dsimp [lam]; ring)
              (by dsimp [lam]; ring) (by dsimp [lam]; ring)
        obtain ⟨eJ⟩ := hN_jordan
        by_cases hlam : lam = 0
        · let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
          let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
          have hPQ : P * Q = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three]
          have hQP : Q * P = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three]
          let eHeis : Bianchi3 ℝ (matPlaneAction lam 0 1 lam)
              (isJacobiMatrix_matPlaneAction lam 0 1 lam) ≃ₗ⁅ℝ⁆ A32 :=
            Bianchi3.lieEquivOfMatrix P Q hPQ hQP fun u v ↦ by
              ext i; fin_cases i <;>
                simp [P, hlam, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          exact realBianchiClass_of_equiv (eJ.trans eHeis) (Or.inr (Or.inl ⟨LieEquiv.refl⟩))
        · obtain ⟨eS⟩ := planeAction_lieEquiv (K := ℝ) (p := lam) (q := 0) (r := 1) (s := lam)
            (p' := 1) (q' := 0) (r' := 1) (s' := 1) lam hlam
            1 0 0 lam 1 0 0 lam⁻¹
            (by ring) (by ring) (by ring) (by simp [mul_inv_cancel₀ hlam])
            (by ring) (by ring) (by ring) (by simp [inv_mul_cancel₀ hlam])
            (by ring) (by ring) (by ring) (by ring)
          have he6 : matPlaneAction (1 : ℝ) 0 1 1 = matTypeIV ℝ := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          exact realBianchiClass_of_equiv ((eJ.trans eS).trans (bianchi3EquivOfEq _ _ he6))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨LieEquiv.refl⟩))))))
      · let ω : ℝ := Real.sqrt Δ / 2
        have hωne : ω ≠ 0 := ne_of_gt (div_pos (Real.sqrt_pos.mpr hΔpos) (by norm_num))
        have hωsq : 4 * ω ^ 2 = Δ := by
          have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔpos)
          dsimp [ω]; linarith
        let b : ℝ := (p + s) / (2 * ω)
        let lam1 : ℝ := (p + s) / 2 + ω
        let lam2 : ℝ := (p + s) / 2 - ω
        have hdiag_step : Nonempty (Bianchi3 ℝ (matPlaneAction p q r s)
            (isJacobiMatrix_matPlaneAction p q r s) ≃ₗ⁅ℝ⁆
            Bianchi3 ℝ (matPlaneAction lam1 0 0 lam2)
              (isJacobiMatrix_matPlaneAction lam1 0 0 lam2)) := by
          by_cases hq : q ≠ 0
          · let detC := 2 * ω * q
            have hdetC : detC ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hωne) hq
            exact planeAction_lieEquiv (K := ℝ) (p := p) (q := q) (r := r) (s := s)
              (p' := lam1) (q' := 0) (r' := 0) (s' := lam2) 1 one_ne_zero
              (lam1 - s) q (lam2 - s) q
              (q / detC) (-q / detC) (-(lam2 - s) / detC) ((lam1 - s) / detC)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [lam1, Δ] at hωsq ⊢; nlinarith)
              (by ring)
              (by dsimp [lam2, Δ] at hωsq ⊢; nlinarith)
              (by ring)
          · push Not at hq
            subst hq
            have hps : p - s ≠ 0 := fun h0 ↦ by
              have : Δ = 0 := by dsimp [Δ]; rw [h0]; ring
              linarith
            rcases lt_or_gt_of_ne hps with hlt | hgt
            · have hωeq : ω = (s - p) / 2 := by
                have hΔeq : Δ = (s - p) ^ 2 := by dsimp [Δ]; ring
                dsimp [ω]; rw [hΔeq, Real.sqrt_sq (by linarith)]
              have hlam1 : lam1 = s := by dsimp [lam1]; linarith
              have hlam2 : lam2 = p := by dsimp [lam2]; linarith
              let d0 := p - s
              exact planeAction_lieEquiv (K := ℝ) (p := p) (q := 0) (r := r) (s := s)
                (p' := lam1) (q' := 0) (r' := 0) (s' := lam2) 1 one_ne_zero
                (-r) d0 d0 0 0 d0⁻¹ d0⁻¹ (r / d0 ^ 2)
                (by simp [d0, mul_inv_cancel₀ hps])
                (by dsimp [d0]; field_simp [hps]; ring)
                (by simp)
                (by simp [d0, mul_inv_cancel₀ hps])
                (by simp [d0, inv_mul_cancel₀ hps])
                (by simp)
                (by dsimp [d0]; field_simp [hps]; ring)
                (by simp [d0, inv_mul_cancel₀ hps])
                (by rw [hlam1]; dsimp [d0]; ring) (by rw [hlam1]; dsimp [d0]; ring)
                (by rw [hlam2]; dsimp [d0]; ring) (by rw [hlam2]; dsimp [d0]; ring)
            · have hωeq : ω = (p - s) / 2 := by
                have hΔeq : Δ = (p - s) ^ 2 := by dsimp [Δ]; ring
                dsimp [ω]; rw [hΔeq, Real.sqrt_sq (by linarith)]
              have hlam1 : lam1 = p := by dsimp [lam1]; linarith
              have hlam2 : lam2 = s := by dsimp [lam2]; linarith
              let d0 := p - s
              exact planeAction_lieEquiv (K := ℝ) (p := p) (q := 0) (r := r) (s := s)
                (p' := lam1) (q' := 0) (r' := 0) (s' := lam2) 1 one_ne_zero
                d0 0 (-r) d0 d0⁻¹ 0 (r / d0 ^ 2) d0⁻¹
                (by simp [d0, mul_inv_cancel₀ hps])
                (by simp)
                (by dsimp [d0]; field_simp [hps]; ring)
                (by simp [d0, mul_inv_cancel₀ hps])
                (by simp [d0, inv_mul_cancel₀ hps])
                (by simp)
                (by dsimp [d0]; field_simp [hps]; ring)
                (by simp [d0, inv_mul_cancel₀ hps])
                (by rw [hlam1]; dsimp [d0]; ring) (by rw [hlam1]; dsimp [d0]; ring)
                (by rw [hlam2]; dsimp [d0]; ring) (by rw [hlam2]; dsimp [d0]; ring)
        obtain ⟨eD⟩ := hdiag_step
        obtain ⟨eVI⟩ := planeAction_lieEquiv (K := ℝ) (p := lam1) (q := 0) (r := 0) (s := lam2)
          (p' := b) (q' := -1) (r' := -1) (s' := b) ω hωne
          1 1 (-1) 1 (1 / 2) (-1 / 2) (1 / 2) (1 / 2)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by dsimp [b, lam1]; field_simp [hωne]; ring)
          (by dsimp [b, lam2]; field_simp [hωne]; ring)
          (by dsimp [b, lam1]; field_simp [hωne]; ring)
          (by dsimp [b, lam2]; field_simp [hωne]; ring)
        have he8 : matPlaneAction b (-1) (-1) b = matTypeVI b := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        exact realBianchiClass_of_equiv ((eD.trans eVI).trans (bianchi3EquivOfEq _ _ he8))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, ⟨LieEquiv.refl⟩⟩)))))))

/-- Helper: classify a real diagonal `Bianchi3 ℝ (Matrix.diagonal d)`. -/
private theorem real_diagonal_classify (d : Fin 3 → ℝ)
    (hd : IsJacobiMatrix (Matrix.diagonal d)) :
    RealBianchiClass (Bianchi3 ℝ (Matrix.diagonal d) hd) := by
  have h111 : RealBianchiClass (Bianchi3 ℝ (Matrix.diagonal ![(1 : ℝ), 1, 1])
      (isJacobiMatrix_diagonal _)) := by
    have h : Matrix.diagonal ![(1 : ℝ), 1, 1] = matSO3 ℝ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matSO3_def]
    exact Or.inr (Or.inr (Or.inl ⟨bianchi3EquivOfEq _ _ h⟩))
  have h11m : RealBianchiClass (Bianchi3 ℝ (Matrix.diagonal ![(1 : ℝ), 1, -1])
      (isJacobiMatrix_diagonal _)) := by
    have h : Matrix.diagonal ![(1 : ℝ), 1, -1] = matSL2 ℝ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨bianchi3EquivOfEq _ _ h⟩)))
  have hm11 : RealBianchiClass (Bianchi3 ℝ (Matrix.diagonal ![(-1 : ℝ), 1, 1])
      (isJacobiMatrix_diagonal _)) := by
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv (-1 : ℝ) 1 1
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact realBianchiClass_of_equiv ec h11m
  have h1m1 : RealBianchiClass (Bianchi3 ℝ (Matrix.diagonal ![(1 : ℝ), -1, 1])
      (isJacobiMatrix_diagonal _)) := by
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv (1 : ℝ) (-1) 1
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact realBianchiClass_of_equiv ec hm11
  have hnorm3 : ∀ (x y z : ℝ), x ≠ 0 → y ≠ 0 → z ≠ 0 →
      RealBianchiClass (Bianchi3 ℝ (Matrix.diagonal ![x, y, z])
        (isJacobiMatrix_diagonal ![x, y, z])) := by
    intro x y z hx hy hz
    let sx : ℝ := if 0 < x then 1 else -1
    let sy : ℝ := if 0 < y then 1 else -1
    let sz : ℝ := if 0 < z then 1 else -1
    have hsx : x = sx * |x| := by
      dsimp [sx]; split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hx)]; ring
    have hsy : y = sy * |y| := by
      dsimp [sy]; split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hy)]; ring
    have hsz : z = sz * |z| := by
      dsimp [sz]; split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hz)]; ring
    let a := Real.sqrt (|y| * |z|)
    let b := Real.sqrt (|z| * |x|)
    let c := Real.sqrt (|x| * |y|)
    have ha : a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos (abs_pos.mpr hy) (abs_pos.mpr hz)))
    have hb : b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos (abs_pos.mpr hz) (abs_pos.mpr hx)))
    have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos (abs_pos.mpr hx) (abs_pos.mpr hy)))
    have habc0 : b * c = a * |x| := by
      dsimp [a, b, c]
      rw [← Real.sqrt_mul (mul_nonneg (abs_nonneg z) (abs_nonneg x)),
        show |z| * |x| * (|x| * |y|) = |y| * |z| * |x| ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg (abs_nonneg y) (abs_nonneg z)), Real.sqrt_sq (abs_nonneg x)]
    have habc1 : c * a = b * |y| := by
      dsimp [a, b, c]
      rw [← Real.sqrt_mul (mul_nonneg (abs_nonneg x) (abs_nonneg y)),
        show |x| * |y| * (|y| * |z|) = |z| * |x| * |y| ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg (abs_nonneg z) (abs_nonneg x)), Real.sqrt_sq (abs_nonneg y)]
    have habc2 : a * b = c * |z| := by
      dsimp [a, b, c]
      rw [← Real.sqrt_mul (mul_nonneg (abs_nonneg y) (abs_nonneg z)),
        show |y| * |z| * (|z| * |x|) = |x| * |y| * |z| ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg (abs_nonneg x) (abs_nonneg y)), Real.sqrt_sq (abs_nonneg z)]
    have h0v : ![x, y, z] 0 = x := rfl
    have h1v : ![x, y, z] 1 = y := rfl
    have h2v : ![x, y, z] 2 = z := rfl
    have hsx0 : ![sx, sy, sz] 0 = sx := rfl
    have hsx1 : ![sx, sy, sz] 1 = sy := rfl
    have hsx2 : ![sx, sy, sz] 2 = sz := rfl
    obtain ⟨es⟩ := diagonal_scale_lieEquiv (K := ℝ)
      (isJacobiMatrix_diagonal ![x, y, z]) (isJacobiMatrix_diagonal ![sx, sy, sz])
      a b c ha hb hc
      (by rw [h0v, hsx0, hsx, habc0]; ring)
      (by rw [h1v, hsx1, hsy, habc1]; ring)
      (by rw [h2v, hsx2, hsz, habc2]; ring)
    have hneg : ∀ (u v w : ℝ),
        Nonempty (Bianchi3 ℝ (Matrix.diagonal ![u, v, w]) (isJacobiMatrix_diagonal _) ≃ₗ⁅ℝ⁆
          Bianchi3 ℝ (Matrix.diagonal ![-u, -v, -w]) (isJacobiMatrix_diagonal _)) := fun u v w ↦
      diagonal_scale_lieEquiv _ _ (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
        (by simp) (by simp) (by simp)
    have hsign : ∀ (u v w : ℝ), (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → (w = 1 ∨ w = -1) →
        RealBianchiClass (Bianchi3 ℝ (Matrix.diagonal ![u, v, w])
          (isJacobiMatrix_diagonal ![u, v, w])) := by
      rintro u v w (rfl | rfl) (rfl | rfl) (rfl | rfl)
      · exact h111
      · exact h11m
      · exact h1m1
      · obtain ⟨en⟩ := hneg 1 (-1) (-1)
        exact realBianchiClass_of_equiv
          (en.trans (bianchi3EquivOfEq _ _ (by norm_num))) hm11
      · exact hm11
      · obtain ⟨en⟩ := hneg (-1) 1 (-1)
        exact realBianchiClass_of_equiv
          (en.trans (bianchi3EquivOfEq _ _ (by norm_num))) h1m1
      · obtain ⟨en⟩ := hneg (-1) (-1) 1
        exact realBianchiClass_of_equiv
          (en.trans (bianchi3EquivOfEq _ _ (by norm_num))) h11m
      · obtain ⟨en⟩ := hneg (-1) (-1) (-1)
        exact realBianchiClass_of_equiv
          (en.trans (bianchi3EquivOfEq _ _ (by norm_num))) h111
    have hsx_cases : sx = 1 ∨ sx = -1 := by dsimp [sx]; split_ifs <;> simp
    have hsy_cases : sy = 1 ∨ sy = -1 := by dsimp [sy]; split_ifs <;> simp
    have hsz_cases : sz = 1 ∨ sz = -1 := by dsimp [sz]; split_ifs <;> simp
    exact realBianchiClass_of_equiv es (hsign sx sy sz hsx_cases hsy_cases hsz_cases)
  have h1nz : ∀ (x : ℝ), x ≠ 0 →
      RealBianchiClass (Bianchi3 ℝ (Matrix.diagonal ![x, 0, 0])
        (isJacobiMatrix_diagonal ![x, 0, 0])) := by
    intro x hx
    obtain ⟨es⟩ := diagonal_scale_lieEquiv (K := ℝ)
      (isJacobiMatrix_diagonal ![x, 0, 0]) (isJacobiMatrix_diagonal ![1, 0, 0])
      x⁻¹ 1 1 (inv_ne_zero hx) one_ne_zero one_ne_zero
      (by simp [inv_mul_cancel₀ hx]) (by simp) (by simp)
    have h : Matrix.diagonal ![(1 : ℝ), 0, 0] = matHeis ℝ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact realBianchiClass_of_equiv (es.trans (bianchi3EquivOfEq _ _ h))
      (Or.inr (Or.inl ⟨LieEquiv.refl⟩))
  have h2nz : ∀ (y z : ℝ), y ≠ 0 → z ≠ 0 →
      RealBianchiClass (Bianchi3 ℝ (Matrix.diagonal ![0, y, z])
        (isJacobiMatrix_diagonal ![0, y, z])) := by
    intro y z _ _
    have h : Matrix.diagonal ![0, y, z] = matPlaneAction 0 (-y) z 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact realBianchiClass_of_equiv (bianchi3EquivOfEq _ _ h) (real_planeAction_classify 0 (-y) z 0)
  have hdeq : Matrix.diagonal d = Matrix.diagonal ![d 0, d 1, d 2] := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; fin_cases i <;> rfl
    · simp only [Matrix.diagonal_apply_ne _ hij]
  refine realBianchiClass_of_equiv (bianchi3EquivOfEq hd (isJacobiMatrix_diagonal _) hdeq) ?_
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0
  · rw [h0, h1, h2]
    have h : Matrix.diagonal ![(0 : ℝ), 0, 0] = matAbelian ℝ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matAbelian_def]
    exact Or.inl ⟨bianchi3EquivOfEq _ _ h⟩
  · rw [h0, h1]
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv 0 0 (d 2)
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    obtain ⟨ec2⟩ := diagonal_cycle_lieEquiv 0 (d 2) 0
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact realBianchiClass_of_equiv (ec.trans ec2) (h1nz (d 2) h2)
  · rw [h0, h2]
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv 0 (d 1) 0
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact realBianchiClass_of_equiv ec (h1nz (d 1) h1)
  · rw [h0]; exact h2nz (d 1) (d 2) h1 h2
  · rw [h1, h2]; exact h1nz (d 0) h0
  · rw [h1]
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv (d 0) 0 (d 2)
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact realBianchiClass_of_equiv ec (h2nz (d 2) (d 0) h2 h0)
  · rw [h2]
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv (d 0) (d 1) 0
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    obtain ⟨ec2⟩ := diagonal_cycle_lieEquiv (d 1) 0 (d 0)
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact realBianchiClass_of_equiv (ec.trans ec2) (h2nz (d 0) (d 1) h0 h1)
  · exact hnorm3 (d 0) (d 1) (d 2) h0 h1 h2

/-- **Bianchi classification over `ℝ`** (Section 2, `main.tex:150-168`):
every 3-dimensional real Lie algebra `L` (`Module.finrank ℝ L = 3`) is Lie-isomorphic to one of
the eight real Bianchi Lie algebras `A31`, `A32`, `A33`, `A34`, `A35`, `A36`, `A37 a`, or
`A38 b`. -/
theorem exists_lieEquiv_realBianchi (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    (hdim : Module.finrank ℝ L = 3) : RealBianchiClass L := by
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_eq_succ hdim
  let b : Module.Basis (Fin 3) ℝ L :=
    (Module.finBasis ℝ L).reindex (finCongr hdim)
  obtain ⟨S, hS, e⟩ := lieEquivBianchi3OfBasis b
  refine realBianchiClass_of_equiv e ?_
  by_cases hsk : skewVec S = 0
  · obtain ⟨d, hd, ⟨ed⟩⟩ := exists_diagonal_of_skewVec_eq_zero hS hsk
    exact realBianchiClass_of_equiv ed (real_diagonal_classify d hd)
  · obtain ⟨p, q, r, s, ⟨ep⟩⟩ := exists_planeAction_of_skewVec_ne_zero hS hsk
    exact realBianchiClass_of_equiv ep (real_planeAction_classify p q r s)

end RealClassification

/-! ### 2. Classification of Complex 3-Dimensional Lie Algebras -/

section ComplexClassification

/-- Disjunction stating that a 3-dimensional complex Lie algebra `L` is isomorphic to one of the
six Bianchi types $\mathfrak{b}_{3,1}, \dots, \mathfrak{b}_{3,6}$ from Section 2
(`main.tex:215-227`). -/
def ComplexBianchiClass (L : Type*) [LieRing L] [LieAlgebra ℂ L] : Prop :=
  Nonempty (L ≃ₗ⁅ℂ⁆ B31) ∨
  Nonempty (L ≃ₗ⁅ℂ⁆ B32) ∨
  Nonempty (L ≃ₗ⁅ℂ⁆ B33) ∨
  Nonempty (L ≃ₗ⁅ℂ⁆ B34) ∨
  Nonempty (L ≃ₗ⁅ℂ⁆ B35) ∨
  (∃ a : ℂ, Nonempty (L ≃ₗ⁅ℂ⁆ B36 a))

/-- Definitional unfolding of `ComplexBianchiClass`. -/
theorem complexBianchiClass_def (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    ComplexBianchiClass L =
      (Nonempty (L ≃ₗ⁅ℂ⁆ B31) ∨ Nonempty (L ≃ₗ⁅ℂ⁆ B32) ∨ Nonempty (L ≃ₗ⁅ℂ⁆ B33) ∨
       Nonempty (L ≃ₗ⁅ℂ⁆ B34) ∨ Nonempty (L ≃ₗ⁅ℂ⁆ B35) ∨
       (∃ a : ℂ, Nonempty (L ≃ₗ⁅ℂ⁆ B36 a))) := by
  rfl

private theorem complexBianchiClass_of_equiv {L L' : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing L'] [LieAlgebra ℂ L'] (e : L ≃ₗ⁅ℂ⁆ L') (h : ComplexBianchiClass L') :
    ComplexBianchiClass L := by
  rcases h with h | h | h | h | h | ⟨a, h⟩
  · exact Or.inl ⟨e.trans h.some⟩
  · exact Or.inr (Or.inl ⟨e.trans h.some⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e.trans h.some⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans h.some⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans h.some⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ⟨e.trans h.some⟩⟩))))

/-- Helper: classify a complex `2 × 2` plane action `matPlaneAction p q r s` into
`B31, B32, B34, B35, B36 a`. -/
private theorem complex_planeAction_classify (p q r s : ℂ) :
    ComplexBianchiClass (Bianchi3 ℂ (matPlaneAction p q r s)
      (isJacobiMatrix_matPlaneAction p q r s)) := by
  let Δ : ℂ := (p - s) ^ 2 + 4 * q * r
  have hΔdef : Δ = (p - s) ^ 2 + 4 * q * r := rfl
  by_cases hA0 : p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0
  · rcases hA0 with ⟨rfl, rfl, rfl, rfl⟩
    have h0 : matPlaneAction (0 : ℂ) 0 0 0 = matAbelian ℂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matAbelian_def]
    exact Or.inl ⟨bianchi3EquivOfEq _ _ h0⟩
  · by_cases hscalar : q = 0 ∧ r = 0 ∧ p = s
    · rcases hscalar with ⟨rfl, rfl, rfl⟩
      have hp : p ≠ 0 := fun h ↦ hA0 ⟨h, rfl, rfl, h⟩
      obtain ⟨e⟩ := planeAction_lieEquiv (K := ℂ) (p := p) (q := 0) (r := 0) (s := p)
        (p' := 1) (q' := 0) (r' := 0) (s' := 1) p hp 1 0 0 1 1 0 0 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by ring) (by ring) (by ring) (by ring)
      have he4 : matPlaneAction (1 : ℂ) 0 0 1 = matTypeV ℂ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      exact complexBianchiClass_of_equiv (e.trans (bianchi3EquivOfEq _ _ he4))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨LieEquiv.refl⟩))))
    · by_cases hΔ : Δ = 0
      · let lam : ℂ := (p + s) / 2
        have hN_jordan : Nonempty (Bianchi3 ℂ (matPlaneAction p q r s)
            (isJacobiMatrix_matPlaneAction p q r s) ≃ₗ⁅ℂ⁆
            Bianchi3 ℂ (matPlaneAction lam 0 1 lam)
              (isJacobiMatrix_matPlaneAction lam 0 1 lam)) := by
          by_cases hr : r ≠ 0
          · exact planeAction_lieEquiv (K := ℂ) (p := p) (q := q) (r := r) (s := s)
              (p' := lam) (q' := 0) (r' := 1) (s' := lam) 1 one_ne_zero
              r ((s - p) / 2) 0 1 r⁻¹ ((p - s) / (2 * r)) 0 1
              (by field_simp [hr]; ring) (by field_simp [hr]; ring)
              (by ring) (by ring)
              (by field_simp [hr]; ring) (by field_simp [hr]; ring)
              (by ring) (by ring)
              (by dsimp [lam]; ring)
              (by dsimp [lam]; rw [hΔdef] at hΔ; linear_combination hΔ / 4)
              (by ring)
              (by dsimp [lam]; ring)
          · push Not at hr
            have hps : p = s := by
              have hsq : (p - s) ^ 2 = 0 := by rw [hΔdef, hr] at hΔ; linear_combination hΔ
              exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
            have hq : q ≠ 0 := fun hq0 ↦ hscalar ⟨hq0, hr, hps⟩
            subst hr hps
            exact planeAction_lieEquiv (K := ℂ) (p := p) (q := q) (r := 0) (s := p)
              (p' := lam) (q' := 0) (r' := 1) (s' := lam) 1 one_ne_zero
              0 q 1 0 0 1 q⁻¹ 0
              (by simp [mul_inv_cancel₀ hq]) (by ring) (by ring) (by ring)
              (by ring) (by ring) (by ring) (by simp [inv_mul_cancel₀ hq])
              (by dsimp [lam]; ring) (by dsimp [lam]; ring)
              (by dsimp [lam]; ring) (by dsimp [lam]; ring)
        obtain ⟨eJ⟩ := hN_jordan
        by_cases hlam : lam = 0
        · let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
          let Q : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
          have hPQ : P * Q = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three]
          have hQP : Q * P = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three]
          let eHeis : Bianchi3 ℂ (matPlaneAction lam 0 1 lam)
              (isJacobiMatrix_matPlaneAction lam 0 1 lam) ≃ₗ⁅ℂ⁆ B32 :=
            Bianchi3.lieEquivOfMatrix P Q hPQ hQP fun u v ↦ by
              ext i; fin_cases i <;>
                simp [P, hlam, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          exact complexBianchiClass_of_equiv (eJ.trans eHeis) (Or.inr (Or.inl ⟨LieEquiv.refl⟩))
        · obtain ⟨eS⟩ := planeAction_lieEquiv (K := ℂ) (p := lam) (q := 0) (r := 1) (s := lam)
            (p' := 1) (q' := 0) (r' := 1) (s' := 1) lam hlam
            1 0 0 lam 1 0 0 lam⁻¹
            (by ring) (by ring) (by ring) (by simp [mul_inv_cancel₀ hlam])
            (by ring) (by ring) (by ring) (by simp [inv_mul_cancel₀ hlam])
            (by ring) (by ring) (by ring) (by ring)
          have he5 : matPlaneAction (1 : ℂ) 0 1 1 = matTypeIV ℂ := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          exact complexBianchiClass_of_equiv ((eJ.trans eS).trans (bianchi3EquivOfEq _ _ he5))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨LieEquiv.refl⟩)))))
      · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq Δ (by norm_num : 0 < 2)
        have hδne : δ ≠ 0 := fun h0 ↦ hΔ (by rw [← hδ, h0]; ring)
        let ω : ℂ := δ / 2
        have hωne : ω ≠ 0 := div_ne_zero hδne (by norm_num)
        let lam1 : ℂ := (p + s) / 2 + ω
        let lam2 : ℂ := (p + s) / 2 - ω
        have hdiag_step : Nonempty (Bianchi3 ℂ (matPlaneAction p q r s)
            (isJacobiMatrix_matPlaneAction p q r s) ≃ₗ⁅ℂ⁆
            Bianchi3 ℂ (matPlaneAction lam1 0 0 lam2)
              (isJacobiMatrix_matPlaneAction lam1 0 0 lam2)) := by
          by_cases hq : q ≠ 0
          · let detC := 2 * ω * q
            have hdetC : detC ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hωne) hq
            exact planeAction_lieEquiv (K := ℂ) (p := p) (q := q) (r := r) (s := s)
              (p' := lam1) (q' := 0) (r' := 0) (s' := lam2) 1 one_ne_zero
              (lam1 - s) q (lam2 - s) q
              (q / detC) (-q / detC) (-(lam2 - s) / detC) ((lam1 - s) / detC)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [detC, lam1, lam2]; field_simp [hωne, hq]; ring)
              (by dsimp [lam1, ω]; linear_combination (-hδ + hΔdef) / 4)
              (by ring)
              (by dsimp [lam2, ω]; linear_combination (-hδ + hΔdef) / 4)
              (by ring)
          · push Not at hq
            subst hq
            have hps : p - s ≠ 0 := fun h0 ↦ hΔ (by rw [hΔdef, h0]; ring)
            have hδcases : δ = p - s ∨ δ = -(p - s) := by
              have hsq : δ ^ 2 = (p - s) ^ 2 := by rw [hδ, hΔdef]; ring
              exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
            rcases hδcases with hδpos | hδneg
            · have hlam1 : lam1 = p := by dsimp [lam1, ω]; rw [hδpos]; ring
              have hlam2 : lam2 = s := by dsimp [lam2, ω]; rw [hδpos]; ring
              let d0 := p - s
              exact planeAction_lieEquiv (K := ℂ) (p := p) (q := 0) (r := r) (s := s)
                (p' := lam1) (q' := 0) (r' := 0) (s' := lam2) 1 one_ne_zero
                d0 0 (-r) d0 d0⁻¹ 0 (r / d0 ^ 2) d0⁻¹
                (by simp [d0, mul_inv_cancel₀ hps]) (by simp)
                (by dsimp [d0]; field_simp [hps]; ring) (by simp [d0, mul_inv_cancel₀ hps])
                (by simp [d0, inv_mul_cancel₀ hps]) (by simp)
                (by dsimp [d0]; field_simp [hps]; ring) (by simp [d0, inv_mul_cancel₀ hps])
                (by rw [hlam1]; dsimp [d0]; ring) (by rw [hlam1]; dsimp [d0]; ring)
                (by rw [hlam2]; dsimp [d0]; ring) (by rw [hlam2]; dsimp [d0]; ring)
            · have hlam1 : lam1 = s := by dsimp [lam1, ω]; rw [hδneg]; ring
              have hlam2 : lam2 = p := by dsimp [lam2, ω]; rw [hδneg]; ring
              let d0 := p - s
              exact planeAction_lieEquiv (K := ℂ) (p := p) (q := 0) (r := r) (s := s)
                (p' := lam1) (q' := 0) (r' := 0) (s' := lam2) 1 one_ne_zero
                (-r) d0 d0 0 0 d0⁻¹ d0⁻¹ (r / d0 ^ 2)
                (by simp [d0, mul_inv_cancel₀ hps]) (by dsimp [d0]; field_simp [hps]; ring)
                (by simp) (by simp [d0, mul_inv_cancel₀ hps])
                (by simp [d0, inv_mul_cancel₀ hps]) (by simp)
                (by dsimp [d0]; field_simp [hps]; ring) (by simp [d0, inv_mul_cancel₀ hps])
                (by rw [hlam1]; dsimp [d0]; ring) (by rw [hlam1]; dsimp [d0]; ring)
                (by rw [hlam2]; dsimp [d0]; ring) (by rw [hlam2]; dsimp [d0]; ring)
        obtain ⟨eD⟩ := hdiag_step
        let t : ℂ := Complex.I * ω
        have ht : t ≠ 0 := mul_ne_zero Complex.I_ne_zero hωne
        let a : ℂ := (p + s) / (2 * t)
        obtain ⟨eVII⟩ := planeAction_lieEquiv (K := ℂ) (p := lam1) (q := 0) (r := 0) (s := lam2)
          (p' := a) (q' := -1) (r' := 1) (s' := a) t ht
          1 1 Complex.I (-Complex.I) (1 / 2) (-Complex.I / 2) (1 / 2) (Complex.I / 2)
          (by ring)
          (by ring)
          (by ring)
          (by ring_nf; simp [Complex.I_sq])
          (by ring_nf; simp [Complex.I_sq]; norm_num)
          (by ring_nf; simp [Complex.I_sq])
          (by ring_nf; simp [Complex.I_sq])
          (by ring_nf; simp [Complex.I_sq]; norm_num)
          (by
            dsimp [a, t, lam1]
            field_simp [ht, hωne, Complex.I_ne_zero]
            ring_nf
            simp [Complex.I_sq])
          (by
            dsimp [a, t, lam2]
            field_simp [ht, hωne, Complex.I_ne_zero]
            ring_nf
            simp [Complex.I_sq]
            ring)
          (by
            dsimp [a, t, lam1]
            field_simp [ht, hωne, Complex.I_ne_zero]
            ring_nf)
          (by
            dsimp [a, t, lam2]
            field_simp [ht, hωne, Complex.I_ne_zero]
            ring_nf)
        have he6 : matPlaneAction a (-1) 1 a = matTypeVII a := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        exact complexBianchiClass_of_equiv ((eD.trans eVII).trans (bianchi3EquivOfEq _ _ he6))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ⟨LieEquiv.refl⟩⟩)))))

/-- Helper: classify a complex diagonal `Bianchi3 ℂ (Matrix.diagonal d)`. -/
private theorem complex_diagonal_classify (d : Fin 3 → ℂ)
    (hd : IsJacobiMatrix (Matrix.diagonal d)) :
    ComplexBianchiClass (Bianchi3 ℂ (Matrix.diagonal d) hd) := by
  have hnorm3 : ∀ (x y z : ℂ), x ≠ 0 → y ≠ 0 → z ≠ 0 →
      ComplexBianchiClass (Bianchi3 ℂ (Matrix.diagonal ![x, y, z])
        (isJacobiMatrix_diagonal ![x, y, z])) := by
    intro x y z hx hy hz
    obtain ⟨rx, hrx⟩ := IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 2)
    obtain ⟨ry, hry⟩ := IsAlgClosed.exists_pow_nat_eq y (by norm_num : 0 < 2)
    obtain ⟨rz, hrz⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
    have hrxne : rx ≠ 0 := fun h ↦ hx (by rw [← hrx, h]; ring)
    have hryne : ry ≠ 0 := fun h ↦ hy (by rw [← hry, h]; ring)
    have hrzne : rz ≠ 0 := fun h ↦ hz (by rw [← hrz, h]; ring)
    let a := ry * rz
    let b := rz * rx
    let c := rx * ry
    obtain ⟨es⟩ := diagonal_scale_lieEquiv (K := ℂ)
      (isJacobiMatrix_diagonal ![x, y, z]) (isJacobiMatrix_diagonal ![1, 1, 1])
      a b c (mul_ne_zero hryne hrzne) (mul_ne_zero hrzne hrxne) (mul_ne_zero hrxne hryne)
      (by simp only [Matrix.cons_val_zero]; dsimp [a, b, c]; rw [← hrx]; ring)
      (by simp only [Matrix.cons_val_one]; dsimp [a, b, c]; rw [← hry]; ring)
      (by simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; dsimp [a, b, c];
          rw [← hrz]; ring)
    have h : Matrix.diagonal ![(1 : ℂ), 1, 1] = matSO3 ℂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matSO3_def]
    exact complexBianchiClass_of_equiv (es.trans (bianchi3EquivOfEq _ _ h))
      (Or.inr (Or.inr (Or.inl ⟨LieEquiv.refl⟩)))
  have h1nz : ∀ (x : ℂ), x ≠ 0 →
      ComplexBianchiClass (Bianchi3 ℂ (Matrix.diagonal ![x, 0, 0])
        (isJacobiMatrix_diagonal ![x, 0, 0])) := by
    intro x hx
    obtain ⟨es⟩ := diagonal_scale_lieEquiv (K := ℂ)
      (isJacobiMatrix_diagonal ![x, 0, 0]) (isJacobiMatrix_diagonal ![1, 0, 0])
      x⁻¹ 1 1 (inv_ne_zero hx) one_ne_zero one_ne_zero
      (by simp [inv_mul_cancel₀ hx]) (by simp) (by simp)
    have h : Matrix.diagonal ![(1 : ℂ), 0, 0] = matHeis ℂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact complexBianchiClass_of_equiv (es.trans (bianchi3EquivOfEq _ _ h))
      (Or.inr (Or.inl ⟨LieEquiv.refl⟩))
  have h2nz : ∀ (y z : ℂ), y ≠ 0 → z ≠ 0 →
      ComplexBianchiClass (Bianchi3 ℂ (Matrix.diagonal ![0, y, z])
        (isJacobiMatrix_diagonal ![0, y, z])) := by
    intro y z _ _
    have h : Matrix.diagonal ![0, y, z] = matPlaneAction 0 (-y) z 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact complexBianchiClass_of_equiv (bianchi3EquivOfEq _ _ h)
      (complex_planeAction_classify 0 (-y) z 0)
  have hdeq : Matrix.diagonal d = Matrix.diagonal ![d 0, d 1, d 2] := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; fin_cases i <;> rfl
    · simp only [Matrix.diagonal_apply_ne _ hij]
  refine complexBianchiClass_of_equiv (bianchi3EquivOfEq hd (isJacobiMatrix_diagonal _) hdeq) ?_
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0
  · rw [h0, h1, h2]
    have h : Matrix.diagonal ![(0 : ℂ), 0, 0] = matAbelian ℂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matAbelian_def]
    exact Or.inl ⟨bianchi3EquivOfEq _ _ h⟩
  · rw [h0, h1]
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv 0 0 (d 2)
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    obtain ⟨ec2⟩ := diagonal_cycle_lieEquiv 0 (d 2) 0
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact complexBianchiClass_of_equiv (ec.trans ec2) (h1nz (d 2) h2)
  · rw [h0, h2]
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv 0 (d 1) 0
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact complexBianchiClass_of_equiv ec (h1nz (d 1) h1)
  · rw [h0]; exact h2nz (d 1) (d 2) h1 h2
  · rw [h1, h2]; exact h1nz (d 0) h0
  · rw [h1]
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv (d 0) 0 (d 2)
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact complexBianchiClass_of_equiv ec (h2nz (d 2) (d 0) h2 h0)
  · rw [h2]
    obtain ⟨ec⟩ := diagonal_cycle_lieEquiv (d 0) (d 1) 0
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    obtain ⟨ec2⟩ := diagonal_cycle_lieEquiv (d 1) 0 (d 0)
      (isJacobiMatrix_diagonal _) (isJacobiMatrix_diagonal _)
    exact complexBianchiClass_of_equiv (ec.trans ec2) (h2nz (d 0) (d 1) h0 h1)
  · exact hnorm3 (d 0) (d 1) (d 2) h0 h1 h2

/-- **Bianchi classification over `ℂ`** (Section 2, `main.tex:211-227`):
every 3-dimensional complex Lie algebra `L` (`Module.finrank ℂ L = 3`) is Lie-isomorphic to one of
the six complex Bianchi Lie algebras `B31`, `B32`, `B33`, `B34`, `B35`, or `B36 a`. -/
theorem exists_lieEquiv_complexBianchi (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 3) : ComplexBianchiClass L := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_eq_succ hdim
  let b : Module.Basis (Fin 3) ℂ L :=
    (Module.finBasis ℂ L).reindex (finCongr hdim)
  obtain ⟨S, hS, e⟩ := lieEquivBianchi3OfBasis b
  refine complexBianchiClass_of_equiv e ?_
  by_cases hsk : skewVec S = 0
  · obtain ⟨d, hd, ⟨ed⟩⟩ := exists_diagonal_of_skewVec_eq_zero hS hsk
    exact complexBianchiClass_of_equiv ed (complex_diagonal_classify d hd)
  · obtain ⟨p, q, r, s, ⟨ep⟩⟩ := exists_planeAction_of_skewVec_ne_zero hS hsk
    exact complexBianchiClass_of_equiv ep (complex_planeAction_classify p q r s)

end ComplexClassification

end Papers.arxiv_2410_10536
