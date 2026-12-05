module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kaptsov, "Symmetries of linear and
   nonlinear partial differential equations", arXiv:2405.17973 (v1),
   https://arxiv.org/abs/2405.17973v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_17973/README.md.
-/

public import Papers.arxiv_2405_17973.PhysicalSymmetries

/-!
# Counterexamples for Source Discrepancies

This module provides compiling, standard-Lean-axioms counterexamples for the two minor
discrepancies in `main.tex` (`arXiv:2405.17973v1`) logged in
`Papers/arxiv_2405_17973/README.md#formalization-notes`:

1. **Definition 2 (line 131), Proposition 3 (lines 137–140), and Corollary (line 159)**:
   Definition 2 adds the side remark "It is assumed that $S$ is not a polynomial in $L$"
   (`IsNonPolyOperatorSymmetry`). With that strict exclusion, the set of non-polynomial operator
   symmetries contains neither `0` nor `1` (so it cannot form an `ℝ`-subalgebra or Lie
   subalgebra) and is not closed under linear combinations `b₁ S₁ + b₂ S₂`, products `S₁ * S₂`,
   or commutators `[S₁, S₂]`, even on pairs of distinct non-polynomial operator symmetries.
2. **Composed hodograph symmetry display (line 223)**:
   In the second-order transformation display on line 223, the rotation coefficient in `\hat{y}`
   is written as `c_1` instead of `b_1`. Whenever `b_1 ≠ c_1`, that asymmetric map
   (`hodographSecondOrderAsymmetric`) fails to preserve solutions of the linear hodograph
   system (9), as witnessed on the non-degenerate solution `(quadSoundSpeed,
   quadHodographMap)`, whereas the repaired composition `hodographSecondOrderLSymmetry` (using
   `b_1` in both components) preserves solutions.

## Main declarations

* `Papers.arxiv_2405_17973.isNonPolyOperatorSymmetry_not_zero`,
  `Papers.arxiv_2405_17973.isNonPolyOperatorSymmetry_not_one`: exclusion of `0` and `1`.
* `Papers.arxiv_2405_17973.exists_nonPolyOperatorSymmetry_add_polynomial`,
  `Papers.arxiv_2405_17973.exists_nonPolyOperatorSymmetry_mul_polynomial`,
  `Papers.arxiv_2405_17973.exists_nonPolyOperatorSymmetry_commutator_polynomial`: failure of
  closure under sums, products, and commutators for `IsNonPolyOperatorSymmetry`.
* `Papers.arxiv_2405_17973.hodographSecondOrderAsymmetric`: literal line-223 formula.
* `Papers.arxiv_2405_17973.hodographSecondOrderAsymmetric_not_solution`: counterexample showing
  that the literal line-223 formula with `c₁ ≠ b₁` fails to map solutions of (9) to solutions.

## Source correspondence

* `main.tex` (`arXiv:2405.17973v1`), lines 131, 137–159, and
  218–226.

## Formalization notes

* See `Papers/arxiv_2405_17973/README.md#formalization-notes`.
-/

public noncomputable section

open Finset TopologicalSpace
open scoped ContDiff

namespace Papers.arxiv_2405_17973

section Definition2Errata

/-- Neither `0` nor `1` satisfies `IsNonPolyOperatorSymmetry L`, because both are polynomials in
`L`. -/
theorem isNonPolyOperatorSymmetry_not_zero {n m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (L : MatrixDiffOp Ω m) :
    ¬ IsNonPolyOperatorSymmetry L 0 := by
  rw [isNonPolyOperatorSymmetry_iff, isPolynomialIn_iff]
  rintro ⟨_, hnot⟩
  exact hnot ⟨0, by simp⟩

/-- `1` is a polynomial in `L` and therefore does not satisfy `IsNonPolyOperatorSymmetry L`. -/
theorem isNonPolyOperatorSymmetry_not_one {n m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (L : MatrixDiffOp Ω m) :
    ¬ IsNonPolyOperatorSymmetry L 1 := by
  rw [isNonPolyOperatorSymmetry_iff, isPolynomialIn_iff]
  rintro ⟨_, hnot⟩
  exact hnot ⟨1, by simp⟩

private def dxOp : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 :=
  matrixMonomialDiffOp ⊤ (Pi.single idx0 1) 1

private def dyOp : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 :=
  matrixMonomialDiffOp ⊤ (Pi.single idx1 1) 1

private def dxxOp : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 :=
  dxOp * dxOp

private def yDxxOp : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 :=
  matrixMonomialDiffOp ⊤ 0 (Matrix.of ![![coordSmoothMap ⊤ idx1]]) * dxxOp

private theorem dxOp_apply (u : Fin 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ) :
    dxOp.apply u 0 = partialDeriv ⊤ idx0 (u 0) := by
  rw [dxOp, matrixMonomialDiffOp_apply]
  simp [multiIndexPartialDeriv_single]

private theorem dyOp_apply (u : Fin 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ) :
    dyOp.apply u 0 = partialDeriv ⊤ idx1 (u 0) := by
  rw [dyOp, matrixMonomialDiffOp_apply]
  simp [multiIndexPartialDeriv_single]

private theorem dxxOp_apply (u : Fin 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ) :
    dxxOp.apply u 0 = partialDeriv ⊤ idx0 (partialDeriv ⊤ idx0 (u 0)) := by
  rw [dxxOp, MatrixDiffOp.apply_mul, dxOp_apply, dxOp_apply]

private theorem yDxxOp_apply (u : Fin 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ) :
    yDxxOp.apply u 0 = coordSmoothMap ⊤ idx1 * dxxOp.apply u 0 := by
  rw [yDxxOp, MatrixDiffOp.apply_mul, matrixMonomialDiffOp_apply]
  simp [multiIndexPartialDeriv_zero]

private theorem dxOp_comm_dyOp : dxOp * dyOp = dyOp * dxOp := by
  ext u i : 2
  obtain rfl : i = 0 := Fin.eq_zero i
  simp only [MatrixDiffOp.apply_mul]
  rw [dxOp_apply, dyOp_apply, dyOp_apply, dxOp_apply]
  have hc := LinearMap.congr_fun
    (partialDeriv_comm (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) idx0 idx1) (u 0)
  exact hc

private theorem aeval_apply_of_apply_eq_zero {n m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (L : MatrixDiffOp Ω m) {u : Fin m → SmoothMap Ω ℝ} (hu : L.apply u = 0)
    (p : Polynomial ℝ) :
    (Polynomial.aeval L p).apply u = p.coeff 0 • u := by
  rw [Polynomial.aeval_eq_sum_range]
  have hpow : ∀ k : ℕ, 0 < k → (L ^ k).apply u = 0 := by
    intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ, MatrixDiffOp.apply_mul, hu, MatrixDiffOp.apply_map_zero]
  rw [MatrixDiffOp.apply_sum]
  rw [Finset.sum_eq_single 0]
  · simp [pow_zero]
  · intro k _ hk
    rw [MatrixDiffOp.apply_smul, hpow k (Nat.pos_of_ne_zero hk), smul_zero]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim

private theorem not_isPolynomialIn_dxOp_dyOp : ¬ IsPolynomialIn dxOp dyOp := by
  rw [isPolynomialIn_iff]
  rintro ⟨p, hp⟩
  let uY : Fin 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ :=
    fun _ ↦ coordSmoothMap ⊤ idx1
  have hdx : dxOp.apply uY = 0 := by
    ext i : 1
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [dxOp_apply]
    simp [uY, idx0_def, idx1_def]
  have happ := congrArg
    (fun D : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 ↦
      D.apply uY 0 ⟨0, Set.mem_univ 0⟩)
    hp
  rw [aeval_apply_of_apply_eq_zero dxOp hdx p] at happ
  have hlhs : (p.coeff 0 • uY) 0 ⟨0, Set.mem_univ 0⟩ = 0 := by
    simp [uY]
  have hrhs : dyOp.apply uY 0 ⟨0, Set.mem_univ 0⟩ = 1 := by
    rw [dyOp_apply]
    simp [uY]
  linarith

private theorem isNonPolyOperatorSymmetry_dxOp_dyOp :
    IsNonPolyOperatorSymmetry dxOp dyOp := by
  rw [isNonPolyOperatorSymmetry_iff, isOperatorSymmetry_iff]
  exact ⟨⟨dyOp, dxOp_comm_dyOp⟩, not_isPolynomialIn_dxOp_dyOp⟩

/-- **Failure of Proposition 3 (linear combination)** under Definition 2's non-polynomial
restriction (line 131): there exist distinct operators `S₁ ≠ S₂` both satisfying
`IsNonPolyOperatorSymmetry L Sᵢ` whose sum `S₁ + S₂` is a polynomial in `L` and therefore fails
`IsNonPolyOperatorSymmetry L (S₁ + S₂)`. -/
theorem exists_nonPolyOperatorSymmetry_add_polynomial :
    ∃ (n m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin n))) (L S₁ S₂ : MatrixDiffOp Ω m),
      S₁ ≠ S₂ ∧
      IsNonPolyOperatorSymmetry L S₁ ∧
      IsNonPolyOperatorSymmetry L S₂ ∧
      ¬ IsNonPolyOperatorSymmetry L (S₁ + S₂) := by
  refine ⟨2, 1, (⊤ : Opens (EuclideanSpace ℝ (Fin 2))), dxOp, dyOp, dxOp - dyOp, ?_,
    isNonPolyOperatorSymmetry_dxOp_dyOp, ?_, ?_⟩
  · intro heq
    have h1 : dyOp + dyOp = dxOp := by
      calc
        dyOp + dyOp = (dxOp - dyOp) + dyOp := by rw [← heq]
        _ = dxOp := sub_add_cancel dxOp dyOp
    have h2 : (2 : ℝ) • dyOp = dxOp := by
      rw [two_smul]
      exact h1
    have hdy : Polynomial.aeval dxOp (Polynomial.C (2⁻¹ : ℝ) * Polynomial.X) = dyOp := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← h2, Algebra.smul_def, ← mul_assoc,
        ← map_mul]
      norm_num
    exact not_isPolynomialIn_dxOp_dyOp
      ((isPolynomialIn_iff dxOp dyOp).mpr ⟨Polynomial.C (2⁻¹ : ℝ) * Polynomial.X, hdy⟩)
  · rw [isNonPolyOperatorSymmetry_iff, isOperatorSymmetry_iff, isPolynomialIn_iff]
    refine ⟨⟨dxOp - dyOp, ?_⟩, ?_⟩
    · calc
        dxOp * (dxOp - dyOp) = dxOp * dxOp - dxOp * dyOp := mul_sub _ _ _
        _ = dxOp * dxOp - dyOp * dxOp := by rw [dxOp_comm_dyOp]
        _ = (dxOp - dyOp) * dxOp := (sub_mul _ _ _).symm
    · rintro ⟨p, hp⟩
      have hdy : Polynomial.aeval dxOp (Polynomial.X - p) = dyOp := by
        rw [map_sub, Polynomial.aeval_X, hp]
        abel
      exact not_isPolynomialIn_dxOp_dyOp
        ((isPolynomialIn_iff dxOp dyOp).mpr ⟨Polynomial.X - p, hdy⟩)
  · rw [isNonPolyOperatorSymmetry_iff, isPolynomialIn_iff]
    intro ⟨_, hnot⟩
    exact hnot ⟨Polynomial.X, by simp⟩

private theorem dxxOp_comm_dyOp : dxxOp * dyOp = dyOp * dxxOp := by
  calc
    dxxOp * dyOp = dxOp * (dxOp * dyOp) := mul_assoc dxOp dxOp dyOp
    _ = dxOp * (dyOp * dxOp) := by rw [dxOp_comm_dyOp]
    _ = (dxOp * dyOp) * dxOp := (mul_assoc dxOp dyOp dxOp).symm
    _ = (dyOp * dxOp) * dxOp := by rw [dxOp_comm_dyOp]
    _ = dyOp * dxxOp := mul_assoc dyOp dxOp dxOp

private theorem dxxOp_comm_yDxxOp : dxxOp * yDxxOp = yDxxOp * dxxOp := by
  ext u i : 2
  obtain rfl : i = 0 := Fin.eq_zero i
  have hleib : ∀ f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ,
      partialDeriv ⊤ idx0 (coordSmoothMap ⊤ idx1 * f) =
        coordSmoothMap ⊤ idx1 * partialDeriv ⊤ idx0 f := by
    intro f
    have h := (partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0).leibniz
      (coordSmoothMap ⊤ idx1) f
    have h0 : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0
        (coordSmoothMap ⊤ idx1) = 0 := by
      simp [idx0_def, idx1_def]
    simpa only [smul_eq_mul, h0, mul_zero, add_zero] using h
  simp only [MatrixDiffOp.apply_mul]
  rw [dxxOp_apply, yDxxOp_apply, hleib, hleib, yDxxOp_apply, dxxOp_apply, dxxOp_apply,
    dxxOp_apply]

private theorem not_isPolynomialIn_dxxOp_dyOp : ¬ IsPolynomialIn dxxOp dyOp := by
  rw [isPolynomialIn_iff]
  rintro ⟨p, hp⟩
  let uY : Fin 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ :=
    fun _ ↦ coordSmoothMap ⊤ idx1
  have hdxx : dxxOp.apply uY = 0 := by
    ext i : 1
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [dxxOp_apply]
    simp [uY, idx0_def, idx1_def]
  have happ := congrArg
    (fun D : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 ↦
      D.apply uY 0 ⟨0, Set.mem_univ 0⟩)
    hp
  rw [aeval_apply_of_apply_eq_zero dxxOp hdxx p] at happ
  have hlhs : (p.coeff 0 • uY) 0 ⟨0, Set.mem_univ 0⟩ = 0 := by simp [uY]
  have hrhs : dyOp.apply uY 0 ⟨0, Set.mem_univ 0⟩ = 1 := by
    rw [dyOp_apply]
    simp [uY]
  linarith

private theorem not_isPolynomialIn_dxxOp_yDxxOp : ¬ IsPolynomialIn dxxOp yDxxOp := by
  rw [isPolynomialIn_iff]
  rintro ⟨p, hp⟩
  let xFun : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ := coordSmoothMap ⊤ idx0
  let uX2 : Fin 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ := fun _ ↦ xFun ^ 2
  let twoSM : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ := 2
  let twoVec : Fin 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ := fun _ ↦ twoSM
  have hleib : ∀ f g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ,
      partialDeriv ⊤ idx0 (f * g) = f * partialDeriv ⊤ idx0 g +
        partialDeriv ⊤ idx0 f * g := fun f g ↦ by
    have h := (partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0).leibniz f g
    simpa only [smul_eq_mul, mul_comm g, add_comm] using h
  have hd1 : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0 (xFun ^ 2) = 2 * xFun := by
    rw [sq, hleib]
    simp [xFun, two_mul]
  have h1_const : (1 : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ) =
      SmoothMap.const 1 := by
    ext q; simp
  have h2_eq : twoSM = 1 + 1 := (one_add_one_eq_two).symm
  have hd2_const :
      partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0 twoSM = 0 := by
    rw [h2_eq, map_add, h1_const, partialDeriv_const, add_zero]
  have hd2 : dxxOp.apply uX2 = twoVec := by
    ext i : 1
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [dxxOp_apply]
    change partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0
      (partialDeriv ⊤ idx0 (xFun ^ 2)) = twoSM
    rw [hd1, hleib, hd2_const]
    simp [xFun, twoSM]
  have hd4 : dxxOp.apply (dxxOp.apply uX2) = 0 := by
    ext i : 1
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [dxxOp_apply, hd2]
    change partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0
      (partialDeriv ⊤ idx0 twoSM) = 0
    rw [hd2_const, map_zero]
  have hpow2 : ∀ k : ℕ, 2 ≤ k → (dxxOp ^ k).apply uX2 = 0 := by
    intro k hk
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk
    subst hr
    rw [pow_add, pow_two, MatrixDiffOp.apply_mul, MatrixDiffOp.apply_mul, hd4,
      MatrixDiffOp.apply_map_zero]
  have haeval : (Polynomial.aeval dxxOp p).apply uX2 =
      p.coeff 0 • uX2 + p.coeff 1 • twoVec := by
    rw [Polynomial.aeval_eq_sum_range, MatrixDiffOp.apply_sum]
    have hsum : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (p.coeff k • dxxOp ^ k).apply uX2) =
          (if 0 < N then p.coeff 0 • uX2 else 0) +
          (if 1 < N then p.coeff 1 • twoVec else 0) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, MatrixDiffOp.apply_smul]
        rcases lt_trichotomy n 1 with hn0 | rfl | hn1
        · have hn : n = 0 := Nat.lt_one_iff.mp hn0
          subst hn
          simp [pow_zero]
        · simp [pow_one, hd2]
        · have h0 : 0 < n := Nat.zero_lt_of_lt hn1
          have h2le : 2 ≤ n := hn1
          simp [h0, hn1, Nat.succ_pos n, hpow2 n h2le]
    have hsumN := hsum (p.natDegree + 1)
    by_cases hdeg : 0 < p.natDegree
    · simpa [Nat.succ_pos, hdeg] using hsumN
    · have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
      have hc1 : p.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simpa [Nat.succ_pos, hdeg, hc1] using hsumN
  let pt0 : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) := ⟨vec2 0 0, Set.mem_univ _⟩
  let pt1 : (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) := ⟨vec2 0 1, Set.mem_univ _⟩
  have hev0 := congrArg
    (fun D : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 ↦ D.apply uX2 0 pt0) hp
  have hev1 := congrArg
    (fun D : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 ↦ D.apply uX2 0 pt1) hp
  rw [haeval] at hev0 hev1
  have h2pt0 : twoSM pt0 = 2 := by
    rw [h2_eq]; simp; norm_num
  have h2pt1 : twoSM pt1 = 2 := by
    rw [h2_eq]; simp; norm_num
  have hrhs0 : yDxxOp.apply uX2 0 pt0 = 0 := by
    rw [yDxxOp_apply, hd2]
    simp [pt0, idx1_def, twoVec]
  have hrhs1 : yDxxOp.apply uX2 0 pt1 = 2 := by
    rw [yDxxOp_apply, hd2]
    change coordSmoothMap ⊤ idx1 pt1 * twoSM pt1 = 2
    rw [h2pt1]
    simp [pt1, idx1_def]
  have hlhs0 : (p.coeff 0 • uX2 + p.coeff 1 • twoVec) 0 pt0 = 2 * p.coeff 1 := by
    simp [-mul_eq_zero, uX2, xFun, twoVec, pt0, h2pt0, sq, mul_comm]
  have hlhs1 : (p.coeff 0 • uX2 + p.coeff 1 • twoVec) 0 pt1 = 2 * p.coeff 1 := by
    simp [-mul_eq_zero, uX2, xFun, twoVec, pt1, h2pt1, sq, mul_comm]
  linarith

/-- **Failure of Proposition 3 (commutator)** under Definition 2's non-polynomial restriction
(line 131): there exist distinct non-polynomial operator symmetries `S₁ ≠ S₂` of `L = ∂_x²`
(`dxxOp`), namely `S₁ = ∂_y` and `S₂ = y ∂_x²`, whose commutator `S₁ * S₂ - S₂ * S₁` equals
`L` and hence fails `IsNonPolyOperatorSymmetry L (S₁ * S₂ - S₂ * S₁)`. -/
theorem exists_nonPolyOperatorSymmetry_commutator_polynomial :
    ∃ (n m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin n))) (L S₁ S₂ : MatrixDiffOp Ω m),
      S₁ ≠ S₂ ∧
      IsNonPolyOperatorSymmetry L S₁ ∧
      IsNonPolyOperatorSymmetry L S₂ ∧
      ¬ IsNonPolyOperatorSymmetry L (S₁ * S₂ - S₂ * S₁) := by
  refine ⟨2, 1, (⊤ : Opens (EuclideanSpace ℝ (Fin 2))), dxxOp, dyOp, yDxxOp, ?_, ?_, ?_, ?_⟩
  · intro heq
    let uY : Fin 1 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℝ :=
      fun _ ↦ coordSmoothMap ⊤ idx1
    have h1 : dyOp.apply uY 0 ⟨0, Set.mem_univ 0⟩ = 1 := by
      rw [dyOp_apply]; simp [uY]
    have h2 : yDxxOp.apply uY 0 ⟨0, Set.mem_univ 0⟩ = 0 := by
      rw [yDxxOp_apply, dxxOp_apply]
      simp [uY, idx0_def, idx1_def]
    have h12 : dyOp.apply uY 0 ⟨0, Set.mem_univ 0⟩ =
        yDxxOp.apply uY 0 ⟨0, Set.mem_univ 0⟩ :=
      congrArg
        (fun D : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 ↦
          D.apply uY 0 ⟨0, Set.mem_univ 0⟩)
        heq
    linarith
  · rw [isNonPolyOperatorSymmetry_iff, isOperatorSymmetry_iff]
    exact ⟨⟨dyOp, dxxOp_comm_dyOp⟩, not_isPolynomialIn_dxxOp_dyOp⟩
  · rw [isNonPolyOperatorSymmetry_iff, isOperatorSymmetry_iff]
    exact ⟨⟨yDxxOp, dxxOp_comm_yDxxOp⟩, not_isPolynomialIn_dxxOp_yDxxOp⟩
  · have hcomm : dyOp * yDxxOp - yDxxOp * dyOp = dxxOp := by
      ext u i : 2
      obtain rfl : i = 0 := Fin.eq_zero i
      simp only [MatrixDiffOp.apply_sub, MatrixDiffOp.apply_mul, Pi.sub_apply]
      rw [dyOp_apply, yDxxOp_apply, yDxxOp_apply,
        show dyOp.apply u = fun k ↦ partialDeriv ⊤ idx1 (u k) from
          funext fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; exact dyOp_apply u]
      have hleib := (partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1).leibniz
        (coordSmoothMap ⊤ idx1) (dxxOp.apply u 0)
      have h1 : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1
          (coordSmoothMap ⊤ idx1) = 1 := by
        simp
      have hsw : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1 (dxxOp.apply u 0) =
          dxxOp.apply (fun k ↦ partialDeriv ⊤ idx1 (u k)) 0 := by
        rw [dxxOp_apply, dxxOp_apply]
        have hc1 := LinearMap.congr_fun
          (partialDeriv_comm (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) idx1 idx0)
          (partialDeriv ⊤ idx0 (u 0))
        have hc2 := LinearMap.congr_fun
          (partialDeriv_comm (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) idx1 idx0) (u 0)
        change partialDeriv ⊤ idx1 (partialDeriv ⊤ idx0 (partialDeriv ⊤ idx0 (u 0))) =
          partialDeriv ⊤ idx0 (partialDeriv ⊤ idx1 (partialDeriv ⊤ idx0 (u 0))) at hc1
        change partialDeriv ⊤ idx1 (partialDeriv ⊤ idx0 (u 0)) =
          partialDeriv ⊤ idx0 (partialDeriv ⊤ idx1 (u 0)) at hc2
        rw [hc1, hc2]
      have hleib' :
          partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1
              (coordSmoothMap ⊤ idx1 * dxxOp.apply u 0) =
            coordSmoothMap ⊤ idx1 *
              dxxOp.apply (fun k ↦ partialDeriv ⊤ idx1 (u k)) 0 +
            dxxOp.apply u 0 := by
        simpa only [smul_eq_mul, h1, mul_one, hsw, add_comm] using hleib
      rw [hleib']
      ring
    rw [hcomm, isNonPolyOperatorSymmetry_iff, isPolynomialIn_iff]
    intro ⟨_, hnot⟩
    exact hnot ⟨Polynomial.X, by simp⟩

private def diagDxOp2 : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 2 :=
  matrixMonomialDiffOp ⊤ (Pi.single 0 1) 1

private def swapOp2 : MatrixDiffOp (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 2 :=
  matrixMonomialDiffOp ⊤ 0 (Matrix.of ![![0, 1], ![1, 0]])

private theorem diagDxOp2_apply (u : Fin 2 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ)
    (i : Fin 2) :
    diagDxOp2.apply u i = partialDeriv ⊤ 0 (u i) := by
  rw [diagDxOp2, matrixMonomialDiffOp_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [multiIndexPartialDeriv_single, Matrix.one_apply]

private theorem swapOp2_apply_zero
    (u : Fin 2 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ) :
    swapOp2.apply u 0 = u 1 := by
  rw [swapOp2, matrixMonomialDiffOp_apply]
  simp [multiIndexPartialDeriv_zero, Fin.sum_univ_two]

private theorem swapOp2_apply_one
    (u : Fin 2 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ) :
    swapOp2.apply u 1 = u 0 := by
  rw [swapOp2, matrixMonomialDiffOp_apply]
  simp [multiIndexPartialDeriv_zero, Fin.sum_univ_two]

private theorem diagDxOp2_comm_swapOp2 : diagDxOp2 * swapOp2 = swapOp2 * diagDxOp2 := by
  ext u i : 2
  fin_cases i <;> dsimp only
  · simp [MatrixDiffOp.apply_mul, diagDxOp2_apply, swapOp2_apply_zero]
  · simp [MatrixDiffOp.apply_mul, diagDxOp2_apply, swapOp2_apply_one]

private theorem swapOp2_mul_swapOp2 : swapOp2 * swapOp2 = 1 := by
  ext u i : 2
  fin_cases i <;> dsimp only
  · simp [MatrixDiffOp.apply_mul, swapOp2_apply_zero, swapOp2_apply_one]
  · simp [MatrixDiffOp.apply_mul, swapOp2_apply_zero, swapOp2_apply_one]

private theorem aeval_diagDxOp2_apply_one (p : Polynomial ℝ)
    (f : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ) :
    (Polynomial.aeval diagDxOp2 p).apply (fun i : Fin 2 ↦ if i = 0 then f else 0) 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range, MatrixDiffOp.apply_sum]
  have hpow : ∀ k : ℕ, ((diagDxOp2 ^ k).apply (fun i : Fin 2 ↦ if i = 0 then f else 0)) 1 = 0 := by
    intro k
    induction k with
    | zero => simp [pow_zero]
    | succ k ih =>
      rw [pow_succ', MatrixDiffOp.apply_mul, diagDxOp2_apply, ih, map_zero]
  simp [MatrixDiffOp.apply_smul, hpow]

/-- **Failure of Proposition 3 (product)** under Definition 2's non-polynomial restriction
(line 131): for `L = ∂_x I₂` on `ℝ`, the distinct non-polynomial operator symmetries `S₁ = swap`
and `S₂ = swap * L` satisfy `S₁ * S₂ = L`, which is a polynomial in `L`. -/
theorem exists_nonPolyOperatorSymmetry_mul_polynomial :
    ∃ (n m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin n))) (L S₁ S₂ : MatrixDiffOp Ω m),
      S₁ ≠ S₂ ∧
      IsNonPolyOperatorSymmetry L S₁ ∧
      IsNonPolyOperatorSymmetry L S₂ ∧
      ¬ IsNonPolyOperatorSymmetry L (S₁ * S₂) := by
  refine ⟨1, 2, (⊤ : Opens (EuclideanSpace ℝ (Fin 1))), diagDxOp2, swapOp2, swapOp2 * diagDxOp2,
    ?_, ?_, ?_, ?_⟩
  · intro heq
    let uX : Fin 2 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ :=
      fun i ↦ if i = 0 then coordSmoothMap ⊤ 0 else 0
    have h1 : swapOp2.apply uX 1 ⟨0, Set.mem_univ 0⟩ = 0 := by
      simp [swapOp2_apply_one, uX]
    have h2 : (swapOp2 * diagDxOp2).apply uX 1 ⟨0, Set.mem_univ 0⟩ = 1 := by
      rw [MatrixDiffOp.apply_mul, swapOp2_apply_one, diagDxOp2_apply]
      simp [uX]
    have h12 : swapOp2.apply uX 1 ⟨0, Set.mem_univ 0⟩ =
        (swapOp2 * diagDxOp2).apply uX 1 ⟨0, Set.mem_univ 0⟩ :=
      congrArg (fun D : MatrixDiffOp _ 2 ↦ D.apply uX 1 ⟨0, Set.mem_univ 0⟩) heq
    linarith
  · rw [isNonPolyOperatorSymmetry_iff, isOperatorSymmetry_iff, isPolynomialIn_iff]
    refine ⟨⟨swapOp2, diagDxOp2_comm_swapOp2⟩, ?_⟩
    rintro ⟨p, hp⟩
    let u1 : Fin 2 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ :=
      fun i ↦ if i = 0 then 1 else 0
    have hlhs : (Polynomial.aeval diagDxOp2 p).apply u1 1 ⟨0, Set.mem_univ 0⟩ = 0 := by
      simpa using congrArg (fun g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ ↦
          g ⟨0, Set.mem_univ 0⟩)
        (aeval_diagDxOp2_apply_one p 1)
    have hrhs : swapOp2.apply u1 1 ⟨0, Set.mem_univ 0⟩ = 1 := by
      simp [swapOp2_apply_one, u1]
    have h12 := congrArg (fun D : MatrixDiffOp _ 2 ↦ D.apply u1 1 ⟨0, Set.mem_univ 0⟩) hp
    linarith
  · rw [isNonPolyOperatorSymmetry_iff, isOperatorSymmetry_iff, isPolynomialIn_iff]
    refine ⟨⟨swapOp2 * diagDxOp2, ?_⟩, ?_⟩
    · calc
        diagDxOp2 * (swapOp2 * diagDxOp2) = (diagDxOp2 * swapOp2) * diagDxOp2 :=
          (mul_assoc _ _ _).symm
        _ = (swapOp2 * diagDxOp2) * diagDxOp2 := by rw [diagDxOp2_comm_swapOp2]
    · rintro ⟨p, hp⟩
      let uX : Fin 2 → SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ :=
        fun i ↦ if i = 0 then coordSmoothMap ⊤ 0 else 0
      have hlhs : (Polynomial.aeval diagDxOp2 p).apply uX 1 ⟨0, Set.mem_univ 0⟩ = 0 := by
        simpa using congrArg (fun g : SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ ↦
            g ⟨0, Set.mem_univ 0⟩)
          (aeval_diagDxOp2_apply_one p (coordSmoothMap ⊤ 0))
      have hrhs : (swapOp2 * diagDxOp2).apply uX 1 ⟨0, Set.mem_univ 0⟩ = 1 := by
        rw [MatrixDiffOp.apply_mul, swapOp2_apply_one, diagDxOp2_apply]
        simp [uX]
      have h12 := congrArg (fun D : MatrixDiffOp _ 2 ↦ D.apply uX 1 ⟨0, Set.mem_univ 0⟩) hp
      linarith
  · have hprod : swapOp2 * (swapOp2 * diagDxOp2) = diagDxOp2 := by
      rw [← mul_assoc, swapOp2_mul_swapOp2, one_mul]
    rw [hprod, isNonPolyOperatorSymmetry_iff, isPolynomialIn_iff]
    intro ⟨_, hnot⟩
    exact hnot ⟨Polynomial.X, by simp⟩

end Definition2Errata

section Line223Erratum

private theorem smoothMap_sq_apply {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (f : SmoothMap Ω ℝ) (p : Ω) : (f ^ 2) p = (f p) ^ 2 := by
  rw [sq, sq]
  simp

private theorem partialDeriv_smul_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (i : Fin n) (c : ℝ) (f : SmoothMap Ω ℝ) :
    partialDeriv Ω i (c • f) = c • partialDeriv Ω i f :=
  (partialDeriv Ω i).toLinearMap.map_smul c f

private theorem partialDeriv_sq_eq {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (i : Fin 2)
    (f : SmoothMap Ω ℝ) :
    partialDeriv Ω i (f ^ 2) = (2 : ℝ) • (f * partialDeriv Ω i f) := by
  have h := (partialDeriv Ω i).leibniz f f
  rw [sq, h]
  ext p
  change (f * partialDeriv Ω i f + f * partialDeriv Ω i f) p =
    ((2 : ℝ) • (f * partialDeriv Ω i f)) p
  simp [two_mul]

private theorem partialDeriv_mul_eq' {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (i : Fin 2)
    (f g : SmoothMap Ω ℝ) :
    partialDeriv Ω i (f * g) = f * partialDeriv Ω i g + g * partialDeriv Ω i f := by
  have h := (partialDeriv Ω i).leibniz f g
  simpa only [smul_eq_mul, add_comm] using h

/-- Literal formula from the unnumbered display on line 223 of
`main.tex`, which writes `c₁` instead of `b₁` as the leading
coefficient of `\hat{y}`. -/
def hodographSecondOrderAsymmetric (Ω_uv : Opens (EuclideanSpace ℝ (Fin 2)))
    (b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : ℝ) (xy : Fin 2 → SmoothMap Ω_uv ℝ) :
    Fin 2 → SmoothMap Ω_uv ℝ :=
  let xyTilde := hodographFourParamSym Ω_uv c₁ c₂ c₃ c₄ xy
  pair2
    (b₁ • (-xyTilde idx1 + vCoord Ω_uv * partialDeriv Ω_uv idx0 (xyTilde idx0) -
        uCoord Ω_uv * partialDeriv Ω_uv idx1 (xyTilde idx0)) +
      b₂ • xyTilde idx0 + SmoothMap.const b₃)
    (c₁ • (xyTilde idx0 + vCoord Ω_uv * partialDeriv Ω_uv idx0 (xyTilde idx1) -
        uCoord Ω_uv * partialDeriv Ω_uv idx1 (xyTilde idx1)) +
      b₂ • xyTilde idx1 + SmoothMap.const b₄)

/-- **Counterexample to the literal line-223 composition formula**: on the non-degenerate solution
`quadHodographMap` of system (9), applying `hodographSecondOrderAsymmetric` with parameters
`(b₁, b₂, b₃, b₄) = (2, 0, 0, 0)` and `(c₁, c₂, c₃, c₄) = (1, 0, 0, 0)` (so `b₁ ≠ c₁`) produces a
field that fails equation (9) at `(u, v) = (1, 1)` (residual `-2 ≠ 0`), whereas the repaired
composition `hodographSecondOrderLSymmetry` preserves solutions. -/
theorem hodographSecondOrderAsymmetric_not_solution :
    ¬ IsLinearPdeSolution (hodographOperator quadSoundSpeed ⊤)
        (hodographSecondOrderAsymmetric ⊤ 2 0 0 0 1 0 0 0 quadHodographMap) := by
  obtain ⟨hx_u, hx_v, hy_u, hy_v⟩ := quadHodographMap_derivs
  have htilde : hodographFourParamSym (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 0 0 0
        quadHodographMap =
      pair2 ((2 : ℝ) • (uCoord ⊤ * vCoord ⊤))
        (uCoord ⊤ ^ 2 + (3 : ℝ) • vCoord ⊤ ^ 2) := by
    ext i p
    fin_cases i
    · change (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx0) p =
        (pair2 ((2 : ℝ) • (uCoord ⊤ * vCoord ⊤))
          (uCoord ⊤ ^ 2 + (3 : ℝ) • vCoord ⊤ ^ 2) idx0) p
      rw [hodographFourParamSym_apply_zero, pair2_zero, hx_u, hx_v]
      simp [uCoord_apply, vCoord_apply]
      ring
    · change (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx1) p =
        (pair2 ((2 : ℝ) • (uCoord ⊤ * vCoord ⊤))
          (uCoord ⊤ ^ 2 + (3 : ℝ) • vCoord ⊤ ^ 2) idx1) p
      rw [hodographFourParamSym_apply_one, pair2_one, hy_u, hy_v]
      simp [smoothMap_sq_apply, uCoord_apply, vCoord_apply]
      ring
  let xyTilde :=
    hodographFourParamSym (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 0 0 0 quadHodographMap
  have htu : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0 (xyTilde idx0) =
      (2 : ℝ) • vCoord ⊤ := by
    change partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0
      (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx0) = _
    rw [htilde, pair2_zero, partialDeriv_smul_eq, partialDeriv_mul_eq']
    simp
  have htv : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1 (xyTilde idx0) =
      (2 : ℝ) • uCoord ⊤ := by
    change partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1
      (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx0) = _
    rw [htilde, pair2_zero, partialDeriv_smul_eq, partialDeriv_mul_eq']
    simp
  have hsu : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0 (xyTilde idx1) =
      (2 : ℝ) • uCoord ⊤ := by
    change partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0
      (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx1) = _
    rw [htilde, pair2_one, map_add, partialDeriv_smul_eq, partialDeriv_sq_eq, partialDeriv_sq_eq]
    simp
  have hsv : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1 (xyTilde idx1) =
      (6 : ℝ) • vCoord ⊤ := by
    change partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1
      (hodographFourParamSym ⊤ 1 0 0 0 quadHodographMap idx1) = _
    rw [htilde, pair2_one, map_add, partialDeriv_smul_eq, partialDeriv_sq_eq, partialDeriv_sq_eq]
    simp [smul_smul]
    norm_num
  have hasym :
      hodographSecondOrderAsymmetric (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2 0 0 0 1 0 0 0
          quadHodographMap =
        pair2 ((-6 : ℝ) • uCoord ⊤ ^ 2 - (2 : ℝ) • vCoord ⊤ ^ 2)
          ((-2 : ℝ) • (uCoord ⊤ * vCoord ⊤)) := by
    ext i p
    fin_cases i
    · change (hodographSecondOrderAsymmetric ⊤ 2 0 0 0 1 0 0 0 quadHodographMap idx0) p =
        (pair2 ((-6 : ℝ) • uCoord ⊤ ^ 2 - (2 : ℝ) • vCoord ⊤ ^ 2)
          ((-2 : ℝ) • (uCoord ⊤ * vCoord ⊤)) idx0) p
      rw [hodographSecondOrderAsymmetric, pair2_zero, pair2_zero]
      have h1 : xyTilde idx1 p = uCoord ⊤ p ^ 2 + 3 * vCoord ⊤ p ^ 2 := by
        change hodographFourParamSym (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 0 0 0
          quadHodographMap idx1 p = _
        rw [htilde]
        simp [smoothMap_sq_apply]
      change (2 : ℝ) * (-xyTilde idx1 p +
            vCoord ⊤ p * partialDeriv ⊤ idx0 (xyTilde idx0) p -
            uCoord ⊤ p * partialDeriv ⊤ idx1 (xyTilde idx0) p) +
          (0 : ℝ) * xyTilde idx0 p + 0 =
        -6 * (uCoord ⊤ ^ 2) p - 2 * (vCoord ⊤ ^ 2) p
      rw [h1, htu, htv]
      simp [smoothMap_sq_apply, uCoord_apply, vCoord_apply]
      ring
    · change (hodographSecondOrderAsymmetric ⊤ 2 0 0 0 1 0 0 0 quadHodographMap idx1) p =
        (pair2 ((-6 : ℝ) • uCoord ⊤ ^ 2 - (2 : ℝ) • vCoord ⊤ ^ 2)
          ((-2 : ℝ) • (uCoord ⊤ * vCoord ⊤)) idx1) p
      rw [hodographSecondOrderAsymmetric, pair2_one, pair2_one]
      have h0 : xyTilde idx0 p = 2 * (uCoord ⊤ p * vCoord ⊤ p) := by
        change hodographFourParamSym (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 1 0 0 0
          quadHodographMap idx0 p = _
        rw [htilde]
        simp
      change (1 : ℝ) * (xyTilde idx0 p +
            vCoord ⊤ p * partialDeriv ⊤ idx0 (xyTilde idx1) p -
            uCoord ⊤ p * partialDeriv ⊤ idx1 (xyTilde idx1) p) +
          (0 : ℝ) * xyTilde idx1 p + 0 =
        -2 * (uCoord ⊤ p * vCoord ⊤ p)
      rw [h0, hsu, hsv]
      simp [uCoord_apply, vCoord_apply]
      ring
  intro hsol
  rw [isLinearPdeSolution_iff] at hsol
  have h0 : (hodographOperator quadSoundSpeed (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))).apply
      (hodographSecondOrderAsymmetric ⊤ 2 0 0 0 1 0 0 0 quadHodographMap) idx0
      ⟨vec2 1 1, Set.mem_univ _⟩ = 0 := by
    rw [hsol]
    rfl
  rw [hasym, hodographOperator_apply_zero] at h0
  have hd0 : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1
      ((-6 : ℝ) • uCoord ⊤ ^ 2 - (2 : ℝ) • vCoord ⊤ ^ 2) =
      (-4 : ℝ) • vCoord ⊤ := by
    rw [map_sub, partialDeriv_smul_eq, partialDeriv_smul_eq, partialDeriv_sq_eq, partialDeriv_sq_eq]
    simp [smul_smul]
    norm_num
  have hd1 : partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0
      ((-2 : ℝ) • (uCoord ⊤ * vCoord ⊤)) =
      (-2 : ℝ) • vCoord ⊤ := by
    rw [partialDeriv_smul_eq, partialDeriv_mul_eq']
    simp
  change (partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx1
      (pair2 ((-6 : ℝ) • uCoord ⊤ ^ 2 - (2 : ℝ) • vCoord ⊤ ^ 2)
        ((-2 : ℝ) • (uCoord ⊤ * vCoord ⊤)) idx0) -
    partialDeriv (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) idx0
      (pair2 ((-6 : ℝ) • uCoord ⊤ ^ 2 - (2 : ℝ) • vCoord ⊤ ^ 2)
        ((-2 : ℝ) • (uCoord ⊤ * vCoord ⊤)) idx1))
      ⟨vec2 1 1, Set.mem_univ _⟩ = 0 at h0
  rw [pair2_zero, pair2_one, hd0, hd1] at h0
  simp [vCoord_apply] at h0
  norm_num at h0

end Line223Erratum

end Papers.arxiv_2405_17973
