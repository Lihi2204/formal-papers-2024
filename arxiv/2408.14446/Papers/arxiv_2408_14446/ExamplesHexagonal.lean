module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.SimpleUnique

/-!
# Section 5.1: Convex `3 × 3` Hexagonal Algebraic System (`eq_x41`–`eq_x50`)

This module formalizes in Lean with standard axioms Section 5.1 (`6v_perm4.tex:1167-1255`) of
Gorin–Kenyon (`arXiv:2408.14446`):

1. **Symmetry between the two non-simple `3 × 3` hexagonal arrays (`6v_perm4.tex:1170-1172`)**:
   vertical coordinate reversal `y ↦ y.rev`, `v ↦ v.rev`, `ψ ↦ ψ ∘ Fin.rev` sends `r ↦ -r` and
   interchanges `hexArray₁` and `hexArray₂`.
2. **General `3 × 3` hexagonal cross-ratio system (`eq_x41`–`eq_x46`, `6v_perm4.tex:1174-1223`)**:
   in the gauge `φ(0) = 0, φ(1) = 1, ψ(0) = ∞` (with `ψ(1) ≠ 0`), reconstructing `φ(a₁), φ(a₂)` and
   `ψ(b₁), ψ(b₂), ψ(1)` (`eq_x42`, `eq_x43`) in terms of the missing corner cross-ratios `(X, Y)`
   (`eq_x41`), reducing `(eq_x44)` to two bilinear equations, and proving their equivalence (when
   `a₂ ≠ b₁`) to the linear relation `eq_x45` and quadratic equation `eq_x46`.
3. **Equally-spaced `3 × 3` specialization (`a₁ = b₁ = 1/3, a₂ = b₂ = 2/3`, `eq_x47`–`eq_x50`,
   `6v_perm4.tex:1224-1246`)**:
   * Quadratic `X² - X (1 + e^{-r/3}) + 2 e^{-2r/3} - e^{-r} = 0` (`eq_x47`) with strictly positive
     discriminant `(1 - e^{-r/3})² (4 e^{-r/3} + 1)`.
   * Verification that `+ √Disc` (`r > 0`) and `- √Disc` (`r < 0`) in `hexEqualRoot` give the
     unified analytic branch `((1 + t) + (1 - t) √(4 t + 1)) / 2` (`t = e^{-r/3}`), solve
     `IsAlgebraicCrossRatioSolution` and strict cell positivity `eq_x49` on all 7 active cells for
     all `r ≠ 0` with `r ≠ -3 ln 2` (`X ≠ 0`), and at the gauge-degeneracy point `r = -3 ln 2`
     (`X = 0`) lift to the projective solution `(0, 1/4, 1/2, ∞)`, `(∞, -1/2, -1/4, 0)`.
   * Asymptotic `r → 0` rescaling `X = 1 + r X₀` (`eq_x50`): `(hexEqualRoot r - 1) / r` converges
     to `(√5 - 1) / 6 > 0`, the unique positive root of `X₀² + (1/3) X₀ - 1/9 = 0`.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix Set Topology
open scoped OnePoint

namespace Papers.arxiv_2408_14446

/-! ### 1. Three-Step Unit Grids and `r ↦ -r` Vertical Reflection Symmetry (`6v_perm4.tex:1172`) -/

/-- Three-interval `UnitGrid 3` with interior splits `0 < a₁ < a₂ < 1` (`![0, a₁, a₂, 1]`). -/
def threeStepUnitGrid (a₁ a₂ : ℝ) (ha0 : 0 < a₁) (ha12 : a₁ < a₂) (ha21 : a₂ < 1) : UnitGrid 3 where
  toRealGrid :=
    { pts := ![0, a₁, a₂, 1]
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith }
  pts_zero := rfl
  pts_last := rfl

/-- Swapping the second pair `(q₀, q₁) ↦ (q₁, q₀)` inverts `projCrossRatio`. -/
theorem projCrossRatio_swap_second_pair {p₀ p₁ q₀ q₁ : OnePoint ℝ}
    (_h00 : p₀ ≠ q₀) (_h01 : p₀ ≠ q₁) (_h10 : p₁ ≠ q₀) (_h11 : p₁ ≠ q₁) :
    projCrossRatio p₀ p₁ q₁ q₀ = (projCrossRatio p₀ p₁ q₀ q₁)⁻¹ := by
  rw [projCrossRatio_def, projCrossRatio_def, inv_div]

/-- **Vertical reflection symmetry with `r ↦ -r` (`6v_perm4.tex:1172`)**: reversing `y` and `ψ`
transforms `IsAlgebraicCrossRatioSolution r x y I φ ψ` into
`IsAlgebraicCrossRatioSolution (-r) x y.rev (Matrix.of fun u v ↦ I u v.rev) φ (fun j ↦ ψ j.rev)`. -/
theorem isAlgebraicCrossRatioSolution_vrev_iff {k l : ℕ} (r : ℝ)
    (x : RealGrid k) (y : RealGrid l) (I : Matrix (Fin k) (Fin l) Bool)
    (φ : Fin (k + 1) → OnePoint ℝ) (ψ : Fin (l + 1) → OnePoint ℝ) :
    IsAlgebraicCrossRatioSolution (-r) x y.rev (Matrix.of fun u v ↦ I u v.rev)
        φ (fun j ↦ ψ j.rev) ↔
      IsAlgebraicCrossRatioSolution r x y I φ ψ := by
  refine ⟨fun ⟨hne, hp1, hp2⟩ ↦ ⟨fun u v hI ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩,
    fun ⟨hne, hp1, hp2⟩ ↦ ⟨fun u v hI ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩⟩
  · have hIr : (Matrix.of fun u' v' ↦ I u' v'.rev) u v.rev = true := by
      simpa [Matrix.of_apply] using hI
    obtain ⟨h1, h2, h3, h4⟩ := hne u v.rev hIr
    simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] at h1 h2 h3 h4
    exact ⟨h2, h1, h4, h3⟩
  · have h := congrArg Inv.inv (hp1 u)
    rw [← Real.exp_neg, neg_mul_eq_neg_mul, neg_neg, ← Finset.prod_inv_distrib] at h
    rw [h]
    refine (Equiv.prod_comp Fin.revPerm fun w ↦
      (if I u w.rev = true then
        projCrossRatio (φ u.castSucc) (φ u.succ) (ψ w.castSucc.rev) (ψ w.succ.rev)
      else 1)⁻¹).symm.trans (Finset.prod_congr rfl fun v _ ↦ ?_)
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.rev_castSucc, Fin.rev_succ]
    by_cases hIv : I u v = true
    · have hIr : (Matrix.of fun u' v' ↦ I u' v'.rev) u v.rev = true := by
        simpa [Matrix.of_apply] using hIv
      obtain ⟨h1, h2, h3, h4⟩ := hne u v.rev hIr
      simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] at h1 h2 h3 h4
      simp only [hIv, ↓reduceIte]
      rw [projCrossRatio_swap_second_pair h2 h1 h4 h3, inv_inv]
    · simp [hIv]
  · have h := congrArg Inv.inv (hp2 v.rev)
    rw [y.rev_step, Fin.rev_rev, ← Real.exp_neg, neg_mul_eq_neg_mul, neg_neg,
      ← Finset.prod_inv_distrib] at h
    rw [h]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp only [Matrix.of_apply, Fin.rev_rev, Fin.rev_castSucc, Fin.rev_succ]
    by_cases hIv : I u v = true
    · have hIr : (Matrix.of fun u' v' ↦ I u' v'.rev) u v.rev = true := by
        simpa [Matrix.of_apply] using hIv
      obtain ⟨h1, h2, h3, h4⟩ := hne u v.rev hIr
      simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev] at h1 h2 h3 h4
      simp only [hIv, ↓reduceIte]
      rw [projCrossRatio_swap_second_pair h2 h1 h4 h3, inv_inv]
    · simp [hIv]
  · obtain ⟨h1, h2, h3, h4⟩ := hne u v.rev hI
    dsimp only
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact ⟨h2, h1, h4, h3⟩
  · have h := congrArg Inv.inv (hp1 u)
    rw [← Real.exp_neg, ← neg_mul, ← Finset.prod_inv_distrib] at h
    rw [h]
    refine (Equiv.prod_comp Fin.revPerm fun w ↦
      (if I u w = true then
        projCrossRatio (φ u.castSucc) (φ u.succ) (ψ w.castSucc) (ψ w.succ)
      else 1)⁻¹).symm.trans (Finset.prod_congr rfl fun v _ ↦ ?_)
    simp only [Fin.revPerm_apply, Matrix.of_apply, Fin.rev_castSucc, Fin.rev_succ]
    by_cases hIv : I u v.rev = true
    · obtain ⟨h1, h2, h3, h4⟩ := hne u v.rev hIv
      simp only [hIv, ↓reduceIte]
      exact (projCrossRatio_swap_second_pair h1 h2 h3 h4).symm
    · simp [hIv]
  · have h := congrArg Inv.inv (hp2 v.rev)
    rw [← Real.exp_neg, ← neg_mul, ← Finset.prod_inv_distrib] at h
    rw [y.rev_step, h]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp only [Matrix.of_apply, Fin.rev_castSucc, Fin.rev_succ]
    by_cases hIv : I u v.rev = true
    · obtain ⟨h1, h2, h3, h4⟩ := hne u v.rev hIv
      simp only [hIv, ↓reduceIte]
      exact (projCrossRatio_swap_second_pair h1 h2 h3 h4).symm
    · simp [hIv]

/-- Vertical reflection interchanges `hexArray₁` and `hexArray₂` (`6v_perm4.tex:1170-1172`). -/
theorem hexArray₁_vrev_eq_hexArray₂ :
    (Matrix.of fun u v ↦ hexArray₁ u v.rev) = hexArray₂ := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-! ### 2. General `3 × 3` Hexagonal System (`eq_x41`–`eq_x46`, `6v_perm4.tex:1174-1223`) -/

/-- Reconstructed `ψ` values `ψ(b₁), ψ(b₂), ψ(1)` from `(X, Y)` (`eq_x42`, `6v_perm4.tex:1201`). -/
def hexPsiVal1 (r b₁ Y : ℝ) : ℝ := 1 / (1 - Real.exp (-r * b₁) / Y)
/-- Reconstructed value `ψ(b₂)` from `(X, Y)` (`eq_x42`, `6v_perm4.tex:1201`). -/
def hexPsiVal2 (r b₂ Y : ℝ) : ℝ := 1 / (1 - Real.exp (-r * b₂) / Y)
/-- Reconstructed value `ψ(1)` from `(X, Y)` (`eq_x42`, `6v_perm4.tex:1201`). -/
def hexPsiVal3 (r X Y : ℝ) : ℝ := 1 / (1 - Real.exp (-r) / (X * Y))

/-- Reconstructed `φ` values `(φ(a₁), φ(a₂))` from `(X, Y)` (`eq_x43`, `6v_perm4.tex:1204`). -/
def hexPhiVal1 (r a₁ X Y : ℝ) : ℝ :=
  (1 - Real.exp (-r * a₁) / X) / (1 - Real.exp (-r) / (X * Y))
/-- Reconstructed value `φ(a₂)` from `(X, Y)` (`eq_x43`, `6v_perm4.tex:1204`). -/
def hexPhiVal2 (r a₂ X Y : ℝ) : ℝ :=
  (1 - Real.exp (-r * a₂) / X) / (1 - Real.exp (-r) / (X * Y))

/-- Projective 4-tuple `φ = (0, φ(a₁), φ(a₂), 1)` (`eq_x43`). -/
def hexPhiVec (r a₁ a₂ X Y : ℝ) : Fin 4 → OnePoint ℝ :=
  ![((0 : ℝ) : OnePoint ℝ), (hexPhiVal1 r a₁ X Y : OnePoint ℝ),
    (hexPhiVal2 r a₂ X Y : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ)]

/-- Projective 4-tuple `ψ = (∞, ψ(b₁), ψ(b₂), ψ(1))` (`eq_x42`). -/
def hexPsiVec (r b₁ b₂ X Y : ℝ) : Fin 4 → OnePoint ℝ :=
  ![∞, (hexPsiVal1 r b₁ Y : OnePoint ℝ), (hexPsiVal2 r b₂ Y : OnePoint ℝ),
    (hexPsiVal3 r X Y : OnePoint ℝ)]

/-- First simplified compatibility equation in `(X, Y)` (`6v_perm4.tex:1213`). -/
def hexBilinearEq₁ (r a₁ b₂ X Y : ℝ) : Prop :=
  Real.exp (-r) - X * Y =
    Real.exp (-r * (1 - a₁)) + Real.exp (-r * b₂) - X * Real.exp (-r * (b₂ - a₁)) - Y

/-- Second simplified compatibility equation in `(X, Y)` (`6v_perm4.tex:1213`). -/
def hexBilinearEq₂ (r a₂ b₁ X Y : ℝ) : Prop :=
  Real.exp (-r) - X * Y =
    Real.exp (-r * (1 - b₁)) + Real.exp (-r * a₂) - X - Y * Real.exp (-r * (a₂ - b₁))

/-- Linear formula for `Y` in terms of `X` (`eq_x45`, `6v_perm4.tex:1218`). -/
def hexLinearY (r a₁ a₂ b₁ b₂ X : ℝ) : ℝ :=
  (Real.exp (-r * (1 - a₁)) + Real.exp (-r * b₂) - Real.exp (-r * (1 - b₁)) -
    Real.exp (-r * a₂) + X * (1 - Real.exp (-r * (b₂ - a₁)))) /
    (1 - Real.exp (-r * (a₂ - b₁)))

/-- Quadratic polynomial in `X` (`eq_x46`, `6v_perm4.tex:1221-1222`). -/
def hexQuadraticPoly (r a₁ a₂ b₁ b₂ X : ℝ) : ℝ :=
  X ^ 2 * (1 - Real.exp (-r * (b₂ - a₁))) +
  X * (Real.exp (-r * (1 - a₁)) + Real.exp (-r * b₂) +
    Real.exp (-r * (a₂ - a₁ + b₂ - b₁)) - Real.exp (-r * (1 - b₁)) - Real.exp (-r * a₂) - 1) +
  Real.exp (-r * (1 - b₁)) + Real.exp (-r * a₂) + Real.exp (-r * (1 + a₂ - b₁)) -
  Real.exp (-r * (1 - a₁ + a₂ - b₁)) - Real.exp (-r * (b₂ + a₂ - b₁)) - Real.exp (-r)

/-- **Equivalence of the bilinear `(X, Y)` system with `(eq_x45)` and `(eq_x46)`
(`6v_perm4.tex:1213-1223`)** whenever `r ≠ 0` and `a₂ ≠ b₁`. -/
theorem hexBilinear_iff_linear_and_quadratic {r a₁ a₂ b₁ b₂ X Y : ℝ}
    (hr : r ≠ 0) (hab : a₂ ≠ b₁) :
    (hexBilinearEq₁ r a₁ b₂ X Y ∧ hexBilinearEq₂ r a₂ b₁ X Y) ↔
      (Y = hexLinearY r a₁ a₂ b₁ b₂ X ∧ hexQuadraticPoly r a₁ a₂ b₁ b₂ X = 0) := by
  have hden : 1 - Real.exp (-r * (a₂ - b₁)) ≠ 0 :=
    sub_ne_zero.mpr (exp_ne_one_of_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr hr) (sub_ne_zero.mpr hab))).symm
  set EA1 := Real.exp (-r * a₁)
  set EA2 := Real.exp (-r * a₂)
  set EB1 := Real.exp (-r * b₁)
  set EB2 := Real.exp (-r * b₂)
  set ER := Real.exp (-r)
  have hEA1 : EA1 ≠ 0 := (Real.exp_pos _).ne'
  have hEB1 : EB1 ≠ 0 := (Real.exp_pos _).ne'
  have he1 : Real.exp (-r * (1 - a₁)) = ER / EA1 := by
    dsimp [ER, EA1]; rw [← Real.exp_sub]; congr 1; ring
  have he2 : Real.exp (-r * (1 - b₁)) = ER / EB1 := by
    dsimp [ER, EB1]; rw [← Real.exp_sub]; congr 1; ring
  have he3 : Real.exp (-r * (b₂ - a₁)) = EB2 / EA1 := by
    dsimp [EB2, EA1]; rw [← Real.exp_sub]; congr 1; ring
  have he4 : Real.exp (-r * (a₂ - b₁)) = EA2 / EB1 := by
    dsimp [EA2, EB1]; rw [← Real.exp_sub]; congr 1; ring
  have he5 : Real.exp (-r * (a₂ - a₁ + b₂ - b₁)) = (EA2 * EB2) / (EA1 * EB1) := by
    dsimp [EA2, EB2, EA1, EB1]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have he6 : Real.exp (-r * (1 + a₂ - b₁)) = (ER * EA2) / EB1 := by
    dsimp [ER, EA2, EB1]; rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have he7 : Real.exp (-r * (1 - a₁ + a₂ - b₁)) = (ER * EA2) / (EA1 * EB1) := by
    dsimp [ER, EA2, EA1, EB1]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have he8 : Real.exp (-r * (b₂ + a₂ - b₁)) = (EB2 * EA2) / EB1 := by
    dsimp [EB2, EA2, EB1]; rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  have h_ea2 : Real.exp (-r * a₂) = EA2 := rfl
  have h_eb2 : Real.exp (-r * b₂) = EB2 := rfl
  have h_er : Real.exp (-r) = ER := rfl
  have hden_eb : 1 - EA2 / EB1 ≠ 0 := he4 ▸ hden
  have hd_eb_sub : EB1 - EA2 ≠ 0 := fun h0 ↦ hden_eb (by field_simp [hEB1]; linarith)
  refine ⟨fun ⟨hb1, hb2⟩ ↦ ?_, fun ⟨hY, hQ⟩ ↦ ?_⟩
  · dsimp only [hexBilinearEq₁, hexBilinearEq₂] at hb1 hb2
    have hY : Y = hexLinearY r a₁ a₂ b₁ b₂ X := by
      dsimp only [hexLinearY]; rw [eq_div_iff hden]; linear_combination hb1 - hb2
    refine ⟨hY, ?_⟩
    rw [hY] at hb1
    dsimp only [hexQuadraticPoly, hexLinearY] at hb1 ⊢
    rw [he1, he2, he3, he4, h_ea2, h_eb2, h_er] at hb1
    rw [he1, he2, he3, he5, he6, he7, he8, h_ea2, h_eb2, h_er]
    field_simp [hEA1, hEB1, hden_eb, hd_eb_sub] at hb1 ⊢
    linear_combination -hb1
  · subst hY
    dsimp only [hexBilinearEq₁, hexBilinearEq₂, hexQuadraticPoly, hexLinearY] at hQ ⊢
    rw [he1, he2, he3, he5, he6, he7, he8, h_ea2, h_eb2, h_er] at hQ
    field_simp [hEA1, hEB1, hden_eb, hd_eb_sub] at hQ
    constructor
    · rw [he1, he2, he3, he4, h_ea2, h_eb2, h_er]
      field_simp [hEA1, hEB1, hden_eb, hd_eb_sub]; linear_combination -hQ
    · rw [he1, he2, he3, he4, h_ea2, h_eb2, h_er]
      field_simp [hEA1, hEB1, hden_eb, hd_eb_sub]; linear_combination -EB1 * hQ

/-- **Reconstruction of `(φ, ψ)` and `(eq_x44)` from `IsAlgebraicCrossRatioSolution` on `hexArray₁`
(`eq_x41`–`eq_x44`, `6v_perm4.tex:1176-1214`)**: for `r ≠ 0` in the gauge `φ 0 = 0, φ 3 = 1,
ψ 0 = ∞` with `ψ 3 ≠ 0`, setting `X := projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3)` and
`Y := projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1)` (`eq_x41`) yields `X ≠ 0`, `Y ≠ 0`,
`φ = hexPhiVec r a₁ a₂ X Y` (`eq_x43`), `ψ = hexPsiVec r b₁ b₂ X Y` (`eq_x42`), `(eq_x44)`, and
both bilinear equations `hexBilinearEq₁` and `hexBilinearEq₂`. -/
theorem hex_system_reconstruction {r a₁ a₂ b₁ b₂ : ℝ} (hr : r ≠ 0)
    (ha0 : 0 < a₁) (ha12 : a₁ < a₂) (ha21 : a₂ < 1)
    (hb0 : 0 < b₁) (hb12 : b₁ < b₂) (hb21 : b₂ < 1)
    {φ ψ : Fin 4 → OnePoint ℝ}
    (hsol : IsAlgebraicCrossRatioSolution r
      (threeStepUnitGrid a₁ a₂ ha0 ha12 ha21).toRealGrid
      (threeStepUnitGrid b₁ b₂ hb0 hb12 hb21).toRealGrid hexArray₁ φ ψ)
    (hφ0 : φ 0 = (0 : ℝ)) (hφ3 : φ 3 = (1 : ℝ)) (hψ0 : ψ 0 = ∞)
    (hψ3_ne0 : ψ 3 ≠ (0 : ℝ)) :
    let X := projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3)
    let Y := projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1)
    X ≠ 0 ∧ Y ≠ 0 ∧
      1 - Real.exp (-r) / (X * Y) ≠ 0 ∧
      1 - Real.exp (-r * b₁) / Y ≠ 0 ∧
      1 - Real.exp (-r * b₂) / Y ≠ 0 ∧
      φ = hexPhiVec r a₁ a₂ X Y ∧
      ψ = hexPsiVec r b₁ b₂ X Y ∧
      X = (1 - (1 - Real.exp (-r * b₂) / Y) * (1 - Real.exp (-r * a₁) / X) /
            (1 - Real.exp (-r) / (X * Y))) / (Real.exp (-r * a₁) / X) ∧
      Y = (1 - (1 - Real.exp (-r * a₂) / X) * (1 - Real.exp (-r * b₁) / Y) /
            (1 - Real.exp (-r) / (X * Y))) / (Real.exp (-r * b₁) / Y) ∧
      hexBilinearEq₁ r a₁ b₂ X Y ∧
      hexBilinearEq₂ r a₂ b₁ X Y := by
  intro X Y
  have hx0 : (threeStepUnitGrid a₁ a₂ ha0 ha12 ha21).toRealGrid.step 0 = a₁ := by
    simp [RealGrid.step_def, threeStepUnitGrid]
  have hx1 : (threeStepUnitGrid a₁ a₂ ha0 ha12 ha21).toRealGrid.step 1 = a₂ - a₁ := by
    simp [RealGrid.step_def, threeStepUnitGrid]
  have hx2 : (threeStepUnitGrid a₁ a₂ ha0 ha12 ha21).toRealGrid.step 2 = 1 - a₂ := by
    simp [RealGrid.step_def, threeStepUnitGrid]
  have hy0 : (threeStepUnitGrid b₁ b₂ hb0 hb12 hb21).toRealGrid.step 0 = b₁ := by
    simp [RealGrid.step_def, threeStepUnitGrid]
  have hy1 : (threeStepUnitGrid b₁ b₂ hb0 hb12 hb21).toRealGrid.step 1 = b₂ - b₁ := by
    simp [RealGrid.step_def, threeStepUnitGrid]
  have hφ1_ne_inf : φ 1 ≠ ∞ := hψ0 ▸ (show φ 1 ≠ ψ 0 from (hsol.1 0 0 rfl).2.2.1)
  have hφ2_ne_inf : φ 2 ≠ ∞ := hψ0 ▸ (show φ 2 ≠ ψ 0 from (hsol.1 1 0 rfl).2.2.1)
  have hψ1_ne_inf : ψ 1 ≠ ∞ := by
    intro hinf
    have hr0 := hsol.2.2 0
    rw [hy0, Fin.prod_univ_three] at hr0
    change Real.exp (r * b₁) =
      (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 1 0 = true then projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1) at hr0
    have h00 : hexArray₁ 0 0 = true := rfl
    have h10 : hexArray₁ 1 0 = true := rfl
    have h20 : hexArray₁ 2 0 = false := rfl
    rw [h00, h10, h20, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one,
      hψ0, hinf, projCrossRatio_def, projCrossRatio_def] at hr0
    have hd0 : projDet ∞ (φ 0) = 1 := by rw [hφ0]; exact projDet_infty_coe 0
    have hd1 : projDet ∞ (φ 1) = 1 := by
      induction h : φ 1 using OnePoint.rec with
      | infty => exact absurd h hφ1_ne_inf
      | coe z => exact projDet_infty_coe z
    have hd2 : projDet ∞ (φ 2) = 1 := by
      induction h : φ 2 using OnePoint.rec with
      | infty => exact absurd h hφ2_ne_inf
      | coe z => exact projDet_infty_coe z
    rw [hd0, hd1, hd2] at hr0
    exact exp_ne_one_of_ne_zero (mul_ne_zero hr hb0.ne') (by linarith)
  have hψ2_ne_inf : ψ 2 ≠ ∞ := by
    intro hinf
    obtain ⟨p₁, hp₁⟩ : ∃ z : ℝ, φ 1 = (z : OnePoint ℝ) := by
      induction h : φ 1 using OnePoint.rec with
      | infty => exact absurd h hφ1_ne_inf
      | coe z => exact ⟨z, rfl⟩
    obtain ⟨q₁, hq₁⟩ : ∃ z : ℝ, ψ 1 = (z : OnePoint ℝ) := by
      induction h : ψ 1 using OnePoint.rec with
      | infty => exact absurd h hψ1_ne_inf
      | coe z => exact ⟨z, rfl⟩
    have hq₁_ne0 : q₁ ≠ 0 := fun h ↦
      (show φ 0 ≠ ψ 1 from (hsol.1 0 0 rfl).2.1) (by rw [hφ0, hq₁, h])
    have hq₁_p₁ : q₁ - p₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
      (show φ 1 ≠ ψ 1 from (hsol.1 0 0 rfl).2.2.2) (by rw [hp₁, hq₁, h])
    have hc0 := hsol.2.1 0
    rw [hx0, Fin.prod_univ_three] at hc0
    change Real.exp (r * a₁) =
      (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 0 1 = true then projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) else 1) *
      (if hexArray₁ 0 2 = true then projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) else 1) at hc0
    have i0 : hexArray₁ 0 0 = true := rfl
    have i1 : hexArray₁ 0 1 = true := rfl
    have i2 : hexArray₁ 0 2 = false := rfl
    rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one,
      hφ0, hp₁, hψ0, hq₁, hinf, projCrossRatio_def, projCrossRatio_def] at hc0
    simp only [projDet_coe_coe, projDet_infty_coe, sub_zero] at hc0
    have hprod1 : q₁ * 1 / (1 * (q₁ - p₁)) * (1 * (q₁ - p₁) / (q₁ * 1)) = 1 := by
      field_simp [hq₁_ne0, hq₁_p₁]
    rw [hprod1] at hc0
    exact exp_ne_one_of_ne_zero (mul_ne_zero hr ha0.ne') hc0
  have hψ3_ne_inf : ψ 3 ≠ ∞ := by
    intro hinf
    have hc1 := hsol.2.1 1
    have hfull1 : ∀ v : Fin 3, hexArray₁ 1 v = true := fun v ↦ by fin_cases v <;> rfl
    rw [hx1] at hc1
    simp only [hfull1, ↓reduceIte] at hc1
    have hne1 : ∀ j : Fin 4, φ 1 ≠ ψ j := fun j ↦ by
      fin_cases j
      · exact (hsol.1 1 0 rfl).1
      · exact (hsol.1 1 0 rfl).2.1
      · exact (hsol.1 1 1 rfl).2.1
      · exact (hsol.1 1 2 rfl).2.1
    have hne2 : ∀ j : Fin 4, φ 2 ≠ ψ j := fun j ↦ by
      fin_cases j
      · exact (hsol.1 1 0 rfl).2.2.1
      · exact (hsol.1 1 0 rfl).2.2.2
      · exact (hsol.1 1 1 rfl).2.2.2
      · exact (hsol.1 1 2 rfl).2.2.2
    have htel := prod_all_projCrossRatio_eq (φ 1) (φ 2) ψ hne1 hne2
    change (∏ v : Fin 3, projCrossRatio (φ 1) (φ 2) (ψ v.castSucc) (ψ v.succ)) =
      projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 3) at htel
    change Real.exp (r * (a₂ - a₁)) =
      ∏ v : Fin 3, projCrossRatio (φ 1) (φ 2) (ψ v.castSucc) (ψ v.succ) at hc1
    rw [htel, hψ0, hinf, projCrossRatio_def] at hc1
    have hd1 : projDet ∞ (φ 1) = 1 := by
      induction h : φ 1 using OnePoint.rec with
      | infty => exact absurd h hφ1_ne_inf
      | coe z => exact projDet_infty_coe z
    have hd2 : projDet ∞ (φ 2) = 1 := by
      induction h : φ 2 using OnePoint.rec with
      | infty => exact absurd h hφ2_ne_inf
      | coe z => exact projDet_infty_coe z
    rw [hd1, hd2] at hc1
    exact exp_ne_one_of_ne_zero (mul_ne_zero hr (sub_pos.mpr ha12).ne') (by linarith)
  -- Unpack finite real coordinates `p₁, p₂, q₁, q₂, q₃ : ℝ`!
  obtain ⟨p₁, hp₁⟩ : ∃ z : ℝ, φ 1 = (z : OnePoint ℝ) := by
    induction h : φ 1 using OnePoint.rec with
    | infty => exact absurd h hφ1_ne_inf
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ z : ℝ, φ 2 = (z : OnePoint ℝ) := by
    induction h : φ 2 using OnePoint.rec with
    | infty => exact absurd h hφ2_ne_inf
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨q₁, hq₁⟩ : ∃ z : ℝ, ψ 1 = (z : OnePoint ℝ) := by
    induction h : ψ 1 using OnePoint.rec with
    | infty => exact absurd h hψ1_ne_inf
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ z : ℝ, ψ 2 = (z : OnePoint ℝ) := by
    induction h : ψ 2 using OnePoint.rec with
    | infty => exact absurd h hψ2_ne_inf
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨q₃, hq₃⟩ : ∃ z : ℝ, ψ 3 = (z : OnePoint ℝ) := by
    induction h : ψ 3 using OnePoint.rec with
    | infty => exact absurd h hψ3_ne_inf
    | coe z => exact ⟨z, rfl⟩
  -- Active-cell corner inequalities in `ℝ`!
  have hq₁_ne0 : q₁ ≠ 0 := fun h ↦
    (show φ 0 ≠ ψ 1 from (hsol.1 0 0 rfl).2.1) (by rw [hφ0, hq₁, h])
  have hq₂_ne0 : q₂ ≠ 0 := fun h ↦
    (show φ 0 ≠ ψ 2 from (hsol.1 0 1 rfl).2.1) (by rw [hφ0, hq₂, h])
  have hq₃_ne0 : q₃ ≠ 0 := fun h ↦ hψ3_ne0 (by rw [hq₃, h])
  have hq₁_ne1 : q₁ - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    (show φ 3 ≠ ψ 1 from (hsol.1 2 1 rfl).2.2.1) (by rw [hφ3, hq₁, h])
  have hq₂_ne1 : q₂ - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    (show φ 3 ≠ ψ 2 from (hsol.1 2 1 rfl).2.2.2) (by rw [hφ3, hq₂, h])
  have hq₃_ne1 : q₃ - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    (show φ 3 ≠ ψ 3 from (hsol.1 2 2 rfl).2.2.2) (by rw [hφ3, hq₃, h])
  have hq₁_p₁ : q₁ - p₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
    (show φ 1 ≠ ψ 1 from (hsol.1 0 0 rfl).2.2.2) (by rw [hp₁, hq₁, h])
  have hq₂_p₁ : q₂ - p₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
    (show φ 1 ≠ ψ 2 from (hsol.1 0 1 rfl).2.2.2) (by rw [hp₁, hq₂, h])
  have hq₃_p₁ : q₃ - p₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
    (show φ 1 ≠ ψ 3 from (hsol.1 1 2 rfl).2.1) (by rw [hp₁, hq₃, h])
  have hq₁_p₂ : q₁ - p₂ ≠ 0 := sub_ne_zero.mpr fun h ↦
    (show φ 2 ≠ ψ 1 from (hsol.1 1 0 rfl).2.2.2) (by rw [hp₂, hq₁, h])
  have hq₂_p₂ : q₂ - p₂ ≠ 0 := sub_ne_zero.mpr fun h ↦
    (show φ 2 ≠ ψ 2 from (hsol.1 1 1 rfl).2.2.2) (by rw [hp₂, hq₂, h])
  have hq₃_p₂ : q₃ - p₂ ≠ 0 := sub_ne_zero.mpr fun h ↦
    (show φ 2 ≠ ψ 3 from (hsol.1 1 2 rfl).2.2.2) (by rw [hp₂, hq₃, h])
  -- Explicit real expressions for `X` and `Y` (`eq_x41`):
  have hX_val : X = (q₃ * (q₂ - p₁)) / (q₂ * (q₃ - p₁)) := by
    dsimp only [X]; rw [hφ0, hp₁, hq₂, hq₃, projCrossRatio_coe]; ring
  have hY_val : Y = (q₁ - p₂) / (q₁ - 1) := by
    dsimp only [Y]; rw [hp₂, hφ3, hψ0, hq₁, projCrossRatio_def]
    simp only [projDet_coe_coe, projDet_infty_coe, one_mul, mul_one]
  have hX_ne : X ≠ 0 := hX_val ▸ div_ne_zero (mul_ne_zero hq₃_ne0 hq₂_p₁)
    (mul_ne_zero hq₂_ne0 hq₃_p₁)
  have hY_ne : Y ≠ 0 := hY_val ▸ div_ne_zero hq₁_p₂ hq₁_ne1
  -- Evaluate the 5 needed product equations from `hsol.2.1` and `hsol.2.2`!
  have hc0 : Real.exp (r * a₁) = q₂ / (q₂ - p₁) := by
    have h := hsol.2.1 0
    rw [hx0, Fin.prod_univ_three] at h
    change Real.exp (r * a₁) =
      (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 0 1 = true then projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) else 1) *
      (if hexArray₁ 0 2 = true then projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) else 1) at h
    have i0 : hexArray₁ 0 0 = true := rfl
    have i1 : hexArray₁ 0 1 = true := rfl
    have i2 : hexArray₁ 0 2 = false := rfl
    rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one,
      hφ0, hp₁, hψ0, hq₁, hq₂, projCrossRatio_def, projCrossRatio_coe] at h
    simp only [projDet_coe_coe, projDet_infty_coe] at h
    rw [h]; field_simp [hq₁_ne0, hq₁_p₁, hq₂_p₁]; ring
  have hc1 : Real.exp (r * (a₂ - a₁)) = (q₃ - p₁) / (q₃ - p₂) := by
    have h := hsol.2.1 1
    rw [hx1, Fin.prod_univ_three] at h
    change Real.exp (r * (a₂ - a₁)) =
      (if hexArray₁ 1 0 = true then projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 1 1 = true then projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2) else 1) *
      (if hexArray₁ 1 2 = true then projCrossRatio (φ 1) (φ 2) (ψ 2) (ψ 3) else 1) at h
    have i0 : hexArray₁ 1 0 = true := rfl
    have i1 : hexArray₁ 1 1 = true := rfl
    have i2 : hexArray₁ 1 2 = true := rfl
    rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
      hp₁, hp₂, hψ0, hq₁, hq₂, hq₃, projCrossRatio_def, projCrossRatio_coe,
      projCrossRatio_coe] at h
    simp only [projDet_coe_coe, projDet_infty_coe] at h
    rw [h]; field_simp [hq₁_p₁, hq₁_p₂, hq₂_p₁, hq₂_p₂, hq₃_p₂]
  have hc2 : Real.exp (r * (1 - a₂)) = ((q₁ - 1) * (q₃ - p₂)) / ((q₁ - p₂) * (q₃ - 1)) := by
    have h := hsol.2.1 2
    rw [hx2, Fin.prod_univ_three] at h
    change Real.exp (r * (1 - a₂)) =
      (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 2 1 = true then projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2) else 1) *
      (if hexArray₁ 2 2 = true then projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3) else 1) at h
    have i0 : hexArray₁ 2 0 = false := rfl
    have i1 : hexArray₁ 2 1 = true := rfl
    have i2 : hexArray₁ 2 2 = true := rfl
    rw [i0, i1, i2, ite_eq_right Bool.false_ne_true, one_mul, ite_eq_left rfl, ite_eq_left rfl,
      hp₂, hφ3, hq₁, hq₂, hq₃, projCrossRatio_coe, projCrossRatio_coe] at h
    rw [h]; field_simp [hq₁_p₂, hq₂_p₂, hq₂_ne1, hq₃_ne1]
  have hr0 : Real.exp (r * b₁) = q₁ / (q₁ - p₂) := by
    have h := hsol.2.2 0
    rw [hy0, Fin.prod_univ_three] at h
    change Real.exp (r * b₁) =
      (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 1 0 = true then projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1) at h
    have i0 : hexArray₁ 0 0 = true := rfl
    have i1 : hexArray₁ 1 0 = true := rfl
    have i2 : hexArray₁ 2 0 = false := rfl
    rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one,
      hφ0, hp₁, hp₂, hψ0, hq₁, projCrossRatio_def, projCrossRatio_def] at h
    simp only [projDet_coe_coe, projDet_infty_coe] at h
    rw [h]; field_simp [hq₁_p₁, hq₁_p₂]; ring
  have hr1 : Real.exp (r * (b₂ - b₁)) = (q₂ * (q₁ - 1)) / (q₁ * (q₂ - 1)) := by
    have h := hsol.2.2 1
    rw [hy1, Fin.prod_univ_three] at h
    change Real.exp (r * (b₂ - b₁)) =
      (if hexArray₁ 0 1 = true then projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) else 1) *
      (if hexArray₁ 1 1 = true then projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2) else 1) *
      (if hexArray₁ 2 1 = true then projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2) else 1) at h
    have i0 : hexArray₁ 0 1 = true := rfl
    have i1 : hexArray₁ 1 1 = true := rfl
    have i2 : hexArray₁ 2 1 = true := rfl
    rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
      hφ0, hp₁, hp₂, hφ3, hq₁, hq₂, projCrossRatio_coe, projCrossRatio_coe,
      projCrossRatio_coe] at h
    rw [h]; field_simp [hq₁_ne0, hq₁_p₁, hq₁_p₂, hq₂_p₁, hq₂_p₂, hq₂_ne1]; ring
  -- Six key relations (`6v_perm4.tex:1190-1197`)!
  have sys1 : Real.exp (r * a₁) * X = q₃ / (q₃ - p₁) := by
    rw [hc0, hX_val]; field_simp [hq₂_ne0, hq₂_p₁, hq₃_p₁]
  have sys2 : Real.exp (r * a₂) * X = q₃ / (q₃ - p₂) := by
    have hprod : Real.exp (r * a₂) * X = (Real.exp (r * a₁) * X) * Real.exp (r * (a₂ - a₁)) := by
      have he : Real.exp (r * a₁) * Real.exp (r * (a₂ - a₁)) = Real.exp (r * a₂) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination X * he.symm
    rw [hprod, sys1, hc1]; field_simp [hq₃_p₁, hq₃_p₂]
  have sys3 : Real.exp r * X * Y = q₃ / (q₃ - 1) := by
    have hprod : Real.exp r * X * Y =
        (Real.exp (r * a₂) * X) * Real.exp (r * (1 - a₂)) * Y := by
      have he : Real.exp (r * a₂) * Real.exp (r * (1 - a₂)) = Real.exp r := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination X * Y * he.symm
    rw [hprod, sys2, hc2, hY_val]
    field_simp [hq₃_p₂, hq₁_p₂, hq₃_ne1, hq₁_ne1]
  have sys4 : Real.exp (r * b₁) * Y = q₁ / (q₁ - 1) := by
    rw [hr0, hY_val]; field_simp [hq₁_p₂, hq₁_ne1]
  have sys5 : Real.exp (r * b₂) * Y = q₂ / (q₂ - 1) := by
    have hprod : Real.exp (r * b₂) * Y = (Real.exp (r * b₁) * Y) * Real.exp (r * (b₂ - b₁)) := by
      have he : Real.exp (r * b₁) * Real.exp (r * (b₂ - b₁)) = Real.exp (r * b₂) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination Y * he.symm
    rw [hprod, sys4, hr1]; field_simp [hq₁_ne0, hq₁_ne1, hq₂_ne1]
  -- Solve `sys3, sys4, sys5` for `q₃, q₁, q₂` and `sys1, sys2` for `p₁, p₂`!
  have hexp_inv : ∀ z : ℝ, 1 / Real.exp z = Real.exp (-z) := fun z ↦ by
    rw [one_div, ← Real.exp_neg]
  have hden_XY : 1 - Real.exp (-r) / (X * Y) ≠ 0 ∧ q₃ = hexPsiVal3 r X Y := by
    have h1 : 1 - Real.exp (-r) / (X * Y) = 1 / q₃ := by
      have hre : Real.exp (-r) = 1 / Real.exp r := (hexp_inv r).symm
      rw [hre]
      have hm := (eq_div_iff hq₃_ne1).mp sys3
      field_simp [(Real.exp_pos r).ne', hX_ne, hY_ne, hq₃_ne0] at hm ⊢
      linarith
    exact ⟨h1 ▸ one_div_ne_zero hq₃_ne0, by dsimp [hexPsiVal3]; rw [h1, one_div_one_div]⟩
  have hden_b₁ : 1 - Real.exp (-r * b₁) / Y ≠ 0 ∧ q₁ = hexPsiVal1 r b₁ Y := by
    have h1 : 1 - Real.exp (-r * b₁) / Y = 1 / q₁ := by
      have hre : Real.exp (-r * b₁) = 1 / Real.exp (r * b₁) := by
        rw [neg_mul, ← hexp_inv]
      rw [hre]
      have hm := (eq_div_iff hq₁_ne1).mp sys4
      field_simp [(Real.exp_pos (r * b₁)).ne', hY_ne, hq₁_ne0] at hm ⊢
      linarith
    exact ⟨h1 ▸ one_div_ne_zero hq₁_ne0, by dsimp [hexPsiVal1]; rw [h1, one_div_one_div]⟩
  have hden_b₂ : 1 - Real.exp (-r * b₂) / Y ≠ 0 ∧ q₂ = hexPsiVal2 r b₂ Y := by
    have h1 : 1 - Real.exp (-r * b₂) / Y = 1 / q₂ := by
      have hre : Real.exp (-r * b₂) = 1 / Real.exp (r * b₂) := by
        rw [neg_mul, ← hexp_inv]
      rw [hre]
      have hm := (eq_div_iff hq₂_ne1).mp sys5
      field_simp [(Real.exp_pos (r * b₂)).ne', hY_ne, hq₂_ne0] at hm ⊢
      linarith
    exact ⟨h1 ▸ one_div_ne_zero hq₂_ne0, by dsimp [hexPsiVal2]; rw [h1, one_div_one_div]⟩
  have hp₁_eq : p₁ = hexPhiVal1 r a₁ X Y := by
    dsimp only [hexPhiVal1]
    have h1 : p₁ = q₃ * (1 - Real.exp (-r * a₁) / X) := by
      have hre : Real.exp (-r * a₁) = 1 / Real.exp (r * a₁) := by rw [neg_mul, ← hexp_inv]
      rw [hre]
      have hm := (eq_div_iff hq₃_p₁).mp sys1
      field_simp [(Real.exp_pos (r * a₁)).ne', hX_ne] at hm ⊢
      linarith
    rw [h1, hden_XY.2]; dsimp [hexPsiVal3]; ring
  have hp₂_eq : p₂ = hexPhiVal2 r a₂ X Y := by
    dsimp only [hexPhiVal2]
    have h1 : p₂ = q₃ * (1 - Real.exp (-r * a₂) / X) := by
      have hre : Real.exp (-r * a₂) = 1 / Real.exp (r * a₂) := by rw [neg_mul, ← hexp_inv]
      rw [hre]
      have hm := (eq_div_iff hq₃_p₂).mp sys2
      field_simp [(Real.exp_pos (r * a₂)).ne', hX_ne] at hm ⊢
      linarith
    rw [h1, hden_XY.2]; dsimp [hexPsiVal3]; ring
  have hφ_vec : φ = hexPhiVec r a₁ a₂ X Y := by
    ext i; fin_cases i
    · exact hφ0
    · exact hp₁.trans (congrArg OnePoint.some hp₁_eq)
    · exact hp₂.trans (congrArg OnePoint.some hp₂_eq)
    · exact hφ3
  have hψ_vec : ψ = hexPsiVec r b₁ b₂ X Y := by
    ext j; fin_cases j
    · exact hψ0
    · exact hq₁.trans (congrArg OnePoint.some hden_b₁.2)
    · exact hq₂.trans (congrArg OnePoint.some hden_b₂.2)
    · exact hq₃.trans (congrArg OnePoint.some hden_XY.2)
  -- Verify `eq_x44` and `hexBilinearEq₁`, `hexBilinearEq₂`!
  have hd_xy : X * Y - Real.exp (-r) ≠ 0 := fun h0 ↦
    hden_XY.1 (by field_simp [hX_ne, hY_ne]; linarith)
  have hd_yx : Y * X - Real.exp (-r) ≠ 0 := by rwa [mul_comm]
  have heq_x44_1 : X = (1 - (1 - Real.exp (-r * b₂) / Y) * (1 - Real.exp (-r * a₁) / X) /
        (1 - Real.exp (-r) / (X * Y))) / (Real.exp (-r * a₁) / X) := by
    have hq2_inv : 1 / q₂ = 1 - Real.exp (-r * b₂) / Y := by
      rw [hden_b₂.2]; dsimp [hexPsiVal2]; exact one_div_one_div _
    have hq3_inv : 1 / q₃ = 1 - Real.exp (-r) / (X * Y) := by
      rw [hden_XY.2]; dsimp [hexPsiVal3]; exact one_div_one_div _
    have hp1_rel : p₁ / q₃ = 1 - Real.exp (-r * a₁) / X := by
      rw [hp₁_eq, hden_XY.2]; dsimp [hexPhiVal1, hexPsiVal3]
      field_simp [hden_XY.1, hd_xy, hX_ne, hY_ne]
    have hnum_sub : 1 - p₁ / q₃ = Real.exp (-r * a₁) / X := by linarith
    rw [← hq2_inv, ← hq3_inv, ← hp1_rel, ← hnum_sub, hX_val]
    field_simp [hq₂_ne0, hq₃_ne0, hq₃_p₁]
  have heq_x44_2 : Y = (1 - (1 - Real.exp (-r * a₂) / X) * (1 - Real.exp (-r * b₁) / Y) /
        (1 - Real.exp (-r) / (X * Y))) / (Real.exp (-r * b₁) / Y) := by
    have hq1_inv : 1 / q₁ = 1 - Real.exp (-r * b₁) / Y := by
      rw [hden_b₁.2]; dsimp [hexPsiVal1]; exact one_div_one_div _
    have hq3_inv : 1 / q₃ = 1 - Real.exp (-r) / (X * Y) := by
      rw [hden_XY.2]; dsimp [hexPsiVal3]; exact one_div_one_div _
    have hp2_rel : p₂ / q₃ = 1 - Real.exp (-r * a₂) / X := by
      rw [hp₂_eq, hden_XY.2]; dsimp [hexPhiVal2, hexPsiVal3]
      field_simp [hden_XY.1, hd_xy, hX_ne, hY_ne]
    have hnum_sub : 1 - 1 / q₁ = Real.exp (-r * b₁) / Y := by linarith
    rw [← hq1_inv, ← hq3_inv, ← hp2_rel, ← hnum_sub, hY_val]
    field_simp [hq₁_ne0, hq₃_ne0, hq₁_ne1]
  have hbil₁ : hexBilinearEq₁ r a₁ b₂ X Y := by
    dsimp only [hexBilinearEq₁]
    have he1 : Real.exp (-r * (1 - a₁)) = Real.exp (-r) / Real.exp (-r * a₁) := by
      rw [← Real.exp_sub]; congr 1; ring
    have he2 : Real.exp (-r * (b₂ - a₁)) = Real.exp (-r * b₂) / Real.exp (-r * a₁) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [he1, he2]
    have hd_ea1 : Real.exp (-r * a₁) ≠ 0 := (Real.exp_pos _).ne'
    have h44 := heq_x44_1
    field_simp [hX_ne, hY_ne, hd_ea1, hden_XY.1, hd_xy, hd_yx] at h44 ⊢
    linarith
  have hbil₂ : hexBilinearEq₂ r a₂ b₁ X Y := by
    dsimp only [hexBilinearEq₂]
    have he1 : Real.exp (-r * (1 - b₁)) = Real.exp (-r) / Real.exp (-r * b₁) := by
      rw [← Real.exp_sub]; congr 1; ring
    have he2 : Real.exp (-r * (a₂ - b₁)) = Real.exp (-r * a₂) / Real.exp (-r * b₁) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [he1, he2]
    have hd_eb1 : Real.exp (-r * b₁) ≠ 0 := (Real.exp_pos _).ne'
    have h44 := heq_x44_2
    field_simp [hX_ne, hY_ne, hd_eb1, hden_XY.1, hd_xy, hd_yx] at h44 ⊢
    linarith
  exact ⟨hX_ne, hY_ne, hden_XY.1, hden_b₁.1, hden_b₂.1, hφ_vec, hψ_vec,
    heq_x44_1, heq_x44_2, hbil₁, hbil₂⟩

/-! ### 3. Equally-Spaced `3 × 3` Specialization (`eq_x47`–`eq_x50`, `6v_perm4.tex:1224-1246`) -/

/-- Discriminant `(1 + e^{-r/3})² - 4 (2 e^{-2r/3} - e^{-r})` of `eq_x47` (`6v_perm4.tex:1236`). -/
def hexEqualDisc (r : ℝ) : ℝ :=
  (1 + Real.exp (-r / 3)) ^ 2 - 4 * (2 * Real.exp (-2 * r / 3) - Real.exp (-r))

/-- Selected branch of `eq_x47` (`6v_perm4.tex:1238`): `+ √Disc` for `r > 0` and `- √Disc` for
`r ≤ 0`. -/
def hexEqualRoot (r : ℝ) : ℝ :=
  if 0 < r then
    ((1 + Real.exp (-r / 3)) + Real.sqrt (hexEqualDisc r)) / 2
  else
    ((1 + Real.exp (-r / 3)) - Real.sqrt (hexEqualDisc r)) / 2

theorem hexEqualDisc_eq_factored (r : ℝ) :
    hexEqualDisc r = (1 - Real.exp (-r / 3)) ^ 2 * (4 * Real.exp (-r / 3) + 1) := by
  dsimp only [hexEqualDisc]
  have h2 : Real.exp (-2 * r / 3) = Real.exp (-r / 3) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-r) = Real.exp (-r / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h2, h3]; ring

theorem hexEqualDisc_pos {r : ℝ} (hr : r ≠ 0) : 0 < hexEqualDisc r := by
  rw [hexEqualDisc_eq_factored]
  have hur_ne : -r / 3 ≠ 0 := fun h0 ↦ hr (by linarith)
  have ht_ne1 : 1 - Real.exp (-r / 3) ≠ 0 :=
    sub_ne_zero.mpr (exp_ne_one_of_ne_zero hur_ne).symm
  have h4t : 0 < 4 * Real.exp (-r / 3) + 1 := by positivity
  exact mul_pos (sq_pos_of_ne_zero ht_ne1) h4t

/-- **Unified analytic formula for `hexEqualRoot r` across both `r > 0` and `r < 0`
(`6v_perm4.tex:1238`)**: because `√((1 - t)² (4 t + 1)) = |1 - t| √(4 t + 1)` equals
`(1 - t) √(4 t + 1)` for `r > 0` (`t < 1`) and `(t - 1) √(4 t + 1)` for `r ≤ 0` (`t ≥ 1`), both
branches coincide with `((1 + t) + (1 - t) √(4 t + 1)) / 2`. -/
theorem hexEqualRoot_eq_unified (r : ℝ) :
    let t := Real.exp (-r / 3)
    hexEqualRoot r = ((1 + t) + (1 - t) * Real.sqrt (4 * t + 1)) / 2 := by
  intro t
  have hdisc : hexEqualDisc r = (1 - t) ^ 2 * (4 * t + 1) := hexEqualDisc_eq_factored r
  have h4t : 0 ≤ 4 * t + 1 := by dsimp [t]; positivity
  have hsqrt : Real.sqrt (hexEqualDisc r) = |1 - t| * Real.sqrt (4 * t + 1) := by
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  dsimp only [hexEqualRoot]
  split_ifs with hr_pos
  · have ht_lt1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [hsqrt, abs_of_pos (sub_pos.mpr ht_lt1)]
  · have h1_le_t : 1 ≤ t := Real.one_le_exp (by linarith)
    rw [hsqrt, abs_of_nonpos (sub_nonpos.mpr h1_le_t)]; ring

/-- `hexEqualRoot r` solves `eq_x47` (`6v_perm4.tex:1236`) and (with `Y = X`) solves both bilinear
equations `hexBilinearEq₁` and `hexBilinearEq₂` on the equally-spaced grid `a₁ = b₁ = 1/3`,
`a₂ = b₂ = 2/3`. -/
theorem hexEqualRoot_solves_eq_x47 (r : ℝ) :
    let X := hexEqualRoot r
    X ^ 2 - X * (1 + Real.exp (-r / 3)) + 2 * Real.exp (-2 * r / 3) - Real.exp (-r) = 0 ∧
      hexBilinearEq₁ r (1 / 3) (2 / 3) X X ∧
      hexBilinearEq₂ r (2 / 3) (1 / 3) X X := by
  intro X
  set t := Real.exp (-r / 3)
  set s := Real.sqrt (4 * t + 1)
  have hs_sq : s ^ 2 = 4 * t + 1 := Real.sq_sqrt (by dsimp [t]; positivity)
  have hX : X = ((1 + t) + (1 - t) * s) / 2 := hexEqualRoot_eq_unified r
  have he2 : Real.exp (-2 * r / 3) = t ^ 2 := by
    dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; ring
  have he3 : Real.exp (-r) = t ^ 3 := by
    dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hquad : X ^ 2 - X * (1 + t) + 2 * t ^ 2 - t ^ 3 = 0 := by
    rw [hX]; linear_combination ((1 - t) ^ 2 / 4) * hs_sq
  refine ⟨by rwa [he2, he3], ?_, ?_⟩
  · dsimp only [hexBilinearEq₁]
    have h1 : Real.exp (-r * (1 - 1 / 3)) = t ^ 2 := by
      dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-r * (2 / 3)) = t ^ 2 := by
      dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (-r * (2 / 3 - 1 / 3)) = t := by dsimp [t]; congr 1; ring
    rw [he3, h1, h2, h3]; linear_combination -hquad
  · dsimp only [hexBilinearEq₂]
    have h1 : Real.exp (-r * (1 - 1 / 3)) = t ^ 2 := by
      dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-r * (2 / 3)) = t ^ 2 := by
      dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (-r * (2 / 3 - 1 / 3)) = t := by dsimp [t]; congr 1; ring
    rw [he3, h1, h2, h3]; linear_combination -hquad

/-- **Full equally-spaced `3 × 3` hexagonal solution and strict positivity `eq_x49`
(`6v_perm4.tex:1226-1238`)**: for every `r ≠ 0` with `r ≠ -3 * Real.log 2`, setting
`X = Y = hexEqualRoot r` gives `X ≠ 0`, solves `IsAlgebraicCrossRatioSolution` on
`x = y = (0, 1/3, 2/3, 1)` and `hexArray₁` with missing cross-ratios `(X, X)`, and satisfies the
strict cell positivity condition `eq_x49` (`0 < (1 / r) * Real.log cr_{uv}`) on all 7 active
cells! -/
theorem hex_equal_grid_solution {r : ℝ} (hr : r ≠ 0) (hr_crit : r ≠ -3 * Real.log 2) :
    let g := threeStepUnitGrid (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
    let X := hexEqualRoot r
    let φ := hexPhiVec r (1 / 3) (2 / 3) X X
    let ψ := hexPsiVec r (1 / 3) (2 / 3) X X
    X ≠ 0 ∧
      projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) = X ∧
      projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) = X ∧
      IsAlgebraicCrossRatioSolution r g.toRealGrid g.toRealGrid hexArray₁ φ ψ ∧
      ∀ u v : Fin 3, hexArray₁ u v = true →
        0 < projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ) ∧
        0 < -(1 / r) * Real.log
          (projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ))⁻¹ := by
  intro g X φ ψ
  set t := Real.exp (-r / 3)
  have ht_pos : 0 < t := Real.exp_pos _
  have hur_ne : -r / 3 ≠ 0 := fun h0 ↦ hr (by linarith)
  have ht_ne1 : t ≠ 1 := exp_ne_one_of_ne_zero hur_ne
  have ht_ne2 : t ≠ 2 := fun h2 ↦ hr_crit (by
    have hl := congrArg Real.log h2
    rw [Real.log_exp] at hl; linarith)
  set s := Real.sqrt (4 * t + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 4 * t + 1 := Real.sq_sqrt (by positivity)
  have hs_gt1 : 1 < s := by nlinarith [hs_sq, ht_pos]
  have hs_ne_sqrt5 : s ^ 2 ≠ 5 := fun h5 ↦ ht_ne1 (by linarith [hs_sq])
  have hs_ne3 : s ≠ 3 := fun h3 ↦ ht_ne2 (by rw [h3] at hs_sq; linarith)
  have ht_s : t = (s ^ 2 - 1) / 4 := by linarith [hs_sq]
  have hX_s : X = -(s + 1) ^ 2 * (s - 3) / 8 := by
    have hu := hexEqualRoot_eq_unified r
    change X = ((1 + t) + (1 - t) * s) / 2 at hu
    rw [hu, ht_s]; ring
  have hsm1 : s - 1 ≠ 0 := by linarith
  have hsp1 : s + 1 ≠ 0 := by linarith
  have hsp3 : s + 3 ≠ 0 := by linarith
  have hsm3 : s - 3 ≠ 0 := sub_ne_zero.mpr hs_ne3
  have hX_ne : X ≠ 0 := by
    rw [hX_s]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hsp1)) hsm3) (by norm_num)
  -- Express exponential powers in terms of `t`!
  have he13 : Real.exp (-r * (1 / 3 : ℝ)) = t := by dsimp [t]; congr 1; ring
  have he23 : Real.exp (-r * (2 / 3 : ℝ)) = t ^ 2 := by
    dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; ring
  have he1 : Real.exp (-r) = t ^ 3 := by
    dsimp [t]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hep13 : Real.exp (r * (1 / 3 : ℝ)) = 4 / ((s - 1) * (s + 1)) := by
    have h : Real.exp (r * (1 / 3 : ℝ)) = 1 / t := by
      dsimp [t]; rw [one_div (Real.exp _), ← Real.exp_neg]; congr 1; ring
    rw [h, ht_s, show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]
    field_simp [hsm1, hsp1]
  -- Closed rational formulas in `s` for `hexPsiVal1,2,3` and `hexPhiVal1,2`!
  have hs5 : s ^ 2 - 5 ≠ 0 := sub_ne_zero.mpr hs_ne_sqrt5
  have hd1 : 1 - t / X = (s ^ 2 - 5) / ((s + 1) * (s - 3)) := by
    rw [ht_s, hX_s]; field_simp [hsp1, hsm3]; ring
  have hd2 : 1 - t ^ 2 / X = (s ^ 2 - 5) / (2 * (s - 3)) := by
    rw [ht_s, hX_s]; field_simp [hsp1, hsm3]; ring
  have hd3 : 1 - t ^ 3 / (X * X) = -2 * (s ^ 2 - 5) / ((s + 1) * (s - 3) ^ 2) := by
    rw [ht_s, hX_s]; field_simp [hsp1, hsm3]; ring
  set q₁ := hexPsiVal1 r (1 / 3) X
  set q₂ := hexPsiVal2 r (2 / 3) X
  set q₃ := hexPsiVal3 r X X
  set p₁ := hexPhiVal1 r (1 / 3) X X
  set p₂ := hexPhiVal2 r (2 / 3) X X
  have hq₁ : q₁ = (s + 1) * (s - 3) / (s ^ 2 - 5) := by
    dsimp only [q₁, hexPsiVal1]; rw [he13, hd1]; field_simp [hs5, hsp1, hsm3]
  have hq₂ : q₂ = 2 * (s - 3) / (s ^ 2 - 5) := by
    dsimp only [q₂, hexPsiVal2]; rw [he23, hd2]; field_simp [hs5, hsm3]
  have hq₃ : q₃ = -(s + 1) * (s - 3) ^ 2 / (2 * (s ^ 2 - 5)) := by
    dsimp only [q₃, hexPsiVal3]; rw [he1, hd3]; field_simp [hs5, hsp1, hsm3]
  have hp₁ : p₁ = -(s - 3) / 2 := by
    dsimp only [p₁, hexPhiVal1]; rw [he13, he1, hd1, hd3]; field_simp [hs5, hsp1, hsm3]
  have hp₂ : p₂ = -(s + 1) * (s - 3) / 4 := by
    dsimp only [p₂, hexPhiVal2]; rw [he23, he1, hd2, hd3]; field_simp [hs5, hsp1, hsm3]; ring
  -- Factored active finite differences `q_j - p_i` and their nonvanishing!
  have hcoe_ne : ∀ {a b : ℝ}, b - a ≠ 0 → (a : OnePoint ℝ) ≠ (b : OnePoint ℝ) :=
    fun {a b} h ↦ (projDet_ne_zero_iff.mp (by rw [projDet_coe_coe]; exact h)).symm
  have hcoe_inf : ∀ a : ℝ, (a : OnePoint ℝ) ≠ ∞ :=
    fun a ↦ projDet_ne_zero_iff.mp (by rw [projDet_coe_infty]; norm_num)
  have hq₁_0 : q₁ - 0 ≠ 0 := by
    rw [sub_zero, hq₁]; exact div_ne_zero (mul_ne_zero hsp1 hsm3) hs5
  have hq₂_0 : q₂ - 0 ≠ 0 := by
    rw [sub_zero, hq₂]; exact div_ne_zero (mul_ne_zero two_ne_zero hsm3) hs5
  have hf_q₁_p₁ : q₁ - p₁ = (s - 3) * (s + 3) * (s - 1) / (2 * (s ^ 2 - 5)) := by
    rw [hq₁, hp₁]; field_simp [hs5]; ring
  have hq₁_p₁ : q₁ - p₁ ≠ 0 := hf_q₁_p₁ ▸
    div_ne_zero (mul_ne_zero (mul_ne_zero hsm3 hsp3) hsm1) (mul_ne_zero two_ne_zero hs5)
  have hf_q₂_p₁ : q₂ - p₁ = (s - 3) * (s - 1) * (s + 1) / (2 * (s ^ 2 - 5)) := by
    rw [hq₂, hp₁]; field_simp [hs5]; ring
  have hq₂_p₁ : q₂ - p₁ ≠ 0 := hf_q₂_p₁ ▸
    div_ne_zero (mul_ne_zero (mul_ne_zero hsm3 hsm1) hsp1) (mul_ne_zero two_ne_zero hs5)
  have hf_q₃_p₁ : q₃ - p₁ = (s - 3) * (s - 1) / (s ^ 2 - 5) := by
    rw [hq₃, hp₁]; field_simp [hs5]; ring
  have hq₃_p₁ : q₃ - p₁ ≠ 0 := hf_q₃_p₁ ▸ div_ne_zero (mul_ne_zero hsm3 hsm1) hs5
  have hf_q₁_p₂ : q₁ - p₂ = (s - 3) * (s + 1) ^ 2 * (s - 1) / (4 * (s ^ 2 - 5)) := by
    rw [hq₁, hp₂]; field_simp [hs5]; ring
  have hq₁_p₂ : q₁ - p₂ ≠ 0 := hf_q₁_p₂ ▸
    div_ne_zero (mul_ne_zero (mul_ne_zero hsm3 (pow_ne_zero 2 hsp1)) hsm1)
      (mul_ne_zero (by norm_num) hs5)
  have hf_q₂_p₂ : q₂ - p₂ = (s - 3) * (s - 1) ^ 2 * (s + 3) / (4 * (s ^ 2 - 5)) := by
    rw [hq₂, hp₂]; field_simp [hs5]; ring
  have hq₂_p₂ : q₂ - p₂ ≠ 0 := hf_q₂_p₂ ▸
    div_ne_zero (mul_ne_zero (mul_ne_zero hsm3 (pow_ne_zero 2 hsm1)) hsp3)
      (mul_ne_zero (by norm_num) hs5)
  have hf_q₃_p₂ : q₃ - p₂ = (s - 3) * (s + 1) * (s - 1) ^ 2 / (4 * (s ^ 2 - 5)) := by
    rw [hq₃, hp₂]; field_simp [hs5]; ring
  have hq₃_p₂ : q₃ - p₂ ≠ 0 := hf_q₃_p₂ ▸
    div_ne_zero (mul_ne_zero (mul_ne_zero hsm3 hsp1) (pow_ne_zero 2 hsm1))
      (mul_ne_zero (by norm_num) hs5)
  have hf_q₁_1 : q₁ - 1 = -2 * (s - 1) / (s ^ 2 - 5) := by
    rw [hq₁]; field_simp [hs5]; ring
  have hq₁_1 : q₁ - 1 ≠ 0 := hf_q₁_1 ▸ div_ne_zero (mul_ne_zero (by norm_num) hsm1) hs5
  have hf_q₂_1 : q₂ - 1 = -(s - 1) ^ 2 / (s ^ 2 - 5) := by
    rw [hq₂]; field_simp [hs5]; ring
  have hq₂_1 : q₂ - 1 ≠ 0 := hf_q₂_1 ▸ div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hsm1)) hs5
  have hf_q₃_1 : q₃ - 1 = -(s - 1) ^ 3 / (2 * (s ^ 2 - 5)) := by
    rw [hq₃]; field_simp [hs5]; ring
  have hq₃_1 : q₃ - 1 ≠ 0 := hf_q₃_1 ▸
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hsm1)) (mul_ne_zero two_ne_zero hs5)
  -- Missing cross-ratios `(0, 2)` and `(2, 0)` equal `X`:
  have hcr02 : projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) = X := by
    change projCrossRatio (0 : ℝ) (p₁ : OnePoint ℝ) (q₂ : OnePoint ℝ) (q₃ : OnePoint ℝ) = X
    rw [projCrossRatio_coe, sub_zero, sub_zero, hf_q₂_p₁, hf_q₃_p₁, hq₂, hq₃, hX_s]
    field_simp [hs5, hsm1, hsp1, hsm3]; norm_num
  have hcr20 : projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) = X := by
    change projCrossRatio (p₂ : OnePoint ℝ) (1 : ℝ) ∞ (q₁ : OnePoint ℝ) = X
    rw [projCrossRatio_def]
    simp only [projDet_coe_coe, projDet_infty_coe]
    rw [hf_q₁_p₂, hf_q₁_1, hX_s]
    field_simp [hs5, hsm1, hsp1, hsm3]; norm_num
  -- Seven active cross-ratios equal `crA`, `crB`, `crC`:
  let crA := 2 * (s + 1) / ((s - 1) * (s + 3))
  let crB := 2 * (s + 3) / (s + 1) ^ 2
  let crC := (s + 1) ^ 3 / ((s - 1) * (s + 3) ^ 2)
  have hcr00 : projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) = crA := by
    change projCrossRatio (0 : ℝ) (p₁ : OnePoint ℝ) ∞ (q₁ : OnePoint ℝ) = crA
    rw [projCrossRatio_def]; simp only [projDet_coe_coe, projDet_infty_coe]
    dsimp only [crA]; rw [sub_zero, hf_q₁_p₁, hq₁]; field_simp [hs5, hsm1, hsp3, hsm3]
  have hcr22 : projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3) = crA := by
    change projCrossRatio (p₂ : OnePoint ℝ) (1 : ℝ) (q₂ : OnePoint ℝ) (q₃ : OnePoint ℝ) = crA
    rw [projCrossRatio_coe]; dsimp only [crA]; rw [hf_q₃_p₂, hf_q₂_1, hf_q₂_p₂, hf_q₃_1]
    field_simp [hs5, hsm1, hsp3, hsm3]
  have hcr01 : projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) = crB := by
    change projCrossRatio (0 : ℝ) (p₁ : OnePoint ℝ) (q₁ : OnePoint ℝ) (q₂ : OnePoint ℝ) = crB
    rw [projCrossRatio_coe]; dsimp only [crB]; rw [sub_zero, sub_zero, hf_q₁_p₁, hf_q₂_p₁, hq₁, hq₂]
    field_simp [hs5, hsm1, hsp1, hsm3]
  have hcr10 : projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) = crB := by
    change projCrossRatio (p₁ : OnePoint ℝ) (p₂ : OnePoint ℝ) ∞ (q₁ : OnePoint ℝ) = crB
    rw [projCrossRatio_def]; simp only [projDet_coe_coe, projDet_infty_coe]
    dsimp only [crB]; rw [hf_q₁_p₁, hf_q₁_p₂]; field_simp [hs5, hsm1, hsp1, hsm3]; norm_num
  have hcr21 : projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2) = crB := by
    change projCrossRatio (p₂ : OnePoint ℝ) (1 : ℝ) (q₁ : OnePoint ℝ) (q₂ : OnePoint ℝ) = crB
    rw [projCrossRatio_coe]; dsimp only [crB]; rw [hf_q₂_p₂, hf_q₁_1, hf_q₁_p₂, hf_q₂_1]
    field_simp [hs5, hsm1, hsp1, hsp3, hsm3]
  have hcr12 : projCrossRatio (φ 1) (φ 2) (ψ 2) (ψ 3) = crB := by
    change projCrossRatio (p₁ : OnePoint ℝ) (p₂ : OnePoint ℝ)
      (q₂ : OnePoint ℝ) (q₃ : OnePoint ℝ) = crB
    rw [projCrossRatio_coe]; dsimp only [crB]; rw [hf_q₃_p₁, hf_q₂_p₂, hf_q₂_p₁, hf_q₃_p₂]
    field_simp [hs5, hsm1, hsp1, hsm3]
  have hcr11 : projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2) = crC := by
    change projCrossRatio (p₁ : OnePoint ℝ) (p₂ : OnePoint ℝ)
      (q₁ : OnePoint ℝ) (q₂ : OnePoint ℝ) = crC
    rw [projCrossRatio_coe]; dsimp only [crC]; rw [hf_q₂_p₁, hf_q₁_p₂, hf_q₁_p₁, hf_q₂_p₂]
    field_simp [hs5, hsm1, hsp1, hsp3, hsm3]
  have hprod_AB : crA * crB = Real.exp (r * (1 / 3 : ℝ)) := by
    rw [hep13]; dsimp only [crA, crB]; field_simp [hsm1, hsp1, hsp3]; ring
  have hprod_BCB : crB * crC * crB = Real.exp (r * (1 / 3 : ℝ)) := by
    rw [hep13]; dsimp only [crB, crC]; field_simp [hsm1, hsp1, hsp3]; ring
  have hstep : ∀ i : Fin 3, g.toRealGrid.step i = 1 / 3 := fun i ↦ by
    fin_cases i <;> simp [RealGrid.step_def, g, threeStepUnitGrid] <;> norm_num
  have hsol : IsAlgebraicCrossRatioSolution r g.toRealGrid g.toRealGrid hexArray₁ φ ψ := by
    refine ⟨fun u v hI ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · fin_cases u <;> fin_cases v
      · exact ⟨hcoe_inf 0, hcoe_ne hq₁_0, hcoe_inf p₁, hcoe_ne hq₁_p₁⟩
      · exact ⟨hcoe_ne hq₁_0, hcoe_ne hq₂_0, hcoe_ne hq₁_p₁, hcoe_ne hq₂_p₁⟩
      · exact absurd hI Bool.false_ne_true
      · exact ⟨hcoe_inf p₁, hcoe_ne hq₁_p₁, hcoe_inf p₂, hcoe_ne hq₁_p₂⟩
      · exact ⟨hcoe_ne hq₁_p₁, hcoe_ne hq₂_p₁, hcoe_ne hq₁_p₂, hcoe_ne hq₂_p₂⟩
      · exact ⟨hcoe_ne hq₂_p₁, hcoe_ne hq₃_p₁, hcoe_ne hq₂_p₂, hcoe_ne hq₃_p₂⟩
      · exact absurd hI Bool.false_ne_true
      · exact ⟨hcoe_ne hq₁_p₂, hcoe_ne hq₂_p₂, hcoe_ne hq₁_1, hcoe_ne hq₂_1⟩
      · exact ⟨hcoe_ne hq₂_p₂, hcoe_ne hq₃_p₂, hcoe_ne hq₂_1, hcoe_ne hq₃_1⟩
    · rw [hstep u, Fin.prod_univ_three]
      fin_cases u
      · change Real.exp (r * (1 / 3)) =
          (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 0 1 = true then projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 0 2 = true then projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) else 1)
        have i0 : hexArray₁ 0 0 = true := rfl
        have i1 : hexArray₁ 0 1 = true := rfl
        have i2 : hexArray₁ 0 2 = false := rfl
        rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one,
          hcr00, hcr01, hprod_AB]
      · change Real.exp (r * (1 / 3)) =
          (if hexArray₁ 1 0 = true then projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 1 1 = true then projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 1 2 = true then projCrossRatio (φ 1) (φ 2) (ψ 2) (ψ 3) else 1)
        have i0 : hexArray₁ 1 0 = true := rfl
        have i1 : hexArray₁ 1 1 = true := rfl
        have i2 : hexArray₁ 1 2 = true := rfl
        rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
          hcr10, hcr11, hcr12, hprod_BCB]
      · change Real.exp (r * (1 / 3)) =
          (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 2 1 = true then projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 2 2 = true then projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3) else 1)
        have i0 : hexArray₁ 2 0 = false := rfl
        have i1 : hexArray₁ 2 1 = true := rfl
        have i2 : hexArray₁ 2 2 = true := rfl
        rw [i0, i1, i2, ite_eq_right Bool.false_ne_true, one_mul, ite_eq_left rfl, ite_eq_left rfl,
          hcr21, hcr22, mul_comm crB crA, hprod_AB]
    · rw [hstep v, Fin.prod_univ_three]
      fin_cases v
      · change Real.exp (r * (1 / 3)) =
          (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 1 0 = true then projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1)
        have i0 : hexArray₁ 0 0 = true := rfl
        have i1 : hexArray₁ 1 0 = true := rfl
        have i2 : hexArray₁ 2 0 = false := rfl
        rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one,
          hcr00, hcr10, hprod_AB]
      · change Real.exp (r * (1 / 3)) =
          (if hexArray₁ 0 1 = true then projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 1 1 = true then projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 2 1 = true then projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2) else 1)
        have i0 : hexArray₁ 0 1 = true := rfl
        have i1 : hexArray₁ 1 1 = true := rfl
        have i2 : hexArray₁ 2 1 = true := rfl
        rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
          hcr01, hcr11, hcr21, hprod_BCB]
      · change Real.exp (r * (1 / 3)) =
          (if hexArray₁ 0 2 = true then projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) else 1) *
          (if hexArray₁ 1 2 = true then projCrossRatio (φ 1) (φ 2) (ψ 2) (ψ 3) else 1) *
          (if hexArray₁ 2 2 = true then projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3) else 1)
        have i0 : hexArray₁ 0 2 = false := rfl
        have i1 : hexArray₁ 1 2 = true := rfl
        have i2 : hexArray₁ 2 2 = true := rfl
        rw [i0, i1, i2, ite_eq_right Bool.false_ne_true, one_mul, ite_eq_left rfl, ite_eq_left rfl,
          hcr12, hcr22, mul_comm crB crA, hprod_AB]
  -- Positivity `eq_x49` on all 7 active cells (`crA, crB, crC`):
  let P (c : ℝ) : Prop := 0 < c ∧ 0 < -(1 / r) * Real.log c⁻¹
  have hlog_sign : ∀ {c : ℝ}, 0 < c → (0 < r → 1 < c) → (r < 0 → c < 1) → P c :=
    fun {c} hc hgt hlt ↦ by
      refine ⟨hc, ?_⟩
      rw [Real.log_inv, mul_neg, neg_mul, neg_neg]
      rcases hr.lt_or_gt with hr_neg | hr_pos
      · exact mul_pos_of_neg_of_neg (one_div_neg.mpr hr_neg) (Real.log_neg hc (hlt hr_neg))
      · exact mul_pos (one_div_pos.mpr hr_pos) (Real.log_pos (hgt hr_pos))
  have hs_lt5 : 0 < r → 0 < 5 - s ^ 2 := fun hr_p ↦ by
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith [hs_sq]
  have hs_gt5 : r < 0 → 0 < s ^ 2 - 5 := fun hr_n ↦ by
    have ht1 : 1 < t := Real.one_lt_exp_iff.mpr (by linarith)
    linarith [hs_sq]
  have hsm1_pos : 0 < s - 1 := by linarith
  have hsp1_pos : 0 < s + 1 := by linarith
  have hsp3_pos : 0 < s + 3 := by linarith
  have hposA : P crA := by
    have hc : 0 < crA := by dsimp [crA]; positivity
    have hdiff : crA - 1 = (5 - s ^ 2) / ((s - 1) * (s + 3)) := by
      dsimp [crA]; field_simp [hsm1, hsp3]; ring
    refine hlog_sign hc (fun hr_p ↦ ?_) (fun hr_n ↦ ?_)
    · have hp : 0 < crA - 1 := hdiff ▸ div_pos (hs_lt5 hr_p) (mul_pos hsm1_pos hsp3_pos)
      linarith
    · have h1 : 1 - crA = (s ^ 2 - 5) / ((s - 1) * (s + 3)) := by
        rw [show 1 - crA = -(crA - 1) by ring, hdiff]; ring
      have hn : 0 < 1 - crA := h1 ▸ div_pos (hs_gt5 hr_n) (mul_pos hsm1_pos hsp3_pos)
      linarith
  have hposB : P crB := by
    have hc : 0 < crB := by dsimp [crB]; positivity
    have hdiff : crB - 1 = (5 - s ^ 2) / (s + 1) ^ 2 := by
      dsimp [crB]; field_simp [hsp1]; ring
    refine hlog_sign hc (fun hr_p ↦ ?_) (fun hr_n ↦ ?_)
    · have hp : 0 < crB - 1 := hdiff ▸ div_pos (hs_lt5 hr_p) (pow_pos hsp1_pos 2)
      linarith
    · have h1 : 1 - crB = (s ^ 2 - 5) / (s + 1) ^ 2 := by
        rw [show 1 - crB = -(crB - 1) by ring, hdiff]; ring
      have hn : 0 < 1 - crB := h1 ▸ div_pos (hs_gt5 hr_n) (pow_pos hsp1_pos 2)
      linarith
  have hposC : P crC := by
    have hc : 0 < crC := by dsimp [crC]; positivity
    have hdiff : crC - 1 = 2 * (5 - s ^ 2) / ((s - 1) * (s + 3) ^ 2) := by
      dsimp [crC]; field_simp [hsm1, hsp3]; ring
    refine hlog_sign hc (fun hr_p ↦ ?_) (fun hr_n ↦ ?_)
    · have hp : 0 < crC - 1 := hdiff ▸ div_pos (mul_pos zero_lt_two (hs_lt5 hr_p))
        (mul_pos hsm1_pos (pow_pos hsp3_pos 2))
      linarith
    · have h1 : 1 - crC = 2 * (s ^ 2 - 5) / ((s - 1) * (s + 3) ^ 2) := by
        rw [show 1 - crC = -(crC - 1) by ring, hdiff]; ring
      have hn : 0 < 1 - crC := h1 ▸ div_pos (mul_pos zero_lt_two (hs_gt5 hr_n))
        (mul_pos hsm1_pos (pow_pos hsp3_pos 2))
      linarith
  refine ⟨hX_ne, hcr02, hcr20, hsol, fun u v hI ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · change P (projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1)); rw [hcr00]; exact hposA
  · change P (projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2)); rw [hcr01]; exact hposB
  · exact absurd hI Bool.false_ne_true
  · change P (projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1)); rw [hcr10]; exact hposB
  · change P (projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2)); rw [hcr11]; exact hposC
  · change P (projCrossRatio (φ 1) (φ 2) (ψ 2) (ψ 3)); rw [hcr12]; exact hposB
  · exact absurd hI Bool.false_ne_true
  · change P (projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2)); rw [hcr21]; exact hposB
  · change P (projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3)); rw [hcr22]; exact hposA

/-- At `r = -3 * Real.log 2`, the selected `- √Disc` root `hexEqualRoot (-3 * Real.log 2)` of
`eq_x47` equals `0` (`6v_perm4.tex:1201, 1236-1238`). -/
theorem hexEqualRoot_at_critical_r : hexEqualRoot (-3 * Real.log 2) = 0 := by
  have hu := hexEqualRoot_eq_unified (-3 * Real.log 2)
  have he : Real.exp (-(-3 * Real.log 2) / 3) = 2 := by
    rw [show -(-3 * Real.log 2) / 3 = Real.log 2 by ring, Real.exp_log (by norm_num)]
  have hs : Real.sqrt (4 * (2 : ℝ) + 1) = 3 := by
    rw [show 4 * (2 : ℝ) + 1 = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  change hexEqualRoot (-3 * Real.log 2) = _ at hu
  rw [hu, he, hs]; norm_num

/-- **Disproof of the gauge `φ(0) = 0, φ(1) = 1, ψ(0) = ∞` at `r = -3 * Real.log 2`
(`6v_perm4.tex:1179, 1201-1204`)**: on the equally-spaced `3 × 3` grid `x = y = (0, 1/3, 2/3, 1)`,
no pair `(φ, ψ)` solving `IsAlgebraicCrossRatioSolution (-3 * Real.log 2)` on `hexArray₁` can
simultaneously satisfy `φ 0 = 0`, `φ 3 = 1`, and `ψ 0 = ∞`. -/
theorem not_hex_gauge_at_critical_r :
    let g := threeStepUnitGrid (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
    ¬ ∃ (φ ψ : Fin 4 → OnePoint ℝ),
      φ 0 = (0 : ℝ) ∧ φ 3 = (1 : ℝ) ∧ ψ 0 = ∞ ∧
      IsAlgebraicCrossRatioSolution (-3 * Real.log 2) g.toRealGrid g.toRealGrid hexArray₁ φ ψ := by
  intro g ⟨φ, ψ, hφ0, hφ3, hψ0, hsol⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_ne : -3 * Real.log 2 ≠ 0 := by linarith
  have he_step : Real.exp ((-3 * Real.log 2) * (1 / 3 : ℝ)) = 1 / 2 := by
    rw [show (-3 * Real.log 2) * (1 / 3 : ℝ) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  by_cases hψ3_0 : ψ 3 = (0 : ℝ)
  · -- If `ψ 3 = 0`, Row 0 gives `p₂ = -q₁` while Col 2 gives `p₂ (q₁ - 1) / (q₁ - p₂) = 1 / 2`,
    -- forcing `q₁ = 0`, contradicting active cell `(0, 0)`!
    have hs0 : g.toRealGrid.step 0 = 1 / 3 := by simp [RealGrid.step_def, g, threeStepUnitGrid]
    have hs2 : g.toRealGrid.step 2 = 1 / 3 := by
      simp [RealGrid.step_def, g, threeStepUnitGrid]; norm_num
    have hφ1_ni : φ 1 ≠ ∞ := hψ0 ▸ (show φ 1 ≠ ψ 0 from (hsol.1 0 0 rfl).2.2.1)
    have hφ2_ni : φ 2 ≠ ∞ := hψ0 ▸ (show φ 2 ≠ ψ 0 from (hsol.1 1 0 rfl).2.2.1)
    have hψ1_ni : ψ 1 ≠ ∞ := by
      intro hinf
      have hr0 := hsol.2.2 0
      rw [hs0, he_step, Fin.prod_univ_three] at hr0
      change (1 / 2 : ℝ) =
        (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
        (if hexArray₁ 1 0 = true then projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) else 1) *
        (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1) at hr0
      have i0 : hexArray₁ 0 0 = true := rfl
      have i1 : hexArray₁ 1 0 = true := rfl
      have i2 : hexArray₁ 2 0 = false := rfl
      rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one,
        hψ0, hinf, projCrossRatio_def, projCrossRatio_def] at hr0
      have hd0 : projDet ∞ (φ 0) = 1 := by rw [hφ0]; exact projDet_infty_coe 0
      have hd1 : projDet ∞ (φ 1) = 1 := by
        induction h : φ 1 using OnePoint.rec with
        | infty => exact absurd h hφ1_ni
        | coe z => exact projDet_infty_coe z
      have hd2 : projDet ∞ (φ 2) = 1 := by
        induction h : φ 2 using OnePoint.rec with
        | infty => exact absurd h hφ2_ni
        | coe z => exact projDet_infty_coe z
      rw [hd0, hd1, hd2] at hr0; norm_num at hr0
    have hψ2_ni : ψ 2 ≠ ∞ := by
      intro hinf
      obtain ⟨p₁, hp₁⟩ : ∃ z : ℝ, φ 1 = z := by
        induction h : φ 1 using OnePoint.rec with
        | infty => exact absurd h hφ1_ni
        | coe z => exact ⟨z, rfl⟩
      obtain ⟨q₁, hq₁⟩ : ∃ z : ℝ, ψ 1 = z := by
        induction h : ψ 1 using OnePoint.rec with
        | infty => exact absurd h hψ1_ni
        | coe z => exact ⟨z, rfl⟩
      have hq₁_ne0 : q₁ ≠ 0 := fun h ↦
        (show φ 0 ≠ ψ 1 from (hsol.1 0 0 rfl).2.1) (by rw [hφ0, hq₁, h])
      have hq₁_p₁ : q₁ - p₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
        (show φ 1 ≠ ψ 1 from (hsol.1 0 0 rfl).2.2.2) (by rw [hp₁, hq₁, h])
      have hc0 := hsol.2.1 0
      rw [hs0, he_step, Fin.prod_univ_three] at hc0
      change (1 / 2 : ℝ) =
        (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
        (if hexArray₁ 0 1 = true then projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) else 1) *
        (if hexArray₁ 0 2 = true then projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) else 1) at hc0
      have i0 : hexArray₁ 0 0 = true := rfl
      have i1 : hexArray₁ 0 1 = true := rfl
      have i2 : hexArray₁ 0 2 = false := rfl
      rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one,
        hφ0, hp₁, hψ0, hq₁, hinf, projCrossRatio_def, projCrossRatio_def] at hc0
      simp only [projDet_coe_coe, projDet_infty_coe, sub_zero] at hc0
      have hp1 : q₁ * 1 / (1 * (q₁ - p₁)) * (1 * (q₁ - p₁) / (q₁ * 1)) = 1 := by
        field_simp [hq₁_ne0, hq₁_p₁]
      rw [hp1] at hc0; norm_num at hc0
    obtain ⟨p₁, hp₁⟩ : ∃ z : ℝ, φ 1 = z := by
      induction h : φ 1 using OnePoint.rec with
      | infty => exact absurd h hφ1_ni
      | coe z => exact ⟨z, rfl⟩
    obtain ⟨p₂, hp₂⟩ : ∃ z : ℝ, φ 2 = z := by
      induction h : φ 2 using OnePoint.rec with
      | infty => exact absurd h hφ2_ni
      | coe z => exact ⟨z, rfl⟩
    obtain ⟨q₁, hq₁⟩ : ∃ z : ℝ, ψ 1 = z := by
      induction h : ψ 1 using OnePoint.rec with
      | infty => exact absurd h hψ1_ni
      | coe z => exact ⟨z, rfl⟩
    obtain ⟨q₂, hq₂⟩ : ∃ z : ℝ, ψ 2 = z := by
      induction h : ψ 2 using OnePoint.rec with
      | infty => exact absurd h hψ2_ni
      | coe z => exact ⟨z, rfl⟩
    have hq₁_ne0 : q₁ ≠ 0 := fun h ↦
      (show φ 0 ≠ ψ 1 from (hsol.1 0 0 rfl).2.1) (by rw [hφ0, hq₁, h])
    have hq₁_p₁ : q₁ - p₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
      (show φ 1 ≠ ψ 1 from (hsol.1 0 0 rfl).2.2.2) (by rw [hp₁, hq₁, h])
    have hq₁_p₂ : q₁ - p₂ ≠ 0 := sub_ne_zero.mpr fun h ↦
      (show φ 2 ≠ ψ 1 from (hsol.1 1 0 rfl).2.2.2) (by rw [hp₂, hq₁, h])
    have hq₂_p₂ : q₂ - p₂ ≠ 0 := sub_ne_zero.mpr fun h ↦
      (show φ 2 ≠ ψ 2 from (hsol.1 1 1 rfl).2.2.2) (by rw [hp₂, hq₂, h])
    have hq₂_1 : q₂ - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦
      (show φ 3 ≠ ψ 2 from (hsol.1 2 1 rfl).2.2.2) (by rw [hφ3, hq₂, h])
    have hr0 := hsol.2.2 0
    rw [hs0, he_step, Fin.prod_univ_three] at hr0
    change (1 / 2 : ℝ) =
      (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 1 0 = true then projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1) at hr0
    have r00 : hexArray₁ 0 0 = true := rfl
    have r10 : hexArray₁ 1 0 = true := rfl
    have r20 : hexArray₁ 2 0 = false := rfl
    rw [r00, r10, r20, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one,
      hφ0, hp₁, hp₂, hψ0, hq₁, projCrossRatio_def, projCrossRatio_def] at hr0
    simp only [projDet_coe_coe, projDet_infty_coe] at hr0
    have hp₂_eq : p₂ = -q₁ := by
      field_simp [hq₁_p₁, hq₁_p₂] at hr0; linarith
    have hc2 := hsol.2.1 2
    rw [hs2, he_step, Fin.prod_univ_three] at hc2
    change (1 / 2 : ℝ) =
      (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1) *
      (if hexArray₁ 2 1 = true then projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2) else 1) *
      (if hexArray₁ 2 2 = true then projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3) else 1) at hc2
    have c20 : hexArray₁ 2 0 = false := rfl
    have c21 : hexArray₁ 2 1 = true := rfl
    have c22 : hexArray₁ 2 2 = true := rfl
    rw [c20, c21, c22, ite_eq_right Bool.false_ne_true, one_mul, ite_eq_left rfl, ite_eq_left rfl,
      hp₂, hφ3, hq₁, hq₂, hψ3_0, projCrossRatio_coe, projCrossRatio_coe] at hc2
    have hc2_simp : (1 / 2 : ℝ) = p₂ * (q₁ - 1) / (q₁ - p₂) := by
      rw [hc2]; field_simp [hq₁_p₂, hq₂_p₂, hq₂_1]; ring
    rw [hp₂_eq] at hc2_simp
    have h2q : q₁ - -q₁ ≠ 0 := by intro h0; apply hq₁_ne0; linarith
    field_simp [h2q] at hc2_simp
    apply hq₁_ne0; nlinarith
  · -- If `ψ 3 ≠ 0`, `hex_system_reconstruction` forces `X = Y = 3`, which gives `φ 1 = ψ 1 = 3`!
    have hrec := hex_system_reconstruction hr_ne (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsol hφ0 hφ3 hψ0 hψ3_0
    set X := projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3)
    set Y := projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1)
    obtain ⟨hX_ne, _, _, _, _, hφ_eq, hψ_eq, _, _, hb1, hb2⟩ := hrec
    obtain ⟨hY_lin, hQ0⟩ := (hexBilinear_iff_linear_and_quadratic hr_ne (by norm_num)).mp ⟨hb1, hb2⟩
    let L2 := Real.log 2
    have hL2 : Real.exp L2 = 2 := Real.exp_log (by norm_num)
    have h2L2 : Real.exp (L2 + L2) = 4 := by rw [Real.exp_add, hL2]; norm_num
    have h3L2 : Real.exp (L2 + (L2 + L2)) = 8 := by rw [Real.exp_add, hL2, h2L2]; norm_num
    have h4L2 : Real.exp ((L2 + L2) + (L2 + L2)) = 16 := by rw [Real.exp_add, h2L2]; norm_num
    have he13 : Real.exp (-(-3 * L2) * (1 / 3 : ℝ)) = 2 := by
      rw [show -(-3 * L2) * (1 / 3 : ℝ) = L2 by ring, hL2]
    have he23 : Real.exp (-(-3 * L2) * (2 / 3 : ℝ)) = 4 := by
      rw [show -(-3 * L2) * (2 / 3 : ℝ) = L2 + L2 by ring, h2L2]
    have he1 : Real.exp (-(-3 * L2)) = 8 := by
      rw [show -(-3 * L2) = L2 + (L2 + L2) by ring, h3L2]
    have he_d1 : Real.exp (-(-3 * L2) * (2 / 3 - 1 / 3 : ℝ)) = 2 := by
      rw [show -(-3 * L2) * (2 / 3 - 1 / 3 : ℝ) = L2 by ring, hL2]
    have he_d2 : Real.exp (-(-3 * L2) * (1 - 1 / 3 : ℝ)) = 4 := by
      rw [show -(-3 * L2) * (1 - 1 / 3 : ℝ) = L2 + L2 by ring, h2L2]
    have he_d3 : Real.exp (-(-3 * L2) * (2 / 3 - 1 / 3 + 2 / 3 - 1 / 3 : ℝ)) = 4 := by
      rw [show -(-3 * L2) * (2 / 3 - 1 / 3 + 2 / 3 - 1 / 3 : ℝ) = L2 + L2 by ring, h2L2]
    have he_d4 : Real.exp (-(-3 * L2) * (1 + 2 / 3 - 1 / 3 : ℝ)) = 16 := by
      rw [show -(-3 * L2) * (1 + 2 / 3 - 1 / 3 : ℝ) = (L2 + L2) + (L2 + L2) by ring, h4L2]
    have he_d5 : Real.exp (-(-3 * L2) * (1 - 1 / 3 + 2 / 3 - 1 / 3 : ℝ)) = 8 := by
      rw [show -(-3 * L2) * (1 - 1 / 3 + 2 / 3 - 1 / 3 : ℝ) = L2 + (L2 + L2) by ring, h3L2]
    have he_d6 : Real.exp (-(-3 * L2) * (2 / 3 + 2 / 3 - 1 / 3 : ℝ)) = 8 := by
      rw [show -(-3 * L2) * (2 / 3 + 2 / 3 - 1 / 3 : ℝ) = L2 + (L2 + L2) by ring, h3L2]
    have hY_eq_X : Y = X := by
      rw [hY_lin]; dsimp only [hexLinearY]
      change (Real.exp (-(-3 * L2) * (1 - 1 / 3)) + Real.exp (-(-3 * L2) * (2 / 3)) -
        Real.exp (-(-3 * L2) * (1 - 1 / 3)) - Real.exp (-(-3 * L2) * (2 / 3)) +
        X * (1 - Real.exp (-(-3 * L2) * (2 / 3 - 1 / 3)))) /
        (1 - Real.exp (-(-3 * L2) * (2 / 3 - 1 / 3))) = X
      rw [he_d2, he23, he_d1]; norm_num
    have hX_eq3 : X = 3 := by
      change hexQuadraticPoly (-3 * L2) (1 / 3) (2 / 3) (1 / 3) (2 / 3) X = 0 at hQ0
      dsimp only [hexQuadraticPoly] at hQ0
      rw [he_d1, he_d2, he23, he_d3, he_d4, he_d5, he_d6, he1] at hQ0
      have hfac : X * (X - 3) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hX_ne)
    have hφ1_3 : φ 1 = (3 : ℝ) := by
      rw [hφ_eq]; change hexPhiVec (-3 * L2) (1 / 3) (2 / 3) X Y 1 = (3 : ℝ)
      dsimp only [hexPhiVec, hexPhiVal1]
      simp only [Matrix.cons_val_one]
      rw [he13, he1, hY_eq_X, hX_eq3]; norm_num
    have hψ1_3 : ψ 1 = (3 : ℝ) := by
      rw [hψ_eq]; change hexPsiVec (-3 * L2) (1 / 3) (2 / 3) X Y 1 = (3 : ℝ)
      dsimp only [hexPsiVec, hexPsiVal1]
      simp only [Matrix.cons_val_one]
      rw [he13, hY_eq_X, hX_eq3]; norm_num
    exact (show φ 1 ≠ ψ 1 from (hsol.1 0 0 rfl).2.2.2) (hφ1_3.trans hψ1_3.symm)

/-- **Projective solution at the critical point `r = -3 * Real.log 2` (`6v_perm4.tex:1226-1238`)**:
at `r = -3 * Real.log 2` (`X = Y = 0`), the projective vectors `φ = (0, 1/4, 1/2, ∞)` and
`ψ = (∞, -1/2, -1/4, 0)` (which satisfy `φ 3 = ψ 0 = ∞` and `φ 0 = ψ 3 = 0` on the inactive
corners `(2, 0)` and `(0, 2)`) solve `IsAlgebraicCrossRatioSolution`, realize missing cross-ratios
`(0, 0)`, and satisfy strict cell positivity `eq_x49` on all 7 active cells! -/
theorem hex_equal_grid_critical_solution :
    let g := threeStepUnitGrid (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
    let φ : Fin 4 → OnePoint ℝ :=
      ![((0 : ℝ) : OnePoint ℝ), ((1 / 4 : ℝ) : OnePoint ℝ), ((1 / 2 : ℝ) : OnePoint ℝ), ∞]
    let ψ : Fin 4 → OnePoint ℝ :=
      ![∞, ((-1 / 2 : ℝ) : OnePoint ℝ), ((-1 / 4 : ℝ) : OnePoint ℝ), ((0 : ℝ) : OnePoint ℝ)]
    projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) = 0 ∧
      projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) = 0 ∧
      IsAlgebraicCrossRatioSolution (-3 * Real.log 2) g.toRealGrid g.toRealGrid hexArray₁ φ ψ ∧
      ∀ u v : Fin 3, hexArray₁ u v = true →
        0 < projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ) ∧
        0 < -(1 / (-3 * Real.log 2)) * Real.log
          (projCrossRatio (φ u.castSucc) (φ u.succ) (ψ v.castSucc) (ψ v.succ))⁻¹ := by
  intro g φ ψ
  have he_step : Real.exp ((-3 * Real.log 2) * (1 / 3 : ℝ)) = 1 / 2 := by
    rw [show (-3 * Real.log 2) * (1 / 3 : ℝ) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hstep : ∀ i : Fin 3, g.toRealGrid.step i = 1 / 3 := fun i ↦ by
    fin_cases i <;> simp [RealGrid.step_def, g, threeStepUnitGrid] <;> norm_num
  have hne_pair : ∀ {a b : OnePoint ℝ}, projDet a b ≠ 0 → a ≠ b :=
    fun h ↦ projDet_ne_zero_iff.mp h
  have hc02 : projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) = 0 := by
    dsimp [φ, ψ]; rw [projCrossRatio_def]; simp
  have hc20 : projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) = 0 := by
    dsimp [φ, ψ]; rw [projCrossRatio_def]; simp
  have hc00 : projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) = 2 / 3 := by
    dsimp [φ, ψ]; rw [projCrossRatio_def]; simp; norm_num
  have hc01 : projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) = 3 / 4 := by
    dsimp [φ, ψ]; rw [projCrossRatio_def]; simp; norm_num
  have hc10 : projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) = 3 / 4 := by
    dsimp [φ, ψ]; rw [projCrossRatio_def]; simp; norm_num
  have hc11 : projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2) = 8 / 9 := by
    dsimp [φ, ψ]; rw [projCrossRatio_def]; simp; norm_num
  have hc12 : projCrossRatio (φ 1) (φ 2) (ψ 2) (ψ 3) = 3 / 4 := by
    dsimp [φ, ψ]; rw [projCrossRatio_def]; simp; norm_num
  have hc21 : projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2) = 3 / 4 := by
    dsimp [φ, ψ]; rw [projCrossRatio_def]; simp; norm_num
  have hc22 : projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3) = 2 / 3 := by
    dsimp [φ, ψ]; rw [projCrossRatio_def]; simp; norm_num
  have hsol :
      IsAlgebraicCrossRatioSolution (-3 * Real.log 2) g.toRealGrid g.toRealGrid hexArray₁ φ ψ := by
    refine ⟨fun u v hI ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · fin_cases u <;> fin_cases v
      · exact ⟨hne_pair (by dsimp [φ, ψ]; simp), hne_pair (by dsimp [φ, ψ]; simp),
          hne_pair (by dsimp [φ, ψ]; simp), hne_pair (by dsimp [φ, ψ]; simp; norm_num)⟩
      · exact ⟨hne_pair (by dsimp [φ, ψ]; simp), hne_pair (by dsimp [φ, ψ]; simp),
          hne_pair (by dsimp [φ, ψ]; simp; norm_num), hne_pair (by dsimp [φ, ψ]; simp; norm_num)⟩
      · exact absurd hI Bool.false_ne_true
      · exact ⟨hne_pair (by dsimp [φ, ψ]; simp), hne_pair (by dsimp [φ, ψ]; simp; norm_num),
          hne_pair (by dsimp [φ, ψ]; simp), hne_pair (by dsimp [φ, ψ]; simp; norm_num)⟩
      · exact ⟨hne_pair (by dsimp [φ, ψ]; simp; norm_num),
          hne_pair (by dsimp [φ, ψ]; simp; norm_num),
          hne_pair (by dsimp [φ, ψ]; simp; norm_num),
          hne_pair (by dsimp [φ, ψ]; simp; norm_num)⟩
      · exact ⟨hne_pair (by dsimp [φ, ψ]; simp; norm_num), hne_pair (by dsimp [φ, ψ]; simp),
          hne_pair (by dsimp [φ, ψ]; simp; norm_num), hne_pair (by dsimp [φ, ψ]; simp)⟩
      · exact absurd hI Bool.false_ne_true
      · exact ⟨hne_pair (by dsimp [φ, ψ]; simp; norm_num),
          hne_pair (by dsimp [φ, ψ]; simp; norm_num),
          hne_pair (by dsimp [φ, ψ]; simp), hne_pair (by dsimp [φ, ψ]; simp)⟩
      · exact ⟨hne_pair (by dsimp [φ, ψ]; simp; norm_num), hne_pair (by dsimp [φ, ψ]; simp),
          hne_pair (by dsimp [φ, ψ]; simp), hne_pair (by dsimp [φ, ψ]; simp)⟩
    · rw [hstep u, he_step, Fin.prod_univ_three]
      fin_cases u
      · change (1 / 2 : ℝ) =
          (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 0 1 = true then projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 0 2 = true then projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) else 1)
        have i0 : hexArray₁ 0 0 = true := rfl
        have i1 : hexArray₁ 0 1 = true := rfl
        have i2 : hexArray₁ 0 2 = false := rfl
        rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
          mul_one, hc00, hc01]
        norm_num
      · change (1 / 2 : ℝ) =
          (if hexArray₁ 1 0 = true then projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 1 1 = true then projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 1 2 = true then projCrossRatio (φ 1) (φ 2) (ψ 2) (ψ 3) else 1)
        have i0 : hexArray₁ 1 0 = true := rfl
        have i1 : hexArray₁ 1 1 = true := rfl
        have i2 : hexArray₁ 1 2 = true := rfl
        rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hc10, hc11, hc12]
        norm_num
      · change (1 / 2 : ℝ) =
          (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 2 1 = true then projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 2 2 = true then projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3) else 1)
        have i0 : hexArray₁ 2 0 = false := rfl
        have i1 : hexArray₁ 2 1 = true := rfl
        have i2 : hexArray₁ 2 2 = true := rfl
        rw [i0, i1, i2, ite_eq_right Bool.false_ne_true, one_mul, ite_eq_left rfl,
          ite_eq_left rfl, hc21, hc22]
        norm_num
    · rw [hstep v, he_step, Fin.prod_univ_three]
      fin_cases v
      · change (1 / 2 : ℝ) =
          (if hexArray₁ 0 0 = true then projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 1 0 = true then projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1) else 1) *
          (if hexArray₁ 2 0 = true then projCrossRatio (φ 2) (φ 3) (ψ 0) (ψ 1) else 1)
        have i0 : hexArray₁ 0 0 = true := rfl
        have i1 : hexArray₁ 1 0 = true := rfl
        have i2 : hexArray₁ 2 0 = false := rfl
        rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
          mul_one, hc00, hc10]
        norm_num
      · change (1 / 2 : ℝ) =
          (if hexArray₁ 0 1 = true then projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 1 1 = true then projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2) else 1) *
          (if hexArray₁ 2 1 = true then projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2) else 1)
        have i0 : hexArray₁ 0 1 = true := rfl
        have i1 : hexArray₁ 1 1 = true := rfl
        have i2 : hexArray₁ 2 1 = true := rfl
        rw [i0, i1, i2, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hc01, hc11, hc21]
        norm_num
      · change (1 / 2 : ℝ) =
          (if hexArray₁ 0 2 = true then projCrossRatio (φ 0) (φ 1) (ψ 2) (ψ 3) else 1) *
          (if hexArray₁ 1 2 = true then projCrossRatio (φ 1) (φ 2) (ψ 2) (ψ 3) else 1) *
          (if hexArray₁ 2 2 = true then projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3) else 1)
        have i0 : hexArray₁ 0 2 = false := rfl
        have i1 : hexArray₁ 1 2 = true := rfl
        have i2 : hexArray₁ 2 2 = true := rfl
        rw [i0, i1, i2, ite_eq_right Bool.false_ne_true, one_mul, ite_eq_left rfl,
          ite_eq_left rfl, hc12, hc22]
        norm_num
  have hr_neg : -3 * Real.log 2 < 0 := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num); linarith
  let Pc (c : ℝ) : Prop := 0 < c ∧ 0 < -(1 / (-3 * Real.log 2)) * Real.log c⁻¹
  have hpos_unit : ∀ {c : ℝ}, 0 < c → c < 1 → Pc c := fun {c} hc0 hc1 ↦ by
    refine ⟨hc0, ?_⟩
    rw [Real.log_inv, mul_neg, neg_mul, neg_neg]
    exact mul_pos_of_neg_of_neg (one_div_neg.mpr hr_neg) (Real.log_neg hc0 hc1)
  have hp23 : Pc (2 / 3) := hpos_unit (by norm_num) (by norm_num)
  have hp34 : Pc (3 / 4) := hpos_unit (by norm_num) (by norm_num)
  have hp89 : Pc (8 / 9) := hpos_unit (by norm_num) (by norm_num)
  refine ⟨hc02, hc20, hsol, fun u v hI ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · change Pc (projCrossRatio (φ 0) (φ 1) (ψ 0) (ψ 1)); rw [hc00]; exact hp23
  · change Pc (projCrossRatio (φ 0) (φ 1) (ψ 1) (ψ 2)); rw [hc01]; exact hp34
  · exact absurd hI Bool.false_ne_true
  · change Pc (projCrossRatio (φ 1) (φ 2) (ψ 0) (ψ 1)); rw [hc10]; exact hp34
  · change Pc (projCrossRatio (φ 1) (φ 2) (ψ 1) (ψ 2)); rw [hc11]; exact hp89
  · change Pc (projCrossRatio (φ 1) (φ 2) (ψ 2) (ψ 3)); rw [hc12]; exact hp34
  · exact absurd hI Bool.false_ne_true
  · change Pc (projCrossRatio (φ 2) (φ 3) (ψ 1) (ψ 2)); rw [hc21]; exact hp34
  · change Pc (projCrossRatio (φ 2) (φ 3) (ψ 2) (ψ 3)); rw [hc22]; exact hp23

/-- Positive root `(√5 - 1) / 6` of the `r → 0` rescaled quadratic `X₀² + (1/3) X₀ - 1/9 = 0`
(`eq_x50`, `6v_perm4.tex:1240-1246`). -/
def hexAsymptoticRoot : ℝ := (Real.sqrt 5 - 1) / 6

/-- **Asymptotic `r → 0` rescaling `X = 1 + r X_{[0]}` (`eq_x50`, `6v_perm4.tex:1240-1246`)**:
`hexAsymptoticRoot = (√5 - 1) / 6` is the unique positive root of `X₀² + (1/3) X₀ - 1/9 = 0`, and
`(hexEqualRoot r - 1) / r → hexAsymptoticRoot` as `r → 0` (`𝓝[≠] 0`). -/
theorem tendsto_hexEqualRoot_rescaled :
    0 < hexAsymptoticRoot ∧
      hexAsymptoticRoot ^ 2 + (1 / 3) * hexAsymptoticRoot - 1 / 9 = 0 ∧
      (∀ x : ℝ, 0 < x → x ^ 2 + (1 / 3) * x - 1 / 9 = 0 → x = hexAsymptoticRoot) ∧
      Tendsto (fun r ↦ (hexEqualRoot r - 1) / r) (𝓝[≠] 0) (𝓝 hexAsymptoticRoot) := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt1 : 1 < Real.sqrt 5 := by nlinarith [hs5_sq, Real.sqrt_nonneg 5]
  have hpos : 0 < hexAsymptoticRoot := by dsimp [hexAsymptoticRoot]; linarith
  have hquad : hexAsymptoticRoot ^ 2 + (1 / 3) * hexAsymptoticRoot - 1 / 9 = 0 := by
    dsimp [hexAsymptoticRoot]; linear_combination (1 / 36) * hs5_sq
  have huniq : ∀ x : ℝ, 0 < x → x ^ 2 + (1 / 3) * x - 1 / 9 = 0 → x = hexAsymptoticRoot := by
    intro x hx hx_eq
    have hfac : (x - hexAsymptoticRoot) * (x + (Real.sqrt 5 + 1) / 6) = 0 := by
      dsimp [hexAsymptoticRoot]; linear_combination hx_eq - (1 / 36) * hs5_sq
    have hpos_r : x + (Real.sqrt 5 + 1) / 6 ≠ 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos_r)
  refine ⟨hpos, hquad, huniq, ?_⟩
  -- First prove `(Real.exp (-r / 3) - 1) / (-r / 3) → 1` along `𝓝[≠] 0`!
  have hr0 : Tendsto (fun r : ℝ ↦ r) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds fun ⦃_⦄ a ↦ a
  have hu0 : Tendsto (fun r : ℝ ↦ -r / 3) (𝓝[≠] 0) (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (-0 / 3) by norm_num]
    exact hr0.neg.div_const 3
  have hexp_slope : Tendsto (fun r : ℝ ↦ (Real.exp (-r / 3) - 1) / (-r / 3))
      (𝓝[≠] 0) (𝓝 1) := by
    have herr0 : Tendsto (fun r : ℝ ↦ (Real.exp (-r / 3) - 1 - (-r / 3)) / (-r / 3))
        (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r ↦ 2 * |-r / 3|) ?_ ?_
      · have hev : ∀ᶠ r : ℝ in 𝓝[≠] 0, |-r / 3| ≤ 1 / 2 := by
          have hlt : ∀ᶠ r : ℝ in 𝓝[≠] 0, |-r / 3 - 0| < 1 / 2 := by
            simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hu0 (1 / 2) (by norm_num)
          exact hlt.mono fun r hr ↦ (by simpa only [sub_zero] using hr.le)
        filter_upwards [hev, self_mem_nhdsWithin] with r hu_le hr_ne
        have hr_ne' : r ≠ 0 := hr_ne
        set u := -r / 3
        have hu_ne : u ≠ 0 := fun h0 ↦ hr_ne' (by dsimp [u] at h0; linarith)
        have hlo : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
        have h1mu : 0 < 1 - u := by linarith [(abs_le.mp hu_le).2]
        have hhi : Real.exp u - 1 - u ≤ 2 * u ^ 2 := by
          have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
          have h2 : (1 - u) * Real.exp u ≤ 1 := by
            calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
              _ = Real.exp (-u + u) := (Real.exp_add (-u) u).symm
              _ = 1 := by simp
          have h3 : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ h1mu).mpr (by linarith)
          have h4 : 1 / (1 - u) - 1 - u = u ^ 2 / (1 - u) := by field_simp [h1mu.ne']; ring
          have h5 : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
            rw [div_le_iff₀ h1mu]; nlinarith [sq_nonneg u, (abs_le.mp hu_le).2]
          linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hlo]
        have hbd := div_le_div_of_nonneg_right hhi (abs_nonneg u)
        have hrhs : 2 * u ^ 2 / |u| = 2 * |u| := by
          rw [← sq_abs u, sq, ← mul_assoc, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hu_ne)]
        exact hrhs ▸ hbd
      · rw [show (𝓝 (0 : ℝ)) = 𝓝 (2 * |0|) by simp]
        exact ((continuous_abs.tendsto (0 : ℝ)).comp hu0).const_mul 2
    have hmain : Tendsto (fun r : ℝ ↦ (Real.exp (-r / 3) - 1 - (-r / 3)) / (-r / 3) + 1)
        (𝓝[≠] 0) (𝓝 1) := by
      rw [show (𝓝 (1 : ℝ)) = 𝓝 (0 + 1) by norm_num]
      exact herr0.add tendsto_const_nhds
    refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr_ne
    have hr_ne' : r ≠ 0 := hr_ne
    have hu_ne : -r / 3 ≠ 0 := fun h0 ↦ hr_ne' (by linarith)
    field_simp [hu_ne]; ring
  have hsqrt_tend : Tendsto (fun r : ℝ ↦ (Real.sqrt (4 * Real.exp (-r / 3) + 1) - 1) / 6)
      (𝓝[≠] 0) (𝓝 hexAsymptoticRoot) := by
    have hlim : hexAsymptoticRoot = (Real.sqrt (4 * Real.exp 0 + 1) - 1) / 6 := by
      dsimp [hexAsymptoticRoot]; norm_num
    rw [hlim]
    exact ((((Real.continuous_sqrt.tendsto _).comp
      (((Real.continuous_exp.tendsto 0).comp hu0).const_mul 4 |>.add tendsto_const_nhds)).sub
      tendsto_const_nhds).div_const 6)
  have hprod := hexp_slope.mul hsqrt_tend
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr_ne
  have hr_ne' : r ≠ 0 := hr_ne
  have hu_ne : -r / 3 ≠ 0 := fun h0 ↦ hr_ne' (by linarith)
  have hunif := hexEqualRoot_eq_unified r
  change hexEqualRoot r = _ at hunif
  rw [hunif]
  field_simp [hr_ne', hu_ne]; ring

end Papers.arxiv_2408_14446
end
