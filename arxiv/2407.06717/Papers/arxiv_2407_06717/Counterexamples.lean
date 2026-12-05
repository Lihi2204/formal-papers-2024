module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Acoustic axes conditions
   revised", arXiv:2407.06717 (v1), https://arxiv.org/abs/2407.06717. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06717.IsotropicAndCubic
public import Papers.arxiv_2407_06717.RthcCrystals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crystal Hierarchy Bridges, Source-Errata Counterexamples, and Non-Vacuity Witnesses

This module establishes the exact Hooke elasticity-tensor specialization identities linking the
orthorhombic, tetragonal, hexagonal, cubic, and isotropic symmetry classes, provides compiling
Born-stable crystal counterexamples for all minor typographical and boundary-case discrepancies in
Yakov Itin, *Acoustic axes conditions revised* (`arXiv:2407.06717v1`), and constructs joint
intended-domain witnesses under standard Lean axioms.

## Main declarations

- **Crystal symmetry-hierarchy bridges**: `orthorhombicTensor_cubic_eq`,
  `hexagonalTensor_isotropic_eq`, and `tetragonalTensor_cubic_eq`.
- **Born-stable crystal counterexamples**:
  - `counterexample_printed_cubic_discriminant`
  - `counterexample_printed_norris_diagonal`
  - `counterexample_printed_isotropic_speed_and_traces`
  - `counterexample_cubic_entry_gamma_vs_delta`, `counterexample_cubic_xi_zero_face_diagonal`,
    and `counterexample_cubic_xi_neg_one_face_diagonal`
  - `counterexample_printed_cubic_rthc_params`, `counterexample_printed_rthc_transverse_sigma`,
    `counterexample_hexagonal_y_axis_not_acousticAxis`, `counterexample_rthc_xyPlane_r12_zero`,
    and `counterexample_rthc_xyPlane_six_axes`.
- **Intended-domain joint non-vacuity witnesses**:
  `exists_bornStable_prolate_oblate_spherical_axes`,
  `exists_bornStable_orthorhombic_four_oblique_axes`, and
  `exists_bornStable_hexagonal_conic`.

## Source correspondence

Sections 2, 3.4, 7.1, 7.2, and 7.3 (`ac-ax8`, `Nor5`, `iso-chris`–`iso4x`, `cub-Cau-Christof`–
`cub-ax`, and `RTHC1`–`RTHC16`) of `arXiv:2407.06717v1`.
-/

public section

namespace Papers.arxiv_2407_06717

open Matrix Polynomial

/-! ### Private Helpers -/

private lemma dotProduct_fin_three (u v : Fin 3 → ℝ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma hookeTensor_eq_of_voigtMatrix_eq {W₁ W₂ : Elasticity.FourthOrderTensor (Fin 3)}
    (h₁ : Elasticity.HasMinorSymm W₁) (h₂ : Elasticity.HasMinorSymm W₂)
    (hv : Elasticity.voigtMatrixOfTensor W₁ = Elasticity.voigtMatrixOfTensor W₂) :
    W₁ = W₂ := by
  have hL : ∀ (W : Elasticity.FourthOrderTensor (Fin 3)), Elasticity.HasMinorSymm W →
      ∀ i j k l : Fin 3,
        W (Elasticity.voigtIdx (voigtPairIdx i j)).1
          (Elasticity.voigtIdx (voigtPairIdx i j)).2 k l = W i j k l := by
    intro W hW i j k l
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, voigtPairIdx_def,
        Elasticity.voigtIdx_def] <;>
      first | rfl | exact (Elasticity.hasMinorSymm_iff.mp hW _ _ k l).1
  have hR : ∀ (W : Elasticity.FourthOrderTensor (Fin 3)), Elasticity.HasMinorSymm W →
      ∀ i j k l : Fin 3,
        W i j (Elasticity.voigtIdx (voigtPairIdx k l)).1
          (Elasticity.voigtIdx (voigtPairIdx k l)).2 = W i j k l := by
    intro W hW i j k l
    fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, voigtPairIdx_def,
        Elasticity.voigtIdx_def] <;>
      first | rfl | exact (Elasticity.hasMinorSymm_iff.mp hW i j _ _).2
  funext i j k l
  have heq := congrFun (congrFun hv (voigtPairIdx i j)) (voigtPairIdx k l)
  simp only [Elasticity.voigtMatrixOfTensor_apply] at heq
  rw [← hR W₁ h₁, ← hL W₁ h₁, heq, hL W₂ h₂, hR W₂ h₂]

private lemma posDef_fin3_of_minors {A : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : A.IsSymm)
    (h1 : 0 < A 0 0) (h2 : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0)
    (h3 : 0 < A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) :
    A.PosDef := by
  rw [Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff,
    Matrix.det_fin_three]
  exact ⟨hsymm, h1, h2, by linarith⟩

private lemma orthorhombic_posDef_of_minors {c11 c22 c33 c12 c13 c23 c44 c55 c66 : ℝ}
    (h1 : 0 < c11) (h2 : 0 < c11 * c22 - c12 * c12)
    (h3 : 0 < c11 * (c22 * c33 - c23 * c23) - c12 * (c12 * c33 - c23 * c13) +
      c13 * (c12 * c23 - c22 * c13))
    (hc44 : 0 < c44) (hc55 : 0 < c55) (hc66 : 0 < c66) :
    (Elasticity.voigtMatrixOfTensor
      (orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66)).PosDef := by
  rw [orthorhombic_posDef_iff, Elasticity.isSylvesterPosDef3_iff, Matrix.det_fin_three]
  refine ⟨⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, h1, h2, ?_⟩, hc44, hc55, hc66⟩
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linarith

private lemma isAcousticAxis_diagonal_iff (d0 d1 d2 : ℝ) :
    IsAcousticAxis (Matrix.diagonal ![d0, d1, d2]) ↔ d1 = d2 ∨ d0 = d2 ∨ d0 = d1 := by
  have heq : Matrix.diagonal ![d0, d1, d2] =
      rthcChristoffel ![![d0, 0, 0], ![d1, 0, 0], ![d2, 0, 0]] 0 0 0 ![1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
  rw [heq]
  exact rthc_coordAxis_x_isAcousticAxis_iff ..

private lemma isAcousticAxis_of_polarization {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ.IsSymm)
    {σ : ℝ} {q : Fin 3 → ℝ} (hq : dotProduct q q = 1)
    (hY : reducedChristoffel Γ =
      σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q)) :
    IsAcousticAxis Γ := by
  rw [isAcousticAxis_iff_reduced,
    isAcousticAxis_iff_polarization (isSymm_reducedChristoffel hΓ) (trace_reducedChristoffel Γ)]
  exact ⟨σ, q, hq, hY⟩

private lemma speedParam_of_polarization {σ : ℝ} {q : Fin 3 → ℝ} (hq : dotProduct q q = 1)
    (hσ : σ ≠ 0) :
    speedParam (σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q)) = σ := by
  set Y : Matrix (Fin 3) (Fin 3) ℝ :=
    σ • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q)
  have hqsum : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hq
  have hdet : Y.det = -2 * σ ^ 3 := by
    simp only [Y, Matrix.det_fin_three, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linear_combination -3 * σ ^ 3 * hqsum
  have htr2 : (Y ^ 2).trace = 6 * σ ^ 2 := by
    have hYsymm : Y.IsSymm := (Matrix.isSymm_one.sub (by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm])).smul σ
    rw [trace_sq_eq_sum_sq hYsymm]
    simp only [Y, Fin.sum_univ_three, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linear_combination 3 * σ ^ 2 * (3 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) + 1) * hqsum
  rw [speedParam_def, hdet, htr2]
  field_simp [hσ]
  ring

private lemma faceDiag_props :
    let n : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
    (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) ∧
      dotProduct n n = 1 ∧ n 2 = 0 ∧ n 0 ≠ 0 ∧ n 1 ≠ 0 ∧
      ¬ IsCoordAxisDir n ∧ ¬ IsBodyDiagDir n := by
  intro n
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < 1 / Real.sqrt 2 := by positivity
  have hn : dotProduct n n = 1 := by
    rw [dotProduct_fin_three]
    simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_div, ← sq, hsq]
    norm_num
  refine ⟨hsq, hn, rfl, hpos.ne', hpos.ne', ?_, ?_⟩
  · rw [isCoordAxisDir_iff]
    rintro (⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩) <;>
      simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_div, hsq] at h <;> norm_num at h
  · rw [isBodyDiagDir_iff]
    rintro ⟨_, _, h2⟩
    simp only [n, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
    norm_num at h2

/-! ### 1. Crystal Symmetry-Hierarchy Bridges -/

/-- Specializing `orthorhombicTensor` to equal normal moduli $C_{11} = C_{22} = C_{33}$, equal
off-diagonal moduli $C_{12} = C_{13} = C_{23}$, and equal shear moduli $C_{44} = C_{55} = C_{66}$
yields `cubicTensor`. -/
theorem orthorhombicTensor_cubic_eq (c11 c12 c44 : ℝ) :
    orthorhombicTensor c11 c11 c11 c12 c12 c12 c44 c44 c44 = cubicTensor c11 c12 c44 := by
  refine hookeTensor_eq_of_voigtMatrix_eq
    (Elasticity.isHookeTensor_iff.mp (isHookeTensor_orthorhombicTensor ..)).1
    (Elasticity.isHookeTensor_iff.mp (isHookeTensor_cubicTensor ..)).1 ?_
  rw [voigtMatrixOfTensor_orthorhombicTensor, voigtMatrixOfTensor_cubicTensor]

/-- Specializing `hexagonalTensor` to Lamé parameters $C_{11} = C_{33} = \lambda + 2\mu$,
$C_{12} = C_{13} = \lambda$, and $C_{44} = \mu$ yields `isotropicTensor`. -/
theorem hexagonalTensor_isotropic_eq (lam mu : ℝ) :
    hexagonalTensor (lam + 2 * mu) lam lam (lam + 2 * mu) mu = isotropicTensor lam mu := by
  rw [hexagonalTensor_def, show (lam + 2 * mu - lam) / 2 = mu by ring,
    orthorhombicTensor_cubic_eq, cubicTensor_isotropic_eq]

/-- Specializing `tetragonalTensor` to $C_{33} = C_{11}$, $C_{13} = C_{12}$, and $C_{66} = C_{44}$
yields `cubicTensor`. -/
theorem tetragonalTensor_cubic_eq (c11 c12 c44 : ℝ) :
    tetragonalTensor c11 c11 c12 c12 c44 c44 = cubicTensor c11 c12 c44 := by
  rw [tetragonalTensor_def, orthorhombicTensor_cubic_eq]

/-! ### 2. Compiling Counterexamples on Born-Stable Crystals -/

/-- On the Born-stable isotropic medium $C = \mathrm{isotropicTensor}(0, 1)$ with $\rho = 1$ and
$\mathbf{n} = (1, 0, 0)$, the positive-definite Christoffel tensor $\Gamma = \mathrm{diag}(2, 1, 1)$
is a non-spherical acoustic axis whose exact cubic discriminant vanishes (`cubicDiscriminant M P Q
= 0`), whereas the printed expression replacing $-4 M^3 Q$ by $-4 M^2 Q^2$ evaluates to $256 \ne
0$. -/
theorem counterexample_printed_cubic_discriminant :
    let C := isotropicTensor 0 1
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let Γ := christoffelTensor C 1 n
    let M := -Γ.trace
    let P := (1 / 2 : ℝ) * (Γ.trace ^ 2 - (Γ ^ 2).trace)
    let Q := -Γ.det
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (1 : ℝ) ∧
      dotProduct n n = 1 ∧
      Γ.PosDef ∧
      IsAcousticAxis Γ ∧
      reducedChristoffel Γ ≠ 0 ∧
      cubicDiscriminant M P Q = 0 ∧
      M ^ 2 * P ^ 2 - 4 * P ^ 3 - 4 * M ^ 2 * Q ^ 2 + 18 * M * P * Q - 27 * Q ^ 2 = 256 ∧
      M ^ 2 * P ^ 2 - 4 * P ^ 3 - 4 * M ^ 2 * Q ^ 2 + 18 * M * P * Q - 27 * Q ^ 2 ≠ 0 := by
  intro C n Γ M P Q
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef :=
    (voigtMatrixOfTensor_isotropicTensor_posDef_iff 0 1).mpr ⟨by norm_num, by norm_num⟩
  have hn : dotProduct n n = 1 := by rw [dotProduct_fin_three]; norm_num [n]
  have hΓ : Γ = Matrix.diagonal ![2, 1, 1] := by
    dsimp only [Γ, C]
    rw [christoffelTensor_isotropic 0 1 1 hn]
    ext i j; (fin_cases i <;> fin_cases j <;> simp [n]); norm_num
  have hY0 : reducedChristoffel Γ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [reducedChristoffel_eq, hΓ] at h00
    simp [traceParam_eq_sum] at h00
    norm_num at h00
  have hM : M = -4 := by
    dsimp only [M]; rw [hΓ]; simp [Matrix.trace, Fin.sum_univ_three]; norm_num
  have hP : P = 5 := by
    dsimp only [P]; rw [hΓ]
    simp [Matrix.trace, sq, Matrix.diagonal_mul_diagonal, Fin.sum_univ_three]; norm_num
  have hQ : Q = -2 := by
    dsimp only [Q]; rw [hΓ, Matrix.det_diagonal]; simp [Fin.prod_univ_three]
  refine ⟨hstab, by norm_num, hn,
    isotropic_stability_implies_posDef hstab (by norm_num) hn,
    isotropic_isAcousticAxis 0 1 1 hn, hY0, ?_, ?_, ?_⟩
  · rw [cubicDiscriminant_def, hM, hP, hQ]; norm_num
  · rw [hM, hP, hQ]; norm_num
  · rw [hM, hP, hQ]; norm_num

/-- On the Born-stable orthorhombic crystal
$C = \mathrm{orthorhombicTensor}(4, 5, 6, 0, 0, 0, 1, 2, 3)$ with $\rho = 1$ and
$\mathbf{n} = (1, 0, 0)$, the Christoffel tensor is $\mathrm{diag}(4, 3, 2)$ and its symmetrized
Norris component is $\phi_{012} = -\frac{1}{3}$, whereas the un-averaged difference product
$(4 - 3)(3 - 2)(2 - 4)$ equals $-2$. -/
theorem counterexample_printed_norris_diagonal :
    let C := orthorhombicTensor 4 5 6 0 0 0 1 2 3
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let Γ := christoffelTensor C 1 n
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (1 : ℝ) ∧
      dotProduct n n = 1 ∧
      Γ = Matrix.diagonal ![4, 3, 2] ∧
      norrisTensor Γ 0 1 2 = -(1 / 3 : ℝ) ∧
      (4 - 3 : ℝ) * (3 - 2) * (2 - 4) = -2 ∧
      norrisTensor Γ 0 1 2 ≠ (4 - 3 : ℝ) * (3 - 2) * (2 - 4) := by
  intro C n Γ
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef :=
    orthorhombic_posDef_of_minors (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hn : dotProduct n n = 1 := by rw [dotProduct_fin_three]; norm_num [n]
  have hΓ : Γ = Matrix.diagonal ![4, 3, 2] := by
    dsimp only [Γ, C]
    rw [christoffelTensor_orthorhombicTensor]
    ext i j; fin_cases i <;> fin_cases j <;> simp [n, Fin.sum_univ_three]
  have hnor : norrisTensor Γ 0 1 2 = -(1 / 3 : ℝ) := by
    rw [hΓ, norrisTensor_diagonal_012]; norm_num
  exact ⟨hstab, by norm_num, hn, hΓ, hnor, by norm_num, by rw [hnor]; norm_num⟩

/-- On the Born-stable isotropic medium $C = \mathrm{isotropicTensor}(1, 1)$ with mass density
$\rho = 2$ and $\mathbf{n} = (1, 0, 0)$, the squared longitudinal wave speed $\gamma - 2\sigma =
\frac{3}{2}$ differs from $\frac{2\mu + \lambda}{3\rho} = \frac{1}{2}$, and the reduced traces
$\mathrm{tr}\,\mathbf{Y}^2 = \frac{2}{3}$ and $\mathrm{tr}\,\mathbf{Y}^3 = \frac{2}{9}$ differ from
the $\rho$-omitted formulas $\frac{2}{3}(\lambda + \mu)^2 = \frac{8}{3}$ and
$\frac{2}{9}(\lambda + \mu)^3 = \frac{16}{9}$. -/
theorem counterexample_printed_isotropic_speed_and_traces :
    let C := isotropicTensor 1 1
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let Γ := christoffelTensor C 2 n
    let Y := reducedChristoffel Γ
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (2 : ℝ) ∧
      dotProduct n n = 1 ∧
      (traceParam Γ - 2 * speedParam Y = 3 / 2 ∧
        (2 * (1 : ℝ) + 1) / (3 * 2) = 1 / 2 ∧
        traceParam Γ - 2 * speedParam Y ≠ (2 * (1 : ℝ) + 1) / (3 * 2)) ∧
      ((Y ^ 2).trace = 2 / 3 ∧
        (2 / 3 : ℝ) * (1 + 1) ^ 2 = 8 / 3 ∧
        (Y ^ 2).trace ≠ (2 / 3 : ℝ) * (1 + 1) ^ 2) ∧
      ((Y ^ 3).trace = 2 / 9 ∧
        (2 / 9 : ℝ) * (1 + 1) ^ 3 = 16 / 9 ∧
        (Y ^ 3).trace ≠ (2 / 9 : ℝ) * (1 + 1) ^ 3) := by
  intro C n Γ Y
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef :=
    (voigtMatrixOfTensor_isotropicTensor_posDef_iff 1 1).mpr ⟨by norm_num, by norm_num⟩
  have hn : dotProduct n n = 1 := by rw [dotProduct_fin_three]; norm_num [n]
  have hL : traceParam Γ - 2 * speedParam Y = 3 / 2 := by
    have h := (isotropic_wave_speeds 1 1 2 hn).2.1
    norm_num at h
    exact h
  obtain ⟨htr2, htr3, _⟩ := isotropic_reduced_traces_and_discriminant 1 1 2 hn
  have htr2' : (Y ^ 2).trace = 2 / 3 := by dsimp only [Y, Γ, C]; rw [htr2]; norm_num
  have htr3' : (Y ^ 3).trace = 2 / 9 := by dsimp only [Y, Γ, C]; rw [htr3]; norm_num
  refine ⟨hstab, by norm_num, hn,
    ⟨hL, by norm_num, by rw [hL]; norm_num⟩,
    ⟨htr2', by norm_num, by rw [htr2']; norm_num⟩,
    ⟨htr3', by norm_num, by rw [htr3']; norm_num⟩⟩

/-- On the Born-stable cubic crystal $C = \mathrm{cubicTensor}(3, 1, 2)$ with $\rho = 1$ and unit
propagation direction $\mathbf{n} = (\frac{3}{5}, \frac{4}{5}, 0)$, the off-diagonal Christoffel
entry $\Gamma_{10}$ equals $\frac{36}{25}$, whereas $\rho^{-1} \gamma n_0 n_1$ evaluates to
$\frac{28}{25} \ne \frac{36}{25}$. -/
theorem counterexample_cubic_entry_gamma_vs_delta :
    let C := cubicTensor 3 1 2
    let n : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]
    let Γ := christoffelTensor C 1 n
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (1 : ℝ) ∧
      dotProduct n n = 1 ∧
      Γ 1 0 = 36 / 25 ∧
      (1 : ℝ)⁻¹ * (traceParam Γ * n 0 * n 1) = 28 / 25 ∧
      Γ 1 0 ≠ (1 : ℝ)⁻¹ * (traceParam Γ * n 0 * n 1) := by
  intro C n Γ
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef :=
    (cubic_bornStability_iff 3 1 2).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hn : dotProduct n n = 1 := by rw [dotProduct_fin_three]; norm_num [n]
  have h10 : Γ 1 0 = 36 / 25 := by
    dsimp only [Γ, C]
    rw [christoffelTensor_cubic_apply 3 1 2 1 hn 1 0]
    norm_num [n]
  have hγ : (1 : ℝ)⁻¹ * (traceParam Γ * n 0 * n 1) = 28 / 25 := by
    dsimp only [Γ, C]
    rw [traceParam_cubic 3 1 2 1 hn]
    norm_num [n]
  exact ⟨hstab, by norm_num, hn, h10, hγ, by rw [h10, hγ]; norm_num⟩

/-- On the Born-stable anisotropic cubic crystal $C = \mathrm{cubicTensor}(3, -1, 1)$ with
$\rho = 1$ (where $C_{12} + C_{44} = 0$, i.e., $\xi = 0 \ne 1$, and $C_{11} - C_{12} \ne 2 C_{44}$),
the unit face diagonal $\mathbf{n} = \frac{1}{\sqrt{2}}(1, 1, 0)$ has positive-definite Christoffel
tensor and is an acoustic axis while lying along neither a coordinate axis nor a body diagonal. -/
theorem counterexample_cubic_xi_zero_face_diagonal :
    let C := cubicTensor 3 (-1) 1
    let n : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
    let Γ := christoffelTensor C 1 n
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (1 : ℝ) ∧
      (-1 : ℝ) + 1 = 0 ∧
      3 - (-1 : ℝ) ≠ 2 * 1 ∧
      dotProduct n n = 1 ∧
      Γ.PosDef ∧
      IsAcousticAxis Γ ∧
      ¬ IsCoordAxisDir n ∧ ¬ IsBodyDiagDir n := by
  intro C n Γ
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef :=
    (cubic_bornStability_iff 3 (-1) 1).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨hsq, hn, _, _, _, hncoord, hnbody⟩ := faceDiag_props
  have hΓ : Γ = Matrix.diagonal ![2, 2, 1] := by
    ext i j
    dsimp only [Γ, C, n]
    rw [christoffelTensor_cubic_apply 3 (-1) 1 1 hn]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.diagonal_apply, one_div] <;>
      norm_num [hsq]
  have hpos : Γ.PosDef := by
    rw [hΓ]
    exact posDef_fin3_of_minors (Matrix.isSymm_diagonal _)
      (by norm_num) (by norm_num) (by norm_num)
  have hax : IsAcousticAxis Γ := by
    rw [hΓ, isAcousticAxis_diagonal_iff]
    exact Or.inr (Or.inr rfl)
  exact ⟨hstab, by norm_num, by norm_num, by norm_num, hn, hpos, hax, hncoord, hnbody⟩

/-- Sharpness witness for the $C_{11} + C_{12} \ne 0$ ($\xi \ne -1$) hypothesis in
`cubic_isAcousticAxis_iff` when Born stability is omitted: for $C = \mathrm{cubicTensor}(1, -1, 2)$
and $\rho = 1$ along the unit face diagonal $\mathbf{n} = \frac{1}{\sqrt{2}}(1, 1, 0)$, the
Christoffel tensor is positive definite and an acoustic axis despite $C_{12} + C_{44} \ne 0$ and
$C_{11} - C_{12} \ne 2 C_{44}$. -/
theorem counterexample_cubic_xi_neg_one_face_diagonal :
    let C := cubicTensor 1 (-1) 2
    let n : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
    let Γ := christoffelTensor C 1 n
    0 < (1 : ℝ) ∧
      (-1 : ℝ) + 2 ≠ 0 ∧
      1 - (-1 : ℝ) ≠ 2 * 2 ∧
      1 + (-1 : ℝ) = 0 ∧
      dotProduct n n = 1 ∧
      Γ.PosDef ∧
      IsAcousticAxis Γ ∧
      ¬ IsCoordAxisDir n ∧ ¬ IsBodyDiagDir n := by
  intro C n Γ
  obtain ⟨hsq, hn, _, _, _, hncoord, hnbody⟩ := faceDiag_props
  have hmul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by rw [← sq, hsq]
  have hΓ : Γ = Matrix.of ![![3 / 2, 1 / 2, 0], ![1 / 2, 3 / 2, 0], ![0, 0, 2]] := by
    ext i j
    dsimp only [Γ, C, n]
    rw [christoffelTensor_cubic_apply 1 (-1) 2 1 hn]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply, one_div, mul_assoc] <;>
      norm_num [hsq, hmul]
  have hpos : Γ.PosDef := by
    rw [hΓ]
    exact posDef_fin3_of_minors (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      (by norm_num) (by norm_num) (by norm_num)
  have hax : IsAcousticAxis Γ := by
    rw [isAcousticAxis_iff, hΓ, charpoly_fin_three_invariants]
    refine ⟨2, 1, ?_⟩
    have htr : (Matrix.of ![![(3 / 2 : ℝ), 1 / 2, 0], ![1 / 2, 3 / 2, 0], ![0, 0, 2]]).trace =
        5 := by simp [Matrix.trace, Fin.sum_univ_three]; norm_num
    have htr2 : ((Matrix.of ![![(3 / 2 : ℝ), 1 / 2, 0], ![1 / 2, 3 / 2, 0], ![0, 0, 2]]) ^ 2).trace
        = 9 := by
      simp [Matrix.trace, sq, Fin.sum_univ_three]; norm_num
    have hdet : (Matrix.of ![![(3 / 2 : ℝ), 1 / 2, 0], ![1 / 2, 3 / 2, 0], ![0, 0, 2]]).det =
        4 := by simp [Matrix.det_fin_three]; norm_num
    rw [htr, htr2, hdet]
    have hc : (1 / 2 : ℝ) * (5 ^ 2 - 9) = 8 := by norm_num
    rw [hc]
    simp only [map_neg, map_ofNat, map_one]
    ring
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hn, hpos, hax, hncoord, hnbody⟩

/-- On the Born-stable cubic crystal $C = \mathrm{cubicTensor}(3, 1, 2)$ with $\rho = 1$ and
$\mathbf{n} = (\frac{3}{5}, \frac{4}{5}, 0)$, the Christoffel tensor differs from the RTHC matrix
constructed from the printed cubic formulas $a_{ii} = \alpha$, $a_{ij} = \beta - \gamma$, and
$r_{ij} = 2\beta + \gamma$. -/
theorem counterexample_printed_cubic_rthc_params :
    let C := cubicTensor 3 1 2
    let n : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]
    let α : ℝ := 3 - 2
    let β : ℝ := 2
    let γ : ℝ := (α + 3 * β) / 3
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (1 : ℝ) ∧
      dotProduct n n = 1 ∧
      christoffelTensor C 1 n ≠
        rthcChristoffel (fun i j ↦ if i = j then α else β - γ)
          (2 * β + γ) (2 * β + γ) (2 * β + γ) n := by
  intro C n α β γ
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef :=
    (cubic_bornStability_iff 3 1 2).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hn : dotProduct n n = 1 := by rw [dotProduct_fin_three]; norm_num [n]
  refine ⟨hstab, by norm_num, hn, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  dsimp only [C] at h01
  rw [christoffelTensor_cubic_apply 3 1 2 1 hn 0 1, rthcChristoffel_apply] at h01
  norm_num [n, α, β, γ] at h01

/-- On the Born-stable orthorhombic crystal
$C = \mathrm{orthorhombicTensor}(4, 4, 5, 0, 0, 0, 1, 4, 1)$ with $\rho = 1$, propagation vector
$\mathbf{n} = (1, 0, 0)$, and transverse polarization $\mathbf{q} = (0, 1, 0)$ (satisfying
$a_{00} = a_{20} = 4$ and $a_{10} = 1$), the reduced Christoffel tensor satisfies the polarization
equation with speed parameter $\sigma = \frac{1}{3}(a_{00} - a_{10}) = 1$, whereas the printed
formula $\frac{1}{3}(a_{00} - a_{20})$ gives $0 \ne 1$. -/
theorem counterexample_printed_rthc_transverse_sigma :
    let C := orthorhombicTensor 4 4 5 0 0 0 1 4 1
    let n : Fin 3 → ℝ := ![1, 0, 0]
    let q : Fin 3 → ℝ := ![0, 1, 0]
    let Y := reducedChristoffel (christoffelTensor C 1 n)
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (1 : ℝ) ∧
      dotProduct n n = 1 ∧
      dotProduct q q = 1 ∧
      Y = (1 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q) ∧
      speedParam Y = 1 ∧
      (1 / 3 : ℝ) * (4 - 4) = 0 ∧
      speedParam Y ≠ (1 / 3 : ℝ) * (4 - 4) := by
  intro C n q Y
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef :=
    orthorhombic_posDef_of_minors (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hn : dotProduct n n = 1 := by rw [dotProduct_fin_three]; norm_num [n]
  have hq : dotProduct q q = 1 := by rw [dotProduct_fin_three]; norm_num [q]
  have hpol : Y = (1 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec q q) := by
    dsimp only [Y, C, n, q]
    rw [christoffelTensor_orthorhombicTensor]
    exact (rthc_coordAxis_x_transverse_y ..).mpr ⟨by norm_num, by norm_num⟩
  have hσ : speedParam Y = 1 := by
    rw [hpol]
    exact speedParam_of_polarization hq one_ne_zero
  exact ⟨hstab, by norm_num, hn, hq, hpol, hσ, by norm_num, by rw [hσ]; norm_num⟩

/-- On the Born-stable hexagonal crystal $C = \mathrm{hexagonalTensor}(4, 2, 1, 5, 2)$ with
$\rho = 1$ (where $C_{66} = (C_{11} - C_{12})/2 = 1 \ne 2 = C_{44}$), neither $(0, 1, 0)$ nor
$(1, 0, 0)$ is an acoustic axis. -/
theorem counterexample_hexagonal_y_axis_not_acousticAxis :
    let C := hexagonalTensor 4 2 1 5 2
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (1 : ℝ) ∧
      dotProduct (![0, 1, 0] : Fin 3 → ℝ) ![0, 1, 0] = 1 ∧
      dotProduct (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] = 1 ∧
      ¬ IsAcousticAxis (christoffelTensor C 1 ![0, 1, 0]) ∧
      ¬ IsAcousticAxis (christoffelTensor C 1 ![1, 0, 0]) := by
  intro C
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef := by
    dsimp only [C]
    rw [hexagonalTensor_def]
    exact orthorhombic_posDef_of_minors (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hy : ¬ IsAcousticAxis (christoffelTensor C 1 ![0, 1, 0]) := by
    dsimp only [C]
    rw [hexagonalTensor_def, christoffelTensor_orthorhombicTensor,
      rthc_coordAxis_y_isAcousticAxis_iff]
    norm_num
  have hx : ¬ IsAcousticAxis (christoffelTensor C 1 ![1, 0, 0]) := by
    dsimp only [C]
    rw [hexagonalTensor_def, christoffelTensor_orthorhombicTensor,
      rthc_coordAxis_x_isAcousticAxis_iff]
    norm_num
  refine ⟨hstab, by norm_num, ?_, ?_, hy, hx⟩
  · rw [dotProduct_fin_three]; norm_num
  · rw [dotProduct_fin_three]; norm_num

/-- On the Born-stable orthorhombic crystal
$C = \mathrm{orthorhombicTensor}(3, 3, 3, -1, -1, -1, 1, 1, 1)$ with $\rho = 1$ (so
$r_{12} = (C_{12} + C_{66})/\rho = 0$), the off-axis $xy$-plane unit vector
$\mathbf{n} = \frac{1}{\sqrt{2}}(1, 1, 0)$ is an acoustic axis, yet its reduced Christoffel tensor
satisfies $(Y_{00} - Y_{22})(Y_{11} - Y_{22}) = 1 \ne 0 = r_{12}^2 n_0^2 n_1^2$. -/
theorem counterexample_rthc_xyPlane_r12_zero :
    let C := orthorhombicTensor 3 3 3 (-1) (-1) (-1) 1 1 1
    let n : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
    let Y := reducedChristoffel (christoffelTensor C 1 n)
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (1 : ℝ) ∧
      dotProduct n n = 1 ∧
      n 2 = 0 ∧ n 0 ≠ 0 ∧ n 1 ≠ 0 ∧
      IsAcousticAxis (christoffelTensor C 1 n) ∧
      (Y 0 0 - Y 2 2) * (Y 1 1 - Y 2 2) = 1 ∧
      ((-1 + 1 : ℝ) / 1) ^ 2 * n 0 ^ 2 * n 1 ^ 2 = 0 ∧
      (Y 0 0 - Y 2 2) * (Y 1 1 - Y 2 2) ≠ ((-1 + 1 : ℝ) / 1) ^ 2 * n 0 ^ 2 * n 1 ^ 2 := by
  intro C n Y
  have hC : C = cubicTensor 3 (-1) 1 := orthorhombicTensor_cubic_eq 3 (-1) 1
  obtain ⟨hsq, hn, hn2, hn0, hn1, _, _⟩ := faceDiag_props
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef := by
    rw [hC]
    exact (cubic_bornStability_iff 3 (-1) 1).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hΓ : christoffelTensor C 1 n = Matrix.diagonal ![2, 2, 1] := by
    rw [hC]
    ext i j
    dsimp only [n]
    rw [christoffelTensor_cubic_apply 3 (-1) 1 1 hn]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.diagonal_apply, one_div] <;>
      norm_num [hsq]
  have hax : IsAcousticAxis (christoffelTensor C 1 n) := by
    rw [hΓ, isAcousticAxis_diagonal_iff]
    exact Or.inr (Or.inr rfl)
  have hprod : (Y 0 0 - Y 2 2) * (Y 1 1 - Y 2 2) = 1 := by
    dsimp only [Y]
    rw [reducedChristoffel_diag_sub, reducedChristoffel_diag_sub, hΓ]
    norm_num
  exact ⟨hstab, by norm_num, hn, hn2, hn0, hn1, hax, hprod, by norm_num,
    by rw [hprod]; norm_num⟩

/-- On the Born-stable tetragonal crystal $C = \mathrm{tetragonalTensor}(4, 5, \frac{7}{2}, 0, 1,
4)$ with $\rho = 1$ (having $r_{12} = \frac{15}{2} \ne 0$ and nondegenerate Boulanger–Hayes
quadratic $9 t^2 - \frac{153}{4} t + 9$), there exist $6$ explicit pairwise non-collinear unit
acoustic axes in the $xy$-plane: $(1, 0, 0)$, $(0, 1, 0)$, $\frac{1}{\sqrt{5}}(1, \pm 2, 0)$, and
$\frac{1}{\sqrt{5}}(2, \pm 1, 0)$. -/
theorem counterexample_rthc_xyPlane_six_axes :
    let C := tetragonalTensor 4 5 (7 / 2) 0 1 4
    let a : Fin 3 → Fin 3 → ℝ := ![![4, 4, 1], ![4, 4, 1], ![1, 1, 5]]
    let r12 : ℝ := (7 / 2 + 4) / 1
    (Elasticity.voigtMatrixOfTensor C).PosDef ∧
      0 < (1 : ℝ) ∧
      r12 ≠ 0 ∧
      rthcXYQuadA a ≠ 0 ∧
      ∃ S : Finset (Fin 3 → ℝ),
        S.card = 6 ∧
        (∀ u ∈ S, dotProduct u u = 1 ∧ u 2 = 0 ∧ IsAcousticAxis (christoffelTensor C 1 u)) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) := by
  intro C a r12
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef := by
    dsimp only [C]
    rw [tetragonalTensor_def]
    exact orthorhombic_posDef_of_minors (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos5 : 0 < Real.sqrt 5 := by positivity
  have hne5 : Real.sqrt 5 ≠ 0 := hpos5.ne'
  let f : Fin 6 → (Fin 3 → ℝ) :=
    ![![1, 0, 0],
      ![0, 1, 0],
      ![1 / Real.sqrt 5, 2 / Real.sqrt 5, 0],
      ![1 / Real.sqrt 5, -2 / Real.sqrt 5, 0],
      ![2 / Real.sqrt 5, 1 / Real.sqrt 5, 0],
      ![2 / Real.sqrt 5, -1 / Real.sqrt 5, 0]]
  have htag0 : ∀ i : Fin 6, (f i 0) ^ 2 = ![1, 0, 1 / 5, 1 / 5, 4 / 5, 4 / 5] i := by
    intro i
    (fin_cases i <;> simp [f, div_pow, hsq5]); all_goals norm_num
  have htag1 : ∀ i : Fin 6,
      (0 < f i 1) ↔ (![false, true, true, false, true, false] i = true) := by
    intro i
    fin_cases i <;> simp [f]
  have hinj : Function.Injective f := by
    intro i j hij
    have h0 : (![1, 0, 1 / 5, 1 / 5, 4 / 5, 4 / 5] i : ℝ) =
        ![1, 0, 1 / 5, 1 / 5, 4 / 5, 4 / 5] j := by
      rw [← htag0 i, ← htag0 j, hij]
    have h1 : (![false, true, true, false, true, false] i = true) ↔
        (![false, true, true, false, true, false] j = true) := by
      rw [← htag1 i, ← htag1 j, hij]
    (fin_cases i <;> fin_cases j <;> norm_num at h0); (all_goals norm_num at h1); all_goals rfl
  let S : Finset (Fin 3 → ℝ) := Finset.univ.map ⟨f, hinj⟩
  have hΓeq : ∀ u : Fin 3 → ℝ,
      christoffelTensor C 1 u = rthcChristoffel a r12 1 1 u := by
    intro u
    dsimp only [C, a, r12]
    rw [tetragonalTensor_def, christoffelTensor_orthorhombicTensor]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
  have hoff_ax : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      ((x / y) ^ 2 = 1 / 4 ∨ (x / y) ^ 2 = 4) →
      IsAcousticAxis (christoffelTensor C 1 ![x, y, 0]) := by
    intro x y hx hy ht
    rw [hΓeq]
    refine (rthc_xyPlane_isAcousticAxis_iff a r12 1 1 rfl hx hy (by norm_num [r12])).2.mpr ?_
    have hA : rthcXYQuadA a = 9 := by norm_num [rthcXYQuadA_def, a]
    have hB : rthcXYQuadB a r12 = -153 / 4 := by norm_num [rthcXYQuadB_def, a, r12]
    have hC : rthcXYQuadC a = 9 := by norm_num [rthcXYQuadC_def, a]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB, hC,
      show (x / y) ^ 4 = ((x / y) ^ 2) ^ 2 by ring]
    rcases ht with ht | ht <;> (rw [ht]; norm_num)
  have hmem_props : ∀ i : Fin 6,
      dotProduct (f i) (f i) = 1 ∧ (f i) 2 = 0 ∧
        IsAcousticAxis (christoffelTensor C 1 (f i)) := by
    intro i
    have hp1 : 1 / Real.sqrt 5 ≠ 0 := by positivity
    have hp2 : 2 / Real.sqrt 5 ≠ 0 := by positivity
    have hn2 : -2 / Real.sqrt 5 ≠ 0 := div_ne_zero (by norm_num) hne5
    have hn1 : -1 / Real.sqrt 5 ≠ 0 := div_ne_zero (by norm_num) hne5
    fin_cases i
    · refine ⟨by rw [dotProduct_fin_three]; norm_num [f], rfl, ?_⟩
      rw [hΓeq]
      exact (rthc_coordAxis_x_isAcousticAxis_iff a r12 1 1).mpr (Or.inr (Or.inr rfl))
    · refine ⟨by rw [dotProduct_fin_three]; norm_num [f], rfl, ?_⟩
      rw [hΓeq]
      exact (rthc_coordAxis_y_isAcousticAxis_iff a r12 1 1).mpr (Or.inr (Or.inr rfl))
    · refine ⟨by rw [dotProduct_fin_three]; simp [f, ← sq, div_pow, hsq5]; norm_num, rfl,
        hoff_ax _ _ hp1 hp2 (Or.inl (by field_simp [hne5]; ring))⟩
    · refine ⟨by rw [dotProduct_fin_three]; simp [f, ← sq, div_pow, hsq5]; norm_num, rfl,
        hoff_ax _ _ hp1 hn2 (Or.inl (by field_simp [hne5]; ring))⟩
    · refine ⟨by rw [dotProduct_fin_three]; simp [f, ← sq, div_pow, hsq5]; norm_num, rfl,
        hoff_ax _ _ hp2 hp1 (Or.inr (by field_simp [hne5]; ring))⟩
    · refine ⟨by rw [dotProduct_fin_three]; simp [f, ← sq, div_pow, hsq5]; norm_num, rfl,
        hoff_ax _ _ hp2 hn1 (Or.inr (by field_simp [hne5]; ring))⟩
  have hhalf : ∀ i : Fin 6, 0 < f i 0 ∨ (f i 0 = 0 ∧ 0 < f i 1) := by
    intro i
    have hp1 : 0 < 1 / Real.sqrt 5 := by positivity
    have hp2 : 0 < 2 / Real.sqrt 5 := by positivity
    fin_cases i
    · left; norm_num [f]
    · right; norm_num [f]
    · left; exact hp1
    · left; exact hp1
    · left; exact hp2
    · left; exact hp2
  refine ⟨hstab, by norm_num, by norm_num [r12], by norm_num [rthcXYQuadA_def, a],
    S, by simp [S], ?_, ?_⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact hmem_props i
  · intro u hu v hv _ hneg
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    have h0 := congrFun hneg 0
    have h1 := congrFun hneg 1
    simp only [Function.Embedding.coeFn_mk, Pi.neg_apply] at h0 h1
    rcases hhalf i with hi0 | ⟨hi0, hi1⟩ <;> rcases hhalf j with hj0 | ⟨hj0, hj1⟩ <;> linarith

/-! ### 3. Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Joint intended-domain witness realizing prolate (`IsProlateAxis`), oblate (`IsOblateAxis`), and
spherical (`IsSphericalAxis`, with $\mathbf{Y} = 0$) acoustic axes on genuinely anisotropic
Born-stable cubic crystals along a unit propagation direction with $\rho = 1$. -/
theorem exists_bornStable_prolate_oblate_spherical_axes :
    ∃ (c11 c12 c44_pro c44_obl c44_sph : ℝ) (n : Fin 3 → ℝ),
      dotProduct n n = 1 ∧
      (Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44_pro)).PosDef ∧
      c11 - c12 ≠ 2 * c44_pro ∧
      IsProlateAxis
        (reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44_pro) 1 n)) ∧
      (Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44_obl)).PosDef ∧
      c11 - c12 ≠ 2 * c44_obl ∧
      IsOblateAxis
        (reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44_obl) 1 n)) ∧
      (Elasticity.voigtMatrixOfTensor (cubicTensor c11 c12 c44_sph)).PosDef ∧
      c11 - c12 ≠ 2 * c44_sph ∧
      reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44_sph) 1 n) = 0 ∧
      IsSphericalAxis
        (reducedChristoffel (christoffelTensor (cubicTensor c11 c12 c44_sph) 1 n)) := by
  let n : Fin 3 → ℝ := ![1, 0, 0]
  have hdir : IsCoordAxisDir n := Or.inl ⟨by norm_num [n], rfl, rfl⟩
  have hn : dotProduct n n = 1 := hdir.dotProduct_self_eq_one
  have hpro : IsProlateAxis
      (reducedChristoffel (christoffelTensor (cubicTensor 3 1 2) 1 n)) :=
    (cubic_coordAxis_isProlateAxis_iff hdir (by norm_num)).mpr (by norm_num)
  have hobl : IsOblateAxis
      (reducedChristoffel (christoffelTensor (cubicTensor 3 1 4) 1 n)) := by
    rw [isOblateAxis_iff, speedParam_cubic_coordAxis 3 1 4 1 hdir]
    exact ⟨isAcousticAxis_iff_reduced.mp (cubic_coordAxis_isAcousticAxis 3 1 4 1 hdir),
      by norm_num⟩
  have hY0 : reducedChristoffel (christoffelTensor (cubicTensor 3 1 3) 1 n) = 0 := by
    rw [reducedChristoffel_cubic_coordAxis 3 1 3 1 hdir]
    norm_num
  have hsph : IsSphericalAxis
      (reducedChristoffel (christoffelTensor (cubicTensor 3 1 3) 1 n)) := by
    rw [isSphericalAxis_iff, hY0]
    exact ⟨isAcousticAxis_zero, by simp [speedParam_def]⟩
  exact ⟨3, 1, 2, 4, 3, n, hn,
    (cubic_bornStability_iff 3 1 2).mpr ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, hpro,
    (cubic_bornStability_iff 3 1 4).mpr ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, hobl,
    (cubic_bornStability_iff 3 1 3).mpr ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num,
    hY0, hsph⟩

/-- Joint intended-domain witness for `rthc_total_card_le_sixteen` and
`rthc_oblique_crossProduct_formula`: a Born-stable genuinely orthorhombic crystal
($C_{11} = 115, C_{22} = 53, C_{33} = 54, C_{12} = 3, C_{13} = 7, C_{23} = 11, C_{44} = 4,
C_{55} = 8, C_{66} = 12, \rho = 1$) satisfying every nondegeneracy hypothesis of the 16-axis theorem
and realizing $4$ explicit pairwise non-collinear rational oblique unit acoustic axes
$(\pm \frac{1}{3}, \pm \frac{2}{3}, \pm \frac{2}{3})$. -/
theorem exists_bornStable_orthorhombic_four_oblique_axes :
    ∃ (c11 c22 c33 c12 c13 c23 c44 c55 c66 : ℝ) (S : Finset (Fin 3 → ℝ)),
      let C := orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66
      let a : Fin 3 → Fin 3 → ℝ :=
        ![![c11, c66, c55], ![c66, c22, c44], ![c55, c44, c33]]
      let r12 := c12 + c66
      let r13 := c13 + c55
      let r23 := c23 + c44
      (Elasticity.voigtMatrixOfTensor C).PosDef ∧
        c11 ≠ c22 ∧ c22 ≠ c33 ∧ c11 ≠ c33 ∧ c44 ≠ c55 ∧ c55 ≠ c66 ∧ c44 ≠ c66 ∧
        r12 * r13 * r23 ≠ 0 ∧
        (rthcXYQuadA a ≠ 0 ∨ rthcXYQuadB a r12 ≠ 0 ∨ rthcXYQuadC a ≠ 0) ∧
        (rthcYZQuadA a ≠ 0 ∨ rthcYZQuadB a r23 ≠ 0 ∨ rthcYZQuadC a ≠ 0) ∧
        (rthcXZQuadA a ≠ 0 ∨ rthcXZQuadB a r13 ≠ 0 ∨ rthcXZQuadC a ≠ 0) ∧
        (a 0 0 ≠ a 1 0 ∧ a 0 1 ≠ a 1 1) ∧
        (a 1 1 ≠ a 2 1 ∧ a 1 2 ≠ a 2 2) ∧
        (a 2 2 ≠ a 0 2 ∧ a 2 0 ≠ a 0 0) ∧
        crossProduct (rthcMaterialVec1 a r12 r13 r23)
          (rthcMaterialVec2 a r12 r13 r23) ≠ 0 ∧
        S.card = 4 ∧
        (∀ u ∈ S, dotProduct u u = 1 ∧ u 0 * u 1 * u 2 ≠ 0 ∧
          IsAcousticAxis (christoffelTensor C 1 u)) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ≠ -v) ∧
        (∀ T : Finset (Fin 3 → ℝ),
          (∀ u ∈ T, dotProduct u u = 1 ∧ IsAcousticAxis (christoffelTensor C 1 u)) →
          (∀ u ∈ T, ∀ v ∈ T, u ≠ v → u ≠ -v) → T.card ≤ 16) := by
  let c11 : ℝ := 115; let c22 : ℝ := 53; let c33 : ℝ := 54
  let c12 : ℝ := 3; let c13 : ℝ := 7; let c23 : ℝ := 11
  let c44 : ℝ := 4; let c55 : ℝ := 8; let c66 : ℝ := 12
  let C := orthorhombicTensor c11 c22 c33 c12 c13 c23 c44 c55 c66
  let a : Fin 3 → Fin 3 → ℝ := ![![c11, c66, c55], ![c66, c22, c44], ![c55, c44, c33]]
  let r12 : ℝ := c12 + c66; let r13 : ℝ := c13 + c55; let r23 : ℝ := c23 + c44
  have hΓeq : ∀ u : Fin 3 → ℝ, christoffelTensor C 1 u = rthcChristoffel a r12 r13 r23 u := by
    intro u
    dsimp only [C, a, r12, r13, r23]
    rw [christoffelTensor_orthorhombicTensor]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
  have hstab : (Elasticity.voigtMatrixOfTensor C).PosDef :=
    orthorhombic_posDef_of_minors (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hr : r12 * r13 * r23 ≠ 0 := by norm_num [r12, r13, r23, c12, c13, c23, c44, c55, c66]
  have hxy : rthcXYQuadA a ≠ 0 ∨ rthcXYQuadB a r12 ≠ 0 ∨ rthcXYQuadC a ≠ 0 :=
    Or.inl (by norm_num [rthcXYQuadA_def, a, c11, c55, c66])
  have hyz : rthcYZQuadA a ≠ 0 ∨ rthcYZQuadB a r23 ≠ 0 ∨ rthcYZQuadC a ≠ 0 :=
    Or.inl (by norm_num [rthcYZQuadA_def, a, c22, c44, c66])
  have hxz : rthcXZQuadA a ≠ 0 ∨ rthcXZQuadB a r13 ≠ 0 ∨ rthcXZQuadC a ≠ 0 :=
    Or.inl (by norm_num [rthcXZQuadA_def, a, c33, c44, c55])
  have hno_xy : a 0 0 ≠ a 1 0 ∧ a 0 1 ≠ a 1 1 := by norm_num [a, c11, c22, c66]
  have hno_yz : a 1 1 ≠ a 2 1 ∧ a 1 2 ≠ a 2 2 := by norm_num [a, c22, c33, c44]
  have hno_xz : a 2 2 ≠ a 0 2 ∧ a 2 0 ≠ a 0 0 := by norm_num [a, c11, c33, c55]
  have hcross : crossProduct (rthcMaterialVec1 a r12 r13 r23)
      (rthcMaterialVec2 a r12 r13 r23) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp only [cross_apply, rthcMaterialVec1_one, rthcMaterialVec1_two, rthcMaterialVec2_one,
      rthcMaterialVec2_two, rthcReducedCoeff_def, rthcAlpha2_def, rthcAlpha3_def,
      Matrix.cons_val_zero, Pi.zero_apply, a, r12, r13, r23,
      c11, c22, c33, c12, c13, c23, c44, c55, c66] at h00
    norm_num at h00
  let f : Fin 4 → (Fin 3 → ℝ) :=
    ![![1 / 3, 2 / 3, 2 / 3],
      ![-1 / 3, 2 / 3, 2 / 3],
      ![1 / 3, -2 / 3, 2 / 3],
      ![1 / 3, 2 / 3, -2 / 3]]
  have hinj : Function.Injective f := by
    intro i j hij
    have h0 := congrFun hij 0; have h1 := congrFun hij 1; have h2 := congrFun hij 2
    (fin_cases i <;> fin_cases j <;> norm_num [f] at h0)
    (all_goals norm_num [f] at h1); (all_goals norm_num [f] at h2); all_goals rfl
  let S : Finset (Fin 3 → ℝ) := Finset.univ.map ⟨f, hinj⟩
  have hob_ax : ∀ i : Fin 4,
      dotProduct (f i) (f i) = 1 ∧ (f i) 0 * (f i) 1 * (f i) 2 ≠ 0 ∧
        IsAcousticAxis (christoffelTensor C 1 (f i)) := by
    intro i
    have hunit : dotProduct (f i) (f i) = 1 := by
      fin_cases i <;> (rw [dotProduct_fin_three]; norm_num [f])
    have hprod : (f i) 0 * (f i) 1 * (f i) 2 ≠ 0 := by
      fin_cases i <;> norm_num [f]
    have hpol : reducedChristoffel (christoffelTensor C 1 (f i)) =
        (-5 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec (f i) (f i)) := by
      rw [hΓeq, reducedChristoffel_rthc]
      fin_cases i <;>
        (ext r s; fin_cases r <;> fin_cases s <;>
          simp [f, rthcReducedCoeff_def, Fin.sum_univ_three,
            a, r12, r13, r23, c11, c22, c33, c12, c13, c23, c44, c55, c66] <;> norm_num)
    exact ⟨hunit, hprod, isAcousticAxis_of_polarization
      (isSymm_christoffelTensor
        (Elasticity.isHookeTensor_iff.mp (isHookeTensor_orthorhombicTensor ..)).2 1 (f i))
      hunit hpol⟩
  have hsum_pos : ∀ i : Fin 4, 0 < f i 0 + f i 1 + f i 2 := by
    intro i; fin_cases i <;> norm_num [f]
  refine ⟨c11, c22, c33, c12, c13, c23, c44, c55, c66, S, hstab,
    by norm_num [c11, c22], by norm_num [c22, c33], by norm_num [c11, c33],
    by norm_num [c44, c55], by norm_num [c55, c66], by norm_num [c44, c66],
    hr, hxy, hyz, hxz, hno_xy, hno_yz, hno_xz, hcross, by simp [S], ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact hob_ax i
  · intro u hu v hv _ hneg
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    have h0 := congrFun hneg 0; have h1 := congrFun hneg 1; have h2 := congrFun hneg 2
    simp only [Function.Embedding.coeFn_mk, Pi.neg_apply] at h0 h1 h2
    linarith [hsum_pos i, hsum_pos j]
  · intro T hT hnc
    refine rthc_total_card_le_sixteen a r12 r13 r23 hr hxy hyz hxz
      hno_xy hno_yz hno_xz hcross T (fun u hu ↦ ?_) hnc
    rw [← hΓeq]
    exact hT u hu

/-- Joint intended-domain witness for `hexagonal_conic_circle_of_opposite_signs` and
`hexagonal_oblique_isAcousticAxis_iff`: a Born-stable hexagonal crystal
($C_{11} = 4, C_{12} = 2, C_{13} = 1, C_{33} = 4, C_{44} = 2, \rho = 1$) whose radial and axial
cone coefficients $A = -1$ and $B = 1$ have opposite signs ($A B = -1 < 0$), realizing a full
circular cone of unit acoustic axes parameterized by $\varphi \in \mathbb{R}$. -/
theorem exists_bornStable_hexagonal_conic :
    ∃ (c11 c12 c13 c33 c44 : ℝ),
      let C := hexagonalTensor c11 c12 c13 c33 c44
      let A := (c11 - c12) / 2 - c44
      let B := c44 - c33 + (c13 + c44) ^ 2 / (c12 + (c11 - c12) / 2)
      (Elasticity.voigtMatrixOfTensor C).PosDef ∧
        c12 + (c11 - c12) / 2 ≠ 0 ∧
        c13 + c44 ≠ 0 ∧
        A * B < 0 ∧
        ∀ φ : ℝ,
          let n : Fin 3 → ℝ := ![Real.sqrt (B / (B - A)) * Real.cos φ,
            Real.sqrt (B / (B - A)) * Real.sin φ, Real.sqrt (-A / (B - A))]
          dotProduct n n = 1 ∧ IsAcousticAxis (christoffelTensor C 1 n) := by
  refine ⟨4, 2, 1, 4, 2, ?_, by norm_num, by norm_num, by norm_num, fun φ ↦
    hexagonal_conic_circle_of_opposite_signs 4 2 1 4 2 1 φ (by norm_num) one_ne_zero (by norm_num)⟩
  rw [hexagonalTensor_def]
  exact orthorhombic_posDef_of_minors (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2407_06717
