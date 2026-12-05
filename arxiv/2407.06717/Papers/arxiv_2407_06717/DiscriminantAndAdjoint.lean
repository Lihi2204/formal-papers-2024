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

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2407_06717.Defs

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discriminant, Rank-One, Adjoint, Khatkevich, and Alshits–Lothe Conditions

This module formalizes the special-direction properties, the cubic discriminant characterization,
the speed parameter and positive-definiteness bounds, and the rank-one, adjoint-matrix,
Khatkevich, and Alshits–Lothe acoustic-axis conditions from Yakov Itin, *Acoustic axes conditions
revised* (`arXiv:2407.06717v1`), under standard Lean axioms.

## Main declarations

- Special directions: `isPureShear_of_isPureLongitudinal`, `isPureShear_of_isAcousticAxis`, and
  concrete non-converse witnesses `exists_isPureShear_not_isPureLongitudinal` and
  `exists_isPureShear_not_isAcousticAxis`.
- Shifted eigenvalues & discriminant condition (Proposition 1): `mulVec_reducedChristoffel_iff`,
  `cubicDiscriminant_eq_zero_iff_isAcousticAxis`, `isAcousticAxis_iff_discriminant`,
  `discriminant_iff_trace_cube`, `isAcousticAxis_iff_trace_cube`, speed-parameter identities
  (`trace_sq_eq_six_mul_sq_speedParam`, `det_eq_neg_two_mul_cube_speedParam`,
  `charpoly_eq_speedParam`, `exists_orthogonal_diag_speedParam`), axis-type equivalences, and
  `posDef_iff_speedParam_bounds`.
- Rank-one and adjoint conditions (Propositions 2 and 3): `adjugate_smul_one_sub_eq_zero_iff`,
  `rank_smul_one_sub_eq_one_iff`, `isAcousticAxis_iff_adjoint`, `adjoint_cond_iff_trace_split`,
  and `adjoint_cond_conj_orthogonal`.
- Khatkevich conditions: `khatkevichR1`, `khatkevichR2`, `khatkevich_of_isAcousticAxis`,
  `isAcousticAxis_iff_khatkevich`, and `exists_khatkevich_zero_not_isAcousticAxis`.
- Alshits–Lothe conditions: `alshitsLotheR3`–`alshitsLotheR7`, `SatisfiesAlshitsLothe`,
  `alshitsLothe_exceptional_of_offDiag_zero`, `isAcousticAxis_iff_alshitsLothe`, and
  `satisfiesAlshitsLothe_conj_orthogonal`.

## Source correspondence

Section 2 (special directions, shifted eigenvalues, Proposition 1 `ac-ax16`, speed parameter
`ac-ax16x`–`ac-ax17x`, classification, phase speeds and bounds `bound`), Section 3.1
(Proposition 2, Proposition 3 `adj-ax-cond`, trace split), Section 3.2 (Khatkevich conditions
`Khat1`–`Khat4`, `assump1`), and Section 3.3 (Alshits–Lothe conditions `Al2`–`Al3`, `adj-ax-cond1`,
and exceptional case analysis) of `arXiv:2407.06717v1`.
-/

@[expose] public section

namespace Papers.arxiv_2407_06717

open Matrix Polynomial

/-! ### Private Algebraic Helpers -/

/-- Extracting the $X^2$, $X^1$, and $X^0$ coefficients from an equality of monic cubics. -/
private lemma monic_cubic_coeffs_eq' {a₂ a₁ a₀ b₂ b₁ b₀ : ℝ}
    (h : X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) :
    a₂ = b₂ ∧ a₁ = b₁ ∧ a₀ = b₀ := by
  have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h
  have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  exact ⟨hc2, hc1, hc0⟩

/-- Symmetrized componentwise characterization of $\mathrm{adj}(\sigma\mathbf{I} - A) = 0$ for a
symmetric $3 \times 3$ matrix $A$. -/
private lemma adjugate_smul_one_sub_eq_zero_iff_entries {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (σ : ℝ) :
    (σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).adjugate = 0 ↔
      (σ - A 1 1) * (σ - A 2 2) - A 1 2 ^ 2 = 0 ∧
      (σ - A 0 0) * (σ - A 2 2) - A 0 2 ^ 2 = 0 ∧
      (σ - A 0 0) * (σ - A 1 1) - A 0 1 ^ 2 = 0 ∧
      (σ - A 2 2) * A 0 1 + A 0 2 * A 1 2 = 0 ∧
      (σ - A 1 1) * A 0 2 + A 0 1 * A 1 2 = 0 ∧
      (σ - A 0 0) * A 1 2 + A 0 1 * A 0 2 = 0 := by
  have h10 : A 1 0 = A 0 1 := congrFun (congrFun hA.eq 0) 1
  have h20 : A 2 0 = A 0 2 := congrFun (congrFun hA.eq 0) 2
  have h21 : A 2 1 = A 1 2 := congrFun (congrFun hA.eq 1) 2
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    have h22 := congrFun (congrFun h 2) 2
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    have h12 := congrFun (congrFun h 1) 2
    simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Pi.single_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, one_mul, zero_mul,
      h10, h20, h21] at h00 h11 h22 h01 h02 h12
    refine ⟨by linear_combination h00, by linear_combination h11, by linear_combination h22,
      by linear_combination h01, by linear_combination h02, by linear_combination h12⟩
  · rintro ⟨e00, e11, e22, e01, e02, e12⟩
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.adjugate_apply,
        Matrix.det_fin_three, Matrix.updateRow_apply, Pi.single_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.isValue,
        ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, one_mul, zero_mul, h10, h20, h21]
    · linear_combination e00
    · linear_combination e01
    · linear_combination e02
    · linear_combination e01
    · linear_combination e11
    · linear_combination e12
    · linear_combination e02
    · linear_combination e12
    · linear_combination e22

/-! ### 1. Special Directions -/

/-- Every pure longitudinal direction of a real symmetric $3 \times 3$ matrix is also a pure shear
direction. -/
theorem isPureShear_of_isPureLongitudinal {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ.IsSymm)
    {n : Fin 3 → ℝ} (hn : IsPureLongitudinal Γ n) : IsPureShear Γ n := by
  obtain ⟨_, l, hmul⟩ := isPureLongitudinal_iff.mp hn
  obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diagonal_of_isSymm hΓ
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  let e := (isHermitian_of_isSymm hΓ).eigenvalues
  let w : Fin 3 → ℝ := Qᵀ *ᵥ n
  have hw : Matrix.diagonal e *ᵥ w = l • w := by
    calc
      Matrix.diagonal e *ᵥ w = (Qᵀ * Q) *ᵥ (Matrix.diagonal e *ᵥ (Qᵀ *ᵥ n)) := by
        rw [hQtQ, Matrix.one_mulVec]
      _ = Qᵀ *ᵥ ((Q * Matrix.diagonal e * Qᵀ) *ᵥ n) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Qᵀ *ᵥ (Γ *ᵥ n) := by rw [← hdiag]
      _ = l • w := by rw [hmul, Matrix.mulVec_smul]
  by_cases hex : ∃ i : Fin 3, w i = 0
  · obtain ⟨i, hi⟩ := hex
    refine ⟨Q *ᵥ Pi.single i (1 : ℝ), ?_, ?_, e i, ?_⟩
    · intro h0
      have h1 : Qᵀ *ᵥ (Q *ᵥ Pi.single i (1 : ℝ)) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec] at h1
      have h2 := congrFun h1 i
      simp at h2
    · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      change dotProduct w (Pi.single i (1 : ℝ)) = 0
      simp [hi]
    · calc
        Γ *ᵥ (Q *ᵥ Pi.single i (1 : ℝ))
            = (Q * Matrix.diagonal e * Qᵀ) *ᵥ (Q *ᵥ Pi.single i (1 : ℝ)) := by rw [hdiag]
        _ = Q *ᵥ (Matrix.diagonal e *ᵥ ((Qᵀ * Q) *ᵥ Pi.single i (1 : ℝ))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Q *ᵥ (Matrix.diagonal e *ᵥ Pi.single i (1 : ℝ)) := by rw [hQtQ, Matrix.one_mulVec]
        _ = Q *ᵥ (e i • Pi.single i (1 : ℝ)) := by
          congr 1
          ext j
          by_cases hji : j = i
          · subst hji; simp [Matrix.mulVec_diagonal]
          · simp [Matrix.mulVec_diagonal, hji]
        _ = e i • (Q *ᵥ Pi.single i (1 : ℝ)) := Matrix.mulVec_smul Q (e i) _
  · push Not at hex
    have heq : ∀ i : Fin 3, e i = l := by
      intro i
      have hwi := congrFun hw i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hwi
      exact mul_right_cancel₀ (hex i) hwi
    have hΓscalar : Γ = l • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      have hde : Matrix.diagonal e = l • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [heq i]
        · simp [hij]
      rw [hdiag, hde, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQt]
    by_cases hn01 : n 0 = 0 ∧ n 1 = 0
    · refine ⟨![1, 0, 0], ?_, ?_, l, ?_⟩
      · intro h0
        have := congrFun h0 0
        norm_num at this
      · simp [dotProduct, Fin.sum_univ_three, hn01.1, hn01.2]
      · rw [hΓscalar, Matrix.smul_mulVec, Matrix.one_mulVec]
    · refine ⟨![-n 1, n 0, 0], ?_, ?_, l, ?_⟩
      · intro h0
        have h00 := congrFun h0 0
        have h01 := congrFun h0 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, neg_eq_zero]
          at h00 h01
        exact hn01 ⟨h01, h00⟩
      · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      · rw [hΓscalar, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Pure shear directions need not be pure longitudinal directions. -/
theorem exists_isPureShear_not_isPureLongitudinal :
    ∃ (Γ : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ),
      Γ.IsSymm ∧ n ≠ 0 ∧ IsPureShear Γ n ∧ ¬ IsPureLongitudinal Γ n := by
  refine ⟨Matrix.diagonal ![1, 2, 3], ![1, 1, 0], Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · refine ⟨![0, 0, 1], ?_, ?_, 3, ?_⟩
    · intro h
      have := congrFun h 2
      norm_num at this
    · simp [dotProduct, Fin.sum_univ_three]
    · ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal]
  · rintro ⟨_, l, hmul⟩
    have h0 := congrFun hmul 0
    have h1 := congrFun hmul 1
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h0 h1
    linarith

/-- Every acoustic axis of a real symmetric $3 \times 3$ matrix is a pure shear direction: the
two-dimensional eigenspace $L_1$ associated with the double eigenvalue intersects the orthogonal
complement $L_2 = \mathbf{n}^\perp$ nontrivially in $\mathbb{R}^3$. -/
theorem isPureShear_of_isAcousticAxis {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ.IsSymm)
    (hax : IsAcousticAxis Γ) (n : Fin 3 → ℝ) : IsPureShear Γ n := by
  set Y := reducedChristoffel Γ
  set γ := traceParam Γ
  have hY : Y.IsSymm := isSymm_reducedChristoffel hΓ
  have htr : Y.trace = 0 := trace_reducedChristoffel Γ
  obtain ⟨σ, hchar⟩ := (isAcousticAxis_traceless_iff htr).mp (isAcousticAxis_iff_reduced.mp hax)
  obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diag_acousticAxis hY hchar
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  let u₁ : Fin 3 → ℝ := Q *ᵥ ![1, 0, 0]
  let u₂ : Fin 3 → ℝ := Q *ᵥ ![0, 1, 0]
  have hu₁ : Γ *ᵥ u₁ = (γ + σ) • u₁ := by
    have hYu₁ : Y *ᵥ u₁ = σ • u₁ := by
      calc
        Y *ᵥ u₁ = (Q * Matrix.diagonal ![σ, σ, -2 * σ] * Qᵀ) *ᵥ (Q *ᵥ ![1, 0, 0]) := by
          rw [hdiag]
        _ = Q *ᵥ (Matrix.diagonal ![σ, σ, -2 * σ] *ᵥ ((Qᵀ * Q) *ᵥ ![1, 0, 0])) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Q *ᵥ (Matrix.diagonal ![σ, σ, -2 * σ] *ᵥ ![1, 0, 0]) := by
          rw [hQtQ, Matrix.one_mulVec]
        _ = Q *ᵥ (σ • ![1, 0, 0]) := by
          congr 1; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
        _ = σ • u₁ := Matrix.mulVec_smul Q σ _
    rw [christoffel_eq_reduced_add_traceParam Γ, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    change Y *ᵥ u₁ + γ • u₁ = (γ + σ) • u₁
    rw [hYu₁, add_smul, add_comm]
  have hu₂ : Γ *ᵥ u₂ = (γ + σ) • u₂ := by
    have hYu₂ : Y *ᵥ u₂ = σ • u₂ := by
      calc
        Y *ᵥ u₂ = (Q * Matrix.diagonal ![σ, σ, -2 * σ] * Qᵀ) *ᵥ (Q *ᵥ ![0, 1, 0]) := by
          rw [hdiag]
        _ = Q *ᵥ (Matrix.diagonal ![σ, σ, -2 * σ] *ᵥ ((Qᵀ * Q) *ᵥ ![0, 1, 0])) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Q *ᵥ (Matrix.diagonal ![σ, σ, -2 * σ] *ᵥ ![0, 1, 0]) := by
          rw [hQtQ, Matrix.one_mulVec]
        _ = Q *ᵥ (σ • ![0, 1, 0]) := by
          congr 1; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
        _ = σ • u₂ := Matrix.mulVec_smul Q σ _
    rw [christoffel_eq_reduced_add_traceParam Γ, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    change Y *ᵥ u₂ + γ • u₂ = (γ + σ) • u₂
    rw [hYu₂, add_smul, add_comm]
  let c₁ : ℝ := dotProduct n u₁
  let c₂ : ℝ := dotProduct n u₂
  by_cases hc : c₁ = 0 ∧ c₂ = 0
  · refine ⟨u₁, ?_, hc.1, γ + σ, hu₁⟩
    intro h0
    have h1 : Qᵀ *ᵥ u₁ = 0 := by rw [h0, Matrix.mulVec_zero]
    simp only [u₁, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec] at h1
    have h2 := congrFun h1 0
    norm_num at h2
  · refine ⟨c₂ • u₁ - c₁ • u₂, ?_, ?_, γ + σ, ?_⟩
    · intro h0
      have h1 : Qᵀ *ᵥ (c₂ • u₁ - c₁ • u₂) = 0 := by rw [h0, Matrix.mulVec_zero]
      simp only [u₁, u₂, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQtQ,
        Matrix.one_mulVec] at h1
      have h10 := congrFun h1 0
      have h11 := congrFun h1 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero, zero_sub, Pi.zero_apply, neg_eq_zero]
        at h10 h11
      exact hc ⟨h11, h10⟩
    · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
      change c₂ * c₁ - c₁ * c₂ = 0
      ring
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hu₁, hu₂, smul_sub,
        smul_comm c₂, smul_comm c₁]

/-! ### 2. Shifted Eigenvalues and Discriminant Condition -/

/-- The eigenvectors of the reduced Christoffel tensor $\mathbf{Y} = \Gamma - \gamma\mathbf{I}$
coincide with those of $\Gamma$, with eigenvalues shifted by $\gamma = \mathrm{tr}\,\Gamma / 3$. -/
theorem mulVec_reducedChristoffel_iff (Γ : Matrix (Fin 3) (Fin 3) ℝ) (U : Fin 3 → ℝ) (l : ℝ) :
    reducedChristoffel Γ *ᵥ U = (l - traceParam Γ) • U ↔ Γ *ᵥ U = l • U := by
  rw [reducedChristoffel_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  constructor <;> intro h
  · exact sub_left_inj.mp h
  · rw [h]

/-- The eigenvalues of a real symmetric traceless $3 \times 3$ matrix sum to zero. -/
theorem sum_eigenvalues_traceless {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) :
    ∑ i : Fin 3, (isHermitian_of_isSymm hY).eigenvalues i = 0 := by
  have h := (isHermitian_of_isSymm hY).trace_eq_sum_eigenvalues
  simpa [htr] using h.symm

/-- Shifting $\Gamma$ to $\mathbf{Y} = \Gamma - \gamma\mathbf{I}$ evaluates the characteristic
polynomial at the shifted eigenvalue $\rho = \lambda - \gamma$. -/
theorem eval_charpoly_reducedChristoffel (Γ : Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) :
    (reducedChristoffel Γ).charpoly.eval (l - traceParam Γ) = Γ.charpoly.eval l := by
  rw [reducedChristoffel_eq, charpoly_sub_smul_one, Polynomial.eval_comp]
  simp

/-- The shifted eigenvalue $\lambda - \gamma$ of $\mathbf{Y}$ has the same algebraic multiplicity
as the eigenvalue $\lambda$ of $\Gamma$. -/
theorem rootMultiplicity_charpoly_reducedChristoffel (Γ : Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) :
    (reducedChristoffel Γ).charpoly.rootMultiplicity (l - traceParam Γ) =
      Γ.charpoly.rootMultiplicity l := by
  set γ := traceParam Γ
  have hcomp : (reducedChristoffel Γ).charpoly = Γ.charpoly.comp (X + C γ) := by
    rw [reducedChristoffel_eq]
    exact charpoly_sub_smul_one Γ γ
  have hback : Γ.charpoly = (reducedChristoffel Γ).charpoly.comp (X - C γ) := by
    rw [hcomp, Polynomial.comp_assoc]
    have hid : (X + C γ).comp (X - C γ) = X := by
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      ring
    rw [hid, Polynomial.comp_X]
  have hdvd : ∀ k : ℕ,
      (X - C (l - γ)) ^ k ∣ (reducedChristoffel Γ).charpoly ↔ (X - C l) ^ k ∣ Γ.charpoly := by
    intro k
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (X - C γ), ?_⟩
      rw [hback, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, map_sub]
      ring
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (X + C γ), ?_⟩
      rw [hcomp, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, map_sub]
      ring
  have hneΓ : Γ.charpoly ≠ 0 := (Matrix.charpoly_monic Γ).ne_zero
  have hneY : (reducedChristoffel Γ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic (reducedChristoffel Γ)).ne_zero
  apply le_antisymm
  · exact (Polynomial.le_rootMultiplicity_iff hneΓ).mpr
      ((hdvd _).mp (Polynomial.pow_rootMultiplicity_dvd _ _))
  · exact (Polynomial.le_rootMultiplicity_iff hneY).mpr
      ((hdvd _).mpr (Polynomial.pow_rootMultiplicity_dvd _ _))

/-- For $M = 0$, `cubicDiscriminant` agrees with `Real.depressedCubicDiscriminant`. -/
theorem cubicDiscriminant_eq_depressed (p q : ℝ) :
    cubicDiscriminant 0 p q = Real.depressedCubicDiscriminant p q := by
  rw [cubicDiscriminant_def, Real.depressedCubicDiscriminant_def]
  ring

/-- Depressed cubic discriminant evaluated on the traceless $3 \times 3$ matrix invariants. -/
theorem cubicDiscriminant_traceless (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    cubicDiscriminant 0 (-(1 / 2 : ℝ) * (Y ^ 2).trace) (-Y.det) =
      (1 / 2 : ℝ) * (Y ^ 2).trace ^ 3 - 27 * Y.det ^ 2 := by
  rw [cubicDiscriminant_def]
  ring

/-- For any real symmetric $3 \times 3$ matrix $\Gamma$, the cubic discriminant of its
characteristic polynomial equals the squared product of eigenvalue differences and vanishes if and
only if `IsAcousticAxis Γ`. -/
theorem cubicDiscriminant_eq_zero_iff_isAcousticAxis {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hΓ : Γ.IsSymm) :
    cubicDiscriminant (-Γ.trace) ((1 / 2 : ℝ) * (Γ.trace ^ 2 - (Γ ^ 2).trace)) (-Γ.det) = 0 ↔
      IsAcousticAxis Γ := by
  let e := (isHermitian_of_isSymm hΓ).eigenvalues
  have hchar1 := charpoly_fin_three_invariants Γ
  have hchar2 : Γ.charpoly =
      X ^ 3 + C (-(e 0 + e 1 + e 2)) * X ^ 2 +
        C (e 0 * e 1 + e 0 * e 2 + e 1 * e 2) * X + C (-(e 0 * e 1 * e 2)) := by
    rw [charpoly_eq_prod_eigenvalues_fin_three hΓ]
    simp only [map_neg, map_add, map_mul]
    ring
  obtain ⟨hM, hP, hQ⟩ := monic_cubic_coeffs_eq' (hchar1.symm.trans hchar2)
  have hdisc :
      cubicDiscriminant (-Γ.trace) ((1 / 2 : ℝ) * (Γ.trace ^ 2 - (Γ ^ 2).trace)) (-Γ.det) =
        (e 0 - e 1) ^ 2 * (e 0 - e 2) ^ 2 * (e 1 - e 2) ^ 2 := by
    rw [hM, hP, hQ, cubicDiscriminant_def]
    ring
  rw [hdisc, isAcousticAxis_iff_exists_eq_eigenvalues hΓ]
  constructor
  · intro h0
    simp only [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at h0
    rcases h0 with (h01 | h02) | h12
    · exact ⟨0, 1, by decide, h01⟩
    · exact ⟨0, 2, by decide, h02⟩
    · exact ⟨1, 2, by decide, h12⟩
  · rintro ⟨i, j, hij, heq⟩
    change e i = e j at heq
    fin_cases i <;> fin_cases j <;> simp_all

/-- Discriminant condition for an acoustic axis in determinant–trace form: a symmetric traceless
$3 \times 3$ matrix $\mathbf{Y}$ represents an acoustic axis if and only if
$2 (\det \mathbf{Y})^2 = (\frac{1}{3}\,\mathrm{tr}\,\mathbf{Y}^2)^3$. -/
theorem isAcousticAxis_iff_discriminant {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) :
    IsAcousticAxis Y ↔ 2 * Y.det ^ 2 = ((1 / 3 : ℝ) * (Y ^ 2).trace) ^ 3 := by
  rw [← cubicDiscriminant_eq_zero_iff_isAcousticAxis hY, htr]
  have h1 : (1 / 2 : ℝ) * ((0 : ℝ) ^ 2 - (Y ^ 2).trace) = -(1 / 2 : ℝ) * (Y ^ 2).trace := by ring
  rw [neg_zero, h1, cubicDiscriminant_traceless]
  constructor <;> intro h <;> linarith [show ((1 / 3 : ℝ) * (Y ^ 2).trace) ^ 3 =
    (1 / 27 : ℝ) * (Y ^ 2).trace ^ 3 by ring]

/-- Equivalence between the determinant and trace-cube forms of the acoustic-axis discriminant
condition via the Cayley–Hamilton identity $\mathrm{tr}(\mathbf{Y}^3) = 3 \det \mathbf{Y}$. -/
theorem discriminant_iff_trace_cube {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) :
    2 * Y.det ^ 2 = ((1 / 3 : ℝ) * (Y ^ 2).trace) ^ 3 ↔
      6 * (Y ^ 3).trace ^ 2 = (Y ^ 2).trace ^ 3 := by
  rw [trace_cube_eq_three_mul_det htr]
  constructor <;> intro h
  · linear_combination 27 * h
  · linear_combination (1 / 27 : ℝ) * h

/-- Discriminant condition for an acoustic axis in pure trace form:
$6 (\mathrm{tr}\,\mathbf{Y}^3)^2 = (\mathrm{tr}\,\mathbf{Y}^2)^3$. -/
theorem isAcousticAxis_iff_trace_cube {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) :
    IsAcousticAxis Y ↔ 6 * (Y ^ 3).trace ^ 2 = (Y ^ 2).trace ^ 3 :=
  (isAcousticAxis_iff_discriminant hY htr).trans (discriminant_iff_trace_cube htr)

/-- Pure shear directions need not be acoustic axes. -/
theorem exists_isPureShear_not_isAcousticAxis :
    ∃ (Γ : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ),
      Γ.IsSymm ∧ n ≠ 0 ∧ IsPureShear Γ n ∧ ¬ IsAcousticAxis Γ := by
  refine ⟨Matrix.diagonal ![1, 2, 3], ![1, 1, 0], Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · refine ⟨![0, 0, 1], ?_, ?_, 3, ?_⟩
    · intro h
      have := congrFun h 2
      norm_num at this
    · simp [dotProduct, Fin.sum_univ_three]
    · ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal]
  · intro hax
    have h0 := (cubicDiscriminant_eq_zero_iff_isAcousticAxis
      (Matrix.isSymm_diagonal (![1, 2, 3] : Fin 3 → ℝ))).mpr hax
    simp only [cubicDiscriminant_def, Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.det_diagonal, Fin.sum_univ_three, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.reduceEq,
      mul_zero, add_zero, zero_add] at h0
    norm_num at h0

/-- The discriminant condition is homogeneous and invariant under nonzero scalar rescaling
$\mathbf{Y} \mapsto c \mathbf{Y}$. -/
theorem discriminant_smul_iff (Y : Matrix (Fin 3) (Fin 3) ℝ) {c : ℝ} (hc : c ≠ 0) :
    2 * (c • Y).det ^ 2 = ((1 / 3 : ℝ) * ((c • Y) ^ 2).trace) ^ 3 ↔
      2 * Y.det ^ 2 = ((1 / 3 : ℝ) * (Y ^ 2).trace) ^ 3 := by
  rw [Matrix.det_smul, Fintype.card_fin, smul_pow, Matrix.trace_smul]
  simp only [smul_eq_mul]
  have hc6 : c ^ 6 ≠ 0 := pow_ne_zero 6 hc
  constructor <;> intro h
  · apply mul_left_cancel₀ hc6
    linear_combination h
  · linear_combination c ^ 6 * h

/-- Rescaling the propagation vector $\mathbf{n} \mapsto c \mathbf{n}$ ($c \ne 0$) preserves the
discriminant condition for the reduced Christoffel tensor (homogeneity of degree $12$ in
$\mathbf{n}$). -/
theorem discriminant_christoffelTensor_smul_dir_iff (C : Elasticity.FourthOrderTensor (Fin 3))
    (ρ : ℝ) (n : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    2 * (reducedChristoffel (christoffelTensor C ρ (c • n))).det ^ 2 =
        ((1 / 3 : ℝ) * (reducedChristoffel (christoffelTensor C ρ (c • n)) ^ 2).trace) ^ 3 ↔
      2 * (reducedChristoffel (christoffelTensor C ρ n)).det ^ 2 =
        ((1 / 3 : ℝ) * (reducedChristoffel (christoffelTensor C ρ n) ^ 2).trace) ^ 3 := by
  rw [christoffelTensor_smul_dir, reducedChristoffel_smul]
  exact discriminant_smul_iff _ (pow_ne_zero 2 hc)

/-- The discriminant condition is invariant under orthogonal coordinate transformations
$\mathbf{Y} \mapsto Q \mathbf{Y} Q^\top$. -/
theorem discriminant_conj_orthogonal_iff (Y : Matrix (Fin 3) (Fin 3) ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    2 * (Q * Y * Qᵀ).det ^ 2 = ((1 / 3 : ℝ) * ((Q * Y * Qᵀ) ^ 2).trace) ^ 3 ↔
      2 * Y.det ^ 2 = ((1 / 3 : ℝ) * (Y ^ 2).trace) ^ 3 := by
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  have hdetQ : Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hQQt
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    simpa [sq] using h1
  have hdet : (Q * Y * Qᵀ).det = Y.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    linear_combination Y.det * hdetQ
  have htr2 : ((Q * Y * Qᵀ) ^ 2).trace = (Y ^ 2).trace := by
    have hsq : (Q * Y * Qᵀ) ^ 2 = Q * (Y ^ 2) * Qᵀ := by
      simp only [sq, Matrix.mul_assoc]
      calc
        Q * (Y * (Qᵀ * (Q * (Y * Qᵀ))))
            = Q * (Y * ((Qᵀ * Q) * (Y * Qᵀ))) := by simp only [Matrix.mul_assoc]
        _ = Q * (Y * (Y * Qᵀ)) := by rw [hQtQ, Matrix.one_mul]
    rw [hsq, Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul]
  rw [hdet, htr2]

/-! ### 3. Speed Parameter, Axis Classification, Phase Speeds, and Bounds -/

/-- Auxiliary identity extracting $\mathrm{tr}(\mathbf{Y}^2) = 6\sigma^2$, $\det \mathbf{Y} =
-2\sigma^3$, and $\mathrm{speedParam}\,\mathbf{Y} = \sigma$ from a factored traceless
characteristic polynomial. -/
private lemma traceless_invariants_of_charpoly {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0)
    {σ : ℝ} (hchar : Y.charpoly = (X - C σ) ^ 2 * (X + C (2 * σ))) :
    (Y ^ 2).trace = 6 * σ ^ 2 ∧ Y.det = -2 * σ ^ 3 ∧ speedParam Y = σ := by
  have h1 := charpoly_traceless_fin_three htr
  have h2 : (X - C σ) ^ 2 * (X + C (2 * σ)) =
      X ^ 3 + C 0 * X ^ 2 + C (-3 * σ ^ 2) * X + C (2 * σ ^ 3) := by
    simp only [map_zero, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have heq : X ^ 3 + C 0 * X ^ 2 + C (-(1 / 2 : ℝ) * (Y ^ 2).trace) * X + C (-Y.det) =
      X ^ 3 + C 0 * X ^ 2 + C (-3 * σ ^ 2) * X + C (2 * σ ^ 3) := by
    have h1' : Y.charpoly =
        X ^ 3 + C 0 * X ^ 2 + C (-(1 / 2 : ℝ) * (Y ^ 2).trace) * X + C (-Y.det) := by
      rw [h1]; simp
    exact h1'.symm.trans (hchar.trans h2)
  obtain ⟨_, hP, hQ⟩ := monic_cubic_coeffs_eq' heq
  have htr2 : (Y ^ 2).trace = 6 * σ ^ 2 := by linarith
  have hdet : Y.det = -2 * σ ^ 3 := by linarith
  refine ⟨htr2, hdet, ?_⟩
  rw [speedParam_def, htr2, hdet]
  by_cases hσ : σ = 0
  · subst hσ; simp
  · field_simp [hσ]
    ring

/-- Along an acoustic axis, $\mathrm{tr}(\mathbf{Y}^2) = 6 \sigma^2$ where $\sigma$ is the speed
parameter. -/
theorem trace_sq_eq_six_mul_sq_speedParam {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0)
    (hax : IsAcousticAxis Y) :
    (Y ^ 2).trace = 6 * speedParam Y ^ 2 := by
  obtain ⟨σ, hchar⟩ := (isAcousticAxis_traceless_iff htr).mp hax
  obtain ⟨htr2, _, hsp⟩ := traceless_invariants_of_charpoly htr hchar
  rw [hsp, htr2]

/-- Along an acoustic axis, $\det \mathbf{Y} = -2 \sigma^3$ where $\sigma$ is the speed
parameter. -/
theorem det_eq_neg_two_mul_cube_speedParam {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0)
    (hax : IsAcousticAxis Y) :
    Y.det = -2 * speedParam Y ^ 3 := by
  obtain ⟨σ, hchar⟩ := (isAcousticAxis_traceless_iff htr).mp hax
  obtain ⟨_, hdet, hsp⟩ := traceless_invariants_of_charpoly htr hchar
  rw [hsp, hdet]

/-- Along an acoustic axis, the characteristic polynomial of a traceless $3 \times 3$ matrix
factors in terms of its speed parameter as $(X - \sigma)^2 (X + 2\sigma)$. -/
theorem charpoly_eq_speedParam {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0)
    (hax : IsAcousticAxis Y) :
    Y.charpoly = (X - C (speedParam Y)) ^ 2 * (X + C (2 * speedParam Y)) := by
  obtain ⟨σ, hchar⟩ := (isAcousticAxis_traceless_iff htr).mp hax
  obtain ⟨_, _, hsp⟩ := traceless_invariants_of_charpoly htr hchar
  rw [hsp, hchar]

/-- Along an acoustic axis, a symmetric traceless $3 \times 3$ matrix is orthogonally similar to
$\mathrm{diag}(\sigma, \sigma, -2\sigma)$ where $\sigma = \mathrm{speedParam}\,\mathbf{Y}$. -/
theorem exists_orthogonal_diag_speedParam {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) (hax : IsAcousticAxis Y) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        Y = Q * Matrix.diagonal ![speedParam Y, speedParam Y, -2 * speedParam Y] * Qᵀ :=
  exists_orthogonal_diag_acousticAxis hY (charpoly_eq_speedParam htr hax)

/-- Along an acoustic axis, prolate type ($\sigma < 0$) is characterized by $\det \mathbf{Y} > 0$.
-/
theorem isProlateAxis_iff_det_pos {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0)
    (hax : IsAcousticAxis Y) :
    IsProlateAxis Y ↔ 0 < Y.det := by
  rw [isProlateAxis_iff, det_eq_neg_two_mul_cube_speedParam htr hax]
  refine ⟨fun ⟨_, hσ⟩ ↦ ?_, fun hdet ↦ ⟨hax, ?_⟩⟩
  · have hcube : speedParam Y ^ 3 < 0 := by nlinarith [sq_pos_of_neg hσ]
    linarith
  · by_contra hle
    push Not at hle
    have hcube : 0 ≤ speedParam Y ^ 3 := pow_nonneg hle 3
    linarith

/-- Along an acoustic axis, oblate type ($\sigma > 0$) is characterized by $\det \mathbf{Y} < 0$.
-/
theorem isOblateAxis_iff_det_neg {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0)
    (hax : IsAcousticAxis Y) :
    IsOblateAxis Y ↔ Y.det < 0 := by
  rw [isOblateAxis_iff, det_eq_neg_two_mul_cube_speedParam htr hax]
  refine ⟨fun ⟨_, hσ⟩ ↦ ?_, fun hdet ↦ ⟨hax, ?_⟩⟩
  · have hcube : 0 < speedParam Y ^ 3 := pow_pos hσ 3
    linarith
  · by_contra hle
    push Not at hle
    have hcube : speedParam Y ^ 3 ≤ 0 := by nlinarith [sq_nonneg (speedParam Y)]
    linarith

/-- For a symmetric traceless $3 \times 3$ matrix, spherical acoustic-axis type ($\sigma = 0$) is
characterized by $\mathbf{Y} = 0$. -/
theorem isSphericalAxis_iff_eq_zero {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) :
    IsSphericalAxis Y ↔ Y = 0 := by
  constructor
  · rintro ⟨hax, hσ⟩
    have htr2 := trace_sq_eq_six_mul_sq_speedParam htr hax
    rw [hσ] at htr2
    norm_num at htr2
    exact (trace_sq_eq_zero_iff hY).mp htr2
  · rintro rfl
    refine ⟨isAcousticAxis_zero, ?_⟩
    simp [speedParam_def]

/-- Along an acoustic axis, the characteristic polynomial of the full Christoffel tensor $\Gamma$
has double eigenvalue $\gamma + \sigma$ and single eigenvalue $\gamma - 2\sigma$. -/
theorem charpoly_eq_traceParam_speedParam {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hax : IsAcousticAxis Γ) :
    Γ.charpoly =
      (X - C (traceParam Γ + speedParam (reducedChristoffel Γ))) ^ 2 *
        (X - C (traceParam Γ - 2 * speedParam (reducedChristoffel Γ))) := by
  set γ := traceParam Γ
  set Y := reducedChristoffel Γ
  set σ := speedParam Y
  have hY : Y.charpoly = (X - C σ) ^ 2 * (X + C (2 * σ)) :=
    charpoly_eq_speedParam (trace_reducedChristoffel Γ) (isAcousticAxis_iff_reduced.mp hax)
  have hcomp : Y.charpoly = Γ.charpoly.comp (X + C γ) := by
    rw [show Y = Γ - γ • (1 : Matrix (Fin 3) (Fin 3) ℝ) from reducedChristoffel_eq Γ]
    exact charpoly_sub_smul_one Γ γ
  have hback : Γ.charpoly = Y.charpoly.comp (X - C γ) := by
    rw [hcomp, Polynomial.comp_assoc]
    have hid : (X + C γ).comp (X - C γ) = X := by
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      ring
    rw [hid, Polynomial.comp_X]
  rw [hback, hY]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  ring

/-- Along an acoustic axis, positive definiteness of $\Gamma$ is equivalent to the speed-parameter
bounds $-\gamma < \sigma < \gamma / 2$. -/
theorem posDef_iff_speedParam_bounds {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ.IsSymm)
    (hax : IsAcousticAxis Γ) :
    Γ.PosDef ↔
      -traceParam Γ < speedParam (reducedChristoffel Γ) ∧
        speedParam (reducedChristoffel Γ) < traceParam Γ / 2 := by
  set γ := traceParam Γ
  set σ := speedParam (reducedChristoffel Γ)
  let hH := isHermitian_of_isSymm hΓ
  let e := hH.eigenvalues
  have hpos : Γ.PosDef ↔ ∀ i : Fin 3, 0 < e i := hH.posDef_iff_eigenvalues_pos
  have hchar : (X - C (e 0)) * (X - C (e 1)) * (X - C (e 2)) =
      (X - C (γ + σ)) ^ 2 * (X - C (γ - 2 * σ)) :=
    (charpoly_eq_prod_eigenvalues_fin_three hΓ).symm.trans (charpoly_eq_traceParam_speedParam hax)
  have hroots : ∀ i : Fin 3, e i = γ + σ ∨ e i = γ - 2 * σ := by
    intro i
    have hev : ((X - C (γ + σ)) ^ 2 * (X - C (γ - 2 * σ))).eval (e i) = 0 := by
      rw [← hchar]
      fin_cases i <;> simp [Polynomial.eval_mul, Polynomial.eval_sub]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hev
    exact hev
  have hex_double : ∃ i : Fin 3, e i = γ + σ := by
    have hev : ((X - C (e 0)) * (X - C (e 1)) * (X - C (e 2))).eval (γ + σ) = 0 := by
      rw [hchar]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hev
    rcases hev with (h0 | h1) | h2
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
  have hex_single : ∃ i : Fin 3, e i = γ - 2 * σ := by
    have hev : ((X - C (e 0)) * (X - C (e 1)) * (X - C (e 2))).eval (γ - 2 * σ) = 0 := by
      rw [hchar]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hev
    rcases hev with (h0 | h1) | h2
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
  rw [hpos]
  constructor
  · intro hall
    obtain ⟨i, hi⟩ := hex_double
    obtain ⟨j, hj⟩ := hex_single
    have h1 := hall i
    have h2 := hall j
    rw [hi] at h1
    rw [hj] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩ i
    rcases hroots i with h | h <;> rw [h] <;> linarith

/-! ### 4. Rank-One and Adjoint Matrix Conditions -/

/-- Orthogonal conjugation preserves the rank of a $3 \times 3$ matrix. -/
private lemma rank_conj_orthogonal (A : Matrix (Fin 3) (Fin 3) ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (Q * A * Qᵀ).rank = A.rank := by
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  apply le_antisymm
  · calc
      (Q * A * Qᵀ).rank ≤ (Q * A).rank := Matrix.rank_mul_le_left _ _
      _ ≤ A.rank := Matrix.rank_mul_le_right _ _
  · have hback : A = Qᵀ * (Q * A * Qᵀ) * Q := by
      calc
        A = 1 * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Qᵀ * Q) * A * (Qᵀ * Q) := by rw [hQtQ]
        _ = Qᵀ * (Q * A * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hback]
    calc
      (Qᵀ * (Q * A * Qᵀ) * Q).rank ≤ (Qᵀ * (Q * A * Qᵀ)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Q * A * Qᵀ).rank := Matrix.rank_mul_le_right _ _

/-- For a symmetric traceless $3 \times 3$ matrix $\mathbf{Y}$ and scalar $\sigma$, the adjugate
of $\sigma \mathbf{I} - \mathbf{Y}$ vanishes if and only if the characteristic polynomial factors
as $(X - \sigma)^2 (X + 2\sigma)$ (covering both rank-one $\sigma \ne 0$ and spherical
$\sigma = 0$ cases). -/
theorem adjugate_smul_one_sub_eq_zero_iff {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) (σ : ℝ) :
    (σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).adjugate = 0 ↔
      Y.charpoly = (X - C σ) ^ 2 * (X + C (2 * σ)) := by
  constructor
  · intro hadj
    rw [adjugate_smul_one_sub_traceless htr σ] at hadj
    have htr_adj := congrArg Matrix.trace hadj
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, htr, mul_zero, add_zero, trace_adjugate_traceless htr,
      Matrix.trace_zero] at htr_adj
    have htr2 : (Y ^ 2).trace = 6 * σ ^ 2 := by linarith
    have hmul : Y * (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ • Y + Y.adjugate) = 0 := by
      rw [hadj, Matrix.mul_zero]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      ← sq, Matrix.mul_adjugate] at hmul
    have htr_mul := congrArg Matrix.trace hmul
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, htr, mul_zero, zero_add, htr2, Matrix.trace_zero] at htr_mul
    have hdet : Y.det = -2 * σ ^ 3 := by linarith
    rw [charpoly_traceless_fin_three htr, htr2, hdet]
    rw [show -(1 / 2 : ℝ) * (6 * σ ^ 2) = -3 * σ ^ 2 by ring]
    simp only [map_neg, map_mul, map_pow, map_ofNat]
    ring
  · intro hchar
    obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diag_acousticAxis hY hchar
    have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
    have hZ : σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y =
        Q * Matrix.diagonal ![0, 0, 3 * σ] * Qᵀ := by
      have h1 : σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
          Q * Matrix.diagonal ![σ, σ, σ] * Qᵀ := by
        have hd : Matrix.diagonal ![σ, σ, σ] = σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQt]
      rw [h1, hdiag, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      fin_cases i <;> fin_cases j <;> simp; ring
    rw [Matrix.adjugate_eq_zero_iff, Fintype.card_fin, hZ, rank_conj_orthogonal _ hQ]
    classical
    rw [Matrix.rank_diagonal]
    have hle : Fintype.card {i : Fin 3 // (![(0 : ℝ), 0, 3 * σ] i) ≠ 0} ≤ 1 := by
      have hsub : {i : Fin 3 // (![(0 : ℝ), 0, 3 * σ] i) ≠ 0} → Unit := fun _ ↦ ()
      have hinj : Function.Injective hsub := by
        rintro ⟨i, hi⟩ ⟨j, hj⟩ _
        ext
        fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
      simpa using Fintype.card_le_of_injective hsub hinj
    omega

/-- Rank-one characterization of a non-spherical acoustic axis: for a symmetric traceless
$3 \times 3$ matrix $\mathbf{Y}$ and scalar $\sigma$, $\mathrm{rank}(\sigma \mathbf{I} -
\mathbf{Y}) = 1$ if and only if $\sigma \ne 0$ and $\mathbf{Y}$ has characteristic polynomial
$(X - \sigma)^2 (X + 2\sigma)$. -/
theorem rank_smul_one_sub_eq_one_iff {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) (σ : ℝ) :
    (σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).rank = 1 ↔
      σ ≠ 0 ∧ Y.charpoly = (X - C σ) ^ 2 * (X + C (2 * σ)) := by
  constructor
  · intro hrank
    have hadj : (σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).adjugate = 0 := by
      rw [Matrix.adjugate_eq_zero_iff, Fintype.card_fin, hrank]
    have hchar := (adjugate_smul_one_sub_eq_zero_iff hY htr σ).mp hadj
    refine ⟨?_, hchar⟩
    intro hσ
    subst hσ
    obtain ⟨htr2, _, _⟩ := traceless_invariants_of_charpoly htr hchar
    norm_num at htr2
    have hY0 : Y = 0 := (trace_sq_eq_zero_iff hY).mp htr2
    rw [hY0] at hrank
    simp at hrank
  · rintro ⟨hσ, hchar⟩
    obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diag_acousticAxis hY hchar
    have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
    have hZ : σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y =
        Q * Matrix.diagonal ![0, 0, 3 * σ] * Qᵀ := by
      have h1 : σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
          Q * Matrix.diagonal ![σ, σ, σ] * Qᵀ := by
        have hd : Matrix.diagonal ![σ, σ, σ] = σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQt]
      rw [h1, hdiag, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      fin_cases i <;> fin_cases j <;> simp; ring
    rw [hZ, rank_conj_orthogonal _ hQ]
    classical
    rw [Matrix.rank_diagonal]
    have h3σ : (3 : ℝ) * σ ≠ 0 := mul_ne_zero (by norm_num) hσ
    have heq : Fintype.card {i : Fin 3 // (![(0 : ℝ), 0, 3 * σ] i) ≠ 0} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨2, by simp [h3σ]⟩, ?_⟩
      rintro ⟨i, hi⟩
      ext
      fin_cases i <;> simp at hi ⊢
    exact heq

/-- Adjoint matrix condition for an acoustic axis: a symmetric traceless $3 \times 3$ matrix
$\mathbf{Y}$ represents an acoustic axis if and only if there exists $\sigma \in \mathbb{R}$ such
that $\sigma^2 \mathbf{I} + \sigma \mathbf{Y} + \mathrm{adj}\,\mathbf{Y} = 0$. -/
theorem isAcousticAxis_iff_adjoint {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) :
    IsAcousticAxis Y ↔
      ∃ σ : ℝ, σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ • Y + Y.adjugate = 0 := by
  rw [isAcousticAxis_traceless_iff htr]
  refine exists_congr fun σ ↦ ?_
  rw [← adjugate_smul_one_sub_traceless htr σ, adjugate_smul_one_sub_eq_zero_iff hY htr σ]

/-- Decomposition of the adjoint acoustic-axis condition into its trace scalar part
$6\sigma^2 = \mathrm{tr}(\mathbf{Y}^2)$ and traceless matrix part
$6\sigma\mathbf{Y} = -6\,\mathrm{adj}\,\mathbf{Y} - (\mathrm{tr}\,\mathbf{Y}^2)\mathbf{I}$. -/
theorem adjoint_cond_iff_trace_split {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) (σ : ℝ) :
    σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ • Y + Y.adjugate = 0 ↔
      6 * σ ^ 2 = (Y ^ 2).trace ∧
        (6 * σ) • Y = -6 • Y.adjugate - (Y ^ 2).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · intro h
    have htr_h := congrArg Matrix.trace h
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, htr, mul_zero, add_zero, trace_adjugate_traceless htr,
      Matrix.trace_zero] at htr_h
    have h6 : 6 * σ ^ 2 = (Y ^ 2).trace := by linarith
    refine ⟨h6, ?_⟩
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linear_combination 6 * hij - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * h6
  · rintro ⟨h6, hmat⟩
    ext i j
    have hij := congrFun (congrFun hmat i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linear_combination (1 / 6 : ℝ) * hij + (1 / 6 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * h6

/-- Orthogonal conjugation commutes with the adjugate of a $3 \times 3$ matrix. -/
theorem adjugate_conj_orthogonal (A : Matrix (Fin 3) (Fin 3) ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (Q * A * Qᵀ).adjugate = Q * A.adjugate * Qᵀ := by
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  have hdet2 : Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hQQt
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    simpa [sq] using h1
  have hadjQ : Q.adjugate = Q.det • Qᵀ := by
    calc
      Q.adjugate = (Qᵀ * Q) * Q.adjugate := by rw [hQtQ, Matrix.one_mul]
      _ = Qᵀ * (Q * Q.adjugate) := by rw [Matrix.mul_assoc]
      _ = Qᵀ * (Q.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [Matrix.mul_adjugate]
      _ = Q.det • Qᵀ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hadjQt : Qᵀ.adjugate = Q.det • Q := by
    rw [← Matrix.adjugate_transpose, hadjQ, Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadjQ, hadjQt,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← sq, hdet2, one_smul,
    Matrix.mul_assoc]

/-- Orthogonal covariance of the adjoint acoustic-axis equation. -/
theorem adjoint_cond_conj_orthogonal (Y : Matrix (Fin 3) (Fin 3) ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (σ : ℝ) :
    σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ • (Q * Y * Qᵀ) + (Q * Y * Qᵀ).adjugate =
      Q * (σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ • Y + Y.adjugate) * Qᵀ := by
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  rw [adjugate_conj_orthogonal Y hQ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hQQt]

/-! ### 5. Khatkevich Conditions -/

/-- The first Khatkevich acoustic-axis polynomial
$R_1(A) = (A_{11} - A_{22}) A_{13} A_{23} - A_{12}(A_{13}^2 - A_{23}^2)$. -/
def khatkevichR1 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 - A 1 1) * A 0 2 * A 1 2 - A 0 1 * (A 0 2 ^ 2 - A 1 2 ^ 2)

theorem khatkevichR1_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    khatkevichR1 A = (A 0 0 - A 1 1) * A 0 2 * A 1 2 - A 0 1 * (A 0 2 ^ 2 - A 1 2 ^ 2) := rfl

/-- The second Khatkevich acoustic-axis polynomial
$R_2(A) = (A_{11} - A_{33}) A_{12} A_{23} - A_{13}(A_{12}^2 - A_{23}^2)$. -/
def khatkevichR2 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 - A 2 2) * A 0 1 * A 1 2 - A 0 2 * (A 0 1 ^ 2 - A 1 2 ^ 2)

theorem khatkevichR2_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    khatkevichR2 A = (A 0 0 - A 2 2) * A 0 1 * A 1 2 - A 0 2 * (A 0 1 ^ 2 - A 1 2 ^ 2) := rfl

/-- Shift invariance of $R_1$ between the full and reduced Christoffel tensors. -/
theorem khatkevichR1_reducedChristoffel (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    khatkevichR1 (reducedChristoffel Γ) = khatkevichR1 Γ := by
  simp only [khatkevichR1_def, reducedChristoffel_diag_sub,
    reducedChristoffel_offDiag Γ (by decide : (0 : Fin 3) ≠ 1),
    reducedChristoffel_offDiag Γ (by decide : (0 : Fin 3) ≠ 2),
    reducedChristoffel_offDiag Γ (by decide : (1 : Fin 3) ≠ 2)]

/-- Shift invariance of $R_2$ between the full and reduced Christoffel tensors. -/
theorem khatkevichR2_reducedChristoffel (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    khatkevichR2 (reducedChristoffel Γ) = khatkevichR2 Γ := by
  simp only [khatkevichR2_def, reducedChristoffel_diag_sub,
    reducedChristoffel_offDiag Γ (by decide : (0 : Fin 3) ≠ 1),
    reducedChristoffel_offDiag Γ (by decide : (0 : Fin 3) ≠ 2),
    reducedChristoffel_offDiag Γ (by decide : (1 : Fin 3) ≠ 2)]

/-- Off-diagonal components of the adjoint acoustic-axis equation for a symmetric $3 \times 3$
matrix. -/
theorem adjoint_offDiag_iff {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm) (σ : ℝ) :
    (Y.adjugate 0 1 = -σ * Y 0 1 ∧ Y.adjugate 0 2 = -σ * Y 0 2 ∧
        Y.adjugate 1 2 = -σ * Y 1 2) ↔
      (Y 0 0 * Y 1 2 - Y 0 1 * Y 0 2 = σ * Y 1 2 ∧
        Y 1 1 * Y 0 2 - Y 0 1 * Y 1 2 = σ * Y 0 2 ∧
        Y 2 2 * Y 0 1 - Y 1 2 * Y 0 2 = σ * Y 0 1) := by
  have h10 : Y 1 0 = Y 0 1 := congrFun (congrFun hY.eq 0) 1
  have h20 : Y 2 0 = Y 0 2 := congrFun (congrFun hY.eq 0) 2
  have h21 : Y 2 1 = Y 1 2 := congrFun (congrFun hY.eq 1) 2
  simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply, Pi.single_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_mul, h10, h20, h21]
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith⟩

/-- Necessity of the Khatkevich conditions along any acoustic axis of a symmetric $3 \times 3$
matrix. -/
theorem khatkevich_of_isAcousticAxis {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ.IsSymm)
    (hax : IsAcousticAxis Γ) :
    khatkevichR1 Γ = 0 ∧ khatkevichR2 Γ = 0 := by
  rw [← khatkevichR1_reducedChristoffel, ← khatkevichR2_reducedChristoffel]
  set Y := reducedChristoffel Γ
  have hY : Y.IsSymm := isSymm_reducedChristoffel hΓ
  have htr : Y.trace = 0 := trace_reducedChristoffel Γ
  obtain ⟨σ, hadj⟩ := (isAcousticAxis_iff_adjoint hY htr).mp (isAcousticAxis_iff_reduced.mp hax)
  have hoff : Y.adjugate 0 1 = -σ * Y 0 1 ∧ Y.adjugate 0 2 = -σ * Y 0 2 ∧
      Y.adjugate 1 2 = -σ * Y 1 2 := by
    have h01 := congrFun (congrFun hadj 0) 1
    have h02 := congrFun (congrFun hadj 0) 2
    have h12 := congrFun (congrFun hadj 1) 2
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      smul_eq_mul, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add] at h01 h02 h12
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hk1, hk2, hk3⟩ := (adjoint_offDiag_iff hY σ).mp hoff
  rw [khatkevichR1_def, khatkevichR2_def]
  exact ⟨by linear_combination Y 0 2 * hk1 - Y 1 2 * hk2,
    by linear_combination Y 0 1 * hk1 - Y 1 2 * hk3⟩

/-- Sufficiency and necessity of the Khatkevich conditions in the non-exceptional case
$Y_{12} Y_{13} Y_{23} \ne 0$. -/
theorem isAcousticAxis_iff_khatkevich {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) (hne : Y 0 1 * Y 0 2 * Y 1 2 ≠ 0) :
    IsAcousticAxis Y ↔ khatkevichR1 Y = 0 ∧ khatkevichR2 Y = 0 := by
  constructor
  · exact khatkevich_of_isAcousticAxis hY
  · rintro ⟨hR1, hR2⟩
    have h01 : Y 0 1 ≠ 0 := fun h ↦ hne (by simp [h])
    have h02 : Y 0 2 ≠ 0 := fun h ↦ hne (by simp [h])
    have h12 : Y 1 2 ≠ 0 := fun h ↦ hne (by simp [h])
    rw [khatkevichR1_def] at hR1
    rw [khatkevichR2_def] at hR2
    rw [isAcousticAxis_iff_adjoint hY htr]
    let σ : ℝ := Y 0 0 - Y 0 1 * Y 0 2 / Y 1 2
    refine ⟨σ, ?_⟩
    rw [← adjugate_smul_one_sub_traceless htr σ, adjugate_smul_one_sub_eq_zero_iff_entries hY σ]
    have hσ0 : σ - Y 0 0 = -(Y 0 1 * Y 0 2 / Y 1 2) := by
      simp only [σ]; ring
    have hσ1 : σ - Y 1 1 = -(Y 0 1 * Y 1 2 / Y 0 2) := by
      simp only [σ]
      field_simp [h02, h12]
      linear_combination hR1
    have hσ2 : σ - Y 2 2 = -(Y 0 2 * Y 1 2 / Y 0 1) := by
      simp only [σ]
      field_simp [h01, h12]
      linear_combination hR2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hσ1, hσ2]; field_simp [h01, h02]; ring
    · rw [hσ0, hσ2]; field_simp [h01, h12]; ring
    · rw [hσ0, hσ1]; field_simp [h02, h12]; ring
    · rw [hσ2]; field_simp [h01]; ring
    · rw [hσ1]; field_simp [h02]; ring
    · rw [hσ0]; field_simp [h12]; ring

/-- When off-diagonal entries vanish, the Khatkevich conditions hold identically without implying
the presence of an acoustic axis. -/
theorem exists_khatkevich_zero_not_isAcousticAxis :
    ∃ Y : Matrix (Fin 3) (Fin 3) ℝ,
      Y.IsSymm ∧ Y.trace = 0 ∧ khatkevichR1 Y = 0 ∧ khatkevichR2 Y = 0 ∧ ¬ IsAcousticAxis Y := by
  refine ⟨Matrix.diagonal ![1, 2, -3], Matrix.isSymm_diagonal _, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Fin.sum_univ_three]; norm_num
  · simp [khatkevichR1_def]
  · simp [khatkevichR2_def]
  · intro hax
    have htr : (Matrix.diagonal (![1, 2, -3] : Fin 3 → ℝ)).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_three]; norm_num
    have hdisc := (isAcousticAxis_iff_discriminant (Matrix.isSymm_diagonal _) htr).mp hax
    simp only [Matrix.det_diagonal, Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero,
      zero_add] at hdisc
    norm_num at hdisc

/-! ### 6. Alshits–Lothe Conditions -/

/-- Third Alshits–Lothe acoustic-axis polynomial
$R_3(A) = (A_{22} - A_{33}) A_{12} A_{13} - A_{23}(A_{12}^2 - A_{13}^2)$. -/
def alshitsLotheR3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 1 1 - A 2 2) * A 0 1 * A 0 2 - A 1 2 * (A 0 1 ^ 2 - A 0 2 ^ 2)

theorem alshitsLotheR3_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    alshitsLotheR3 A = (A 1 1 - A 2 2) * A 0 1 * A 0 2 - A 1 2 * (A 0 1 ^ 2 - A 0 2 ^ 2) := rfl

/-- Fourth Alshits–Lothe acoustic-axis polynomial
$R_4(A) = (A_{11} - A_{22})(A_{11} - A_{33}) A_{23} - (A_{11} - A_{33}) A_{12} A_{13} +
A_{23}(A_{12}^2 - A_{23}^2)$. -/
def alshitsLotheR4 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 - A 1 1) * (A 0 0 - A 2 2) * A 1 2 - (A 0 0 - A 2 2) * A 0 1 * A 0 2 +
    A 1 2 * (A 0 1 ^ 2 - A 1 2 ^ 2)

theorem alshitsLotheR4_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    alshitsLotheR4 A =
      (A 0 0 - A 1 1) * (A 0 0 - A 2 2) * A 1 2 - (A 0 0 - A 2 2) * A 0 1 * A 0 2 +
        A 1 2 * (A 0 1 ^ 2 - A 1 2 ^ 2) := rfl

/-- Fifth Alshits–Lothe acoustic-axis polynomial
$R_5(A) = (A_{22} - A_{11})(A_{22} - A_{33}) A_{13} - (A_{22} - A_{33}) A_{12} A_{23} +
A_{13}(A_{12}^2 - A_{13}^2)$. -/
def alshitsLotheR5 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 1 1 - A 0 0) * (A 1 1 - A 2 2) * A 0 2 - (A 1 1 - A 2 2) * A 0 1 * A 1 2 +
    A 0 2 * (A 0 1 ^ 2 - A 0 2 ^ 2)

theorem alshitsLotheR5_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    alshitsLotheR5 A =
      (A 1 1 - A 0 0) * (A 1 1 - A 2 2) * A 0 2 - (A 1 1 - A 2 2) * A 0 1 * A 1 2 +
        A 0 2 * (A 0 1 ^ 2 - A 0 2 ^ 2) := rfl

/-- Sixth Alshits–Lothe acoustic-axis polynomial
$R_6(A) = (A_{33} - A_{11})(A_{33} - A_{22}) A_{12} - (A_{33} - A_{22}) A_{13} A_{23} +
A_{12}(A_{13}^2 - A_{12}^2)$. -/
def alshitsLotheR6 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 2 2 - A 0 0) * (A 2 2 - A 1 1) * A 0 1 - (A 2 2 - A 1 1) * A 0 2 * A 1 2 +
    A 0 1 * (A 0 2 ^ 2 - A 0 1 ^ 2)

theorem alshitsLotheR6_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    alshitsLotheR6 A =
      (A 2 2 - A 0 0) * (A 2 2 - A 1 1) * A 0 1 - (A 2 2 - A 1 1) * A 0 2 * A 1 2 +
        A 0 1 * (A 0 2 ^ 2 - A 0 1 ^ 2) := rfl

/-- Seventh Alshits–Lothe acoustic-axis polynomial
$R_7(A) = (A_{11} - A_{22})(A_{22} - A_{33})(A_{11} - A_{33}) +
(A_{22} - A_{33})(A_{13}^2 - A_{23}^2) + (A_{11} - A_{22})(A_{13}^2 - A_{12}^2)$. -/
def alshitsLotheR7 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 - A 1 1) * (A 1 1 - A 2 2) * (A 0 0 - A 2 2) +
    (A 1 1 - A 2 2) * (A 0 2 ^ 2 - A 1 2 ^ 2) +
    (A 0 0 - A 1 1) * (A 0 2 ^ 2 - A 0 1 ^ 2)

theorem alshitsLotheR7_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    alshitsLotheR7 A =
      (A 0 0 - A 1 1) * (A 1 1 - A 2 2) * (A 0 0 - A 2 2) +
        (A 1 1 - A 2 2) * (A 0 2 ^ 2 - A 1 2 ^ 2) +
        (A 0 0 - A 1 1) * (A 0 2 ^ 2 - A 0 1 ^ 2) := rfl

/-- The full seven-equation Alshits–Lothe system $R_1 = R_2 = R_3 = R_4 = R_5 = R_6 = R_7 = 0$. -/
def SatisfiesAlshitsLothe (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  khatkevichR1 A = 0 ∧ khatkevichR2 A = 0 ∧ alshitsLotheR3 A = 0 ∧ alshitsLotheR4 A = 0 ∧
    alshitsLotheR5 A = 0 ∧ alshitsLotheR6 A = 0 ∧ alshitsLotheR7 A = 0

theorem satisfiesAlshitsLothe_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesAlshitsLothe A =
      (khatkevichR1 A = 0 ∧ khatkevichR2 A = 0 ∧ alshitsLotheR3 A = 0 ∧ alshitsLotheR4 A = 0 ∧
        alshitsLotheR5 A = 0 ∧ alshitsLotheR6 A = 0 ∧ alshitsLotheR7 A = 0) := rfl

@[simp]
theorem satisfiesAlshitsLothe_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    SatisfiesAlshitsLothe A ↔
      khatkevichR1 A = 0 ∧ khatkevichR2 A = 0 ∧ alshitsLotheR3 A = 0 ∧ alshitsLotheR4 A = 0 ∧
        alshitsLotheR5 A = 0 ∧ alshitsLotheR6 A = 0 ∧ alshitsLotheR7 A = 0 := Iff.rfl

/-- Shift invariance of the full Alshits–Lothe system between $\Gamma$ and $\mathbf{Y}$. -/
theorem satisfiesAlshitsLothe_reducedChristoffel (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesAlshitsLothe (reducedChristoffel Γ) ↔ SatisfiesAlshitsLothe Γ := by
  simp only [satisfiesAlshitsLothe_iff, khatkevichR1_reducedChristoffel,
    khatkevichR2_reducedChristoffel, alshitsLotheR3_def, alshitsLotheR4_def, alshitsLotheR5_def,
    alshitsLotheR6_def, alshitsLotheR7_def, reducedChristoffel_diag_sub,
    reducedChristoffel_offDiag Γ (by decide : (0 : Fin 3) ≠ 1),
    reducedChristoffel_offDiag Γ (by decide : (0 : Fin 3) ≠ 2),
    reducedChristoffel_offDiag Γ (by decide : (1 : Fin 3) ≠ 2)]

/-- Diagonal-difference equations deduced from the adjoint acoustic-axis equation for a symmetric
$3 \times 3$ matrix. -/
theorem adjoint_diag_sub_of_adjoint {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm) {σ : ℝ}
    (hadj : σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ • Y + Y.adjugate = 0) :
    σ * (Y 0 0 - Y 1 1) = (Y 0 0 - Y 1 1) * Y 2 2 + Y 1 2 ^ 2 - Y 0 2 ^ 2 ∧
      σ * (Y 1 1 - Y 2 2) = (Y 1 1 - Y 2 2) * Y 0 0 + Y 0 2 ^ 2 - Y 0 1 ^ 2 ∧
      σ * (Y 2 2 - Y 0 0) = (Y 2 2 - Y 0 0) * Y 1 1 + Y 0 1 ^ 2 - Y 1 2 ^ 2 := by
  have h10 : Y 1 0 = Y 0 1 := congrFun (congrFun hY.eq 0) 1
  have h20 : Y 2 0 = Y 0 2 := congrFun (congrFun hY.eq 0) 2
  have h21 : Y 2 1 = Y 1 2 := congrFun (congrFun hY.eq 1) 2
  have h00 := congrFun (congrFun hadj 0) 0
  have h11 := congrFun (congrFun hadj 1) 1
  have h22 := congrFun (congrFun hadj 2) 2
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
    Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply, Pi.single_apply,
    smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, one_mul, zero_mul,
    h10, h20, h21] at h00 h11 h22
  exact ⟨by linear_combination h00 - h11, by linear_combination h11 - h22,
    by linear_combination h22 - h00⟩

/-- Exceptional-case reduction of the Alshits–Lothe polynomials when $Y_{13} = Y_{23} = 0$:
$R_1 = R_2 = R_3 = R_4 = R_5 = 0$ identically, while $R_6$ and $R_7$ factor explicitly. -/
theorem alshitsLothe_exceptional_of_offDiag_zero {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (h02 : Y 0 2 = 0) (h12 : Y 1 2 = 0) :
    khatkevichR1 Y = 0 ∧ khatkevichR2 Y = 0 ∧ alshitsLotheR3 Y = 0 ∧
      alshitsLotheR4 Y = 0 ∧ alshitsLotheR5 Y = 0 ∧
      alshitsLotheR6 Y = ((Y 2 2 - Y 0 0) * (Y 2 2 - Y 1 1) - Y 0 1 ^ 2) * Y 0 1 ∧
      alshitsLotheR7 Y = (Y 0 0 - Y 1 1) * ((Y 1 1 - Y 2 2) * (Y 0 0 - Y 2 2) - Y 0 1 ^ 2) := by
  simp only [khatkevichR1_def, khatkevichR2_def, alshitsLotheR3_def, alshitsLotheR4_def,
    alshitsLotheR5_def, alshitsLotheR6_def, alshitsLotheR7_def, h02, h12]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Full equivalence between the acoustic-axis condition and the seven-equation Alshits–Lothe system
for any real symmetric $3 \times 3$ matrix (including all exceptional cases). -/
theorem isAcousticAxis_iff_alshitsLothe {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ.IsSymm) :
    IsAcousticAxis Γ ↔ SatisfiesAlshitsLothe Γ := by
  rw [isAcousticAxis_iff_reduced, ← satisfiesAlshitsLothe_reducedChristoffel]
  set Y := reducedChristoffel Γ
  have hY : Y.IsSymm := isSymm_reducedChristoffel hΓ
  have htr : Y.trace = 0 := trace_reducedChristoffel Γ
  constructor
  · intro hax
    obtain ⟨σ, hadj⟩ := (isAcousticAxis_iff_adjoint hY htr).mp hax
    have hoff : Y.adjugate 0 1 = -σ * Y 0 1 ∧ Y.adjugate 0 2 = -σ * Y 0 2 ∧
        Y.adjugate 1 2 = -σ * Y 1 2 := by
      have h01 := congrFun (congrFun hadj 0) 1
      have h02 := congrFun (congrFun hadj 0) 2
      have h12 := congrFun (congrFun hadj 1) 2
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add] at h01 h02 h12
      exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨hk1, hk2, hk3⟩ := (adjoint_offDiag_iff hY σ).mp hoff
    obtain ⟨hd12, hd23, hd31⟩ := adjoint_diag_sub_of_adjoint hY hadj
    rw [satisfiesAlshitsLothe_iff, khatkevichR1_def, khatkevichR2_def, alshitsLotheR3_def,
      alshitsLotheR4_def, alshitsLotheR5_def, alshitsLotheR6_def, alshitsLotheR7_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination Y 0 2 * hk1 - Y 1 2 * hk2
    · linear_combination Y 0 1 * hk1 - Y 1 2 * hk3
    · linear_combination Y 0 1 * hk2 - Y 0 2 * hk3
    · linear_combination (Y 0 0 - Y 2 2) * hk1 - Y 1 2 * hd31
    · linear_combination (Y 1 1 - Y 2 2) * hk2 + Y 0 2 * hd23
    · linear_combination (Y 2 2 - Y 1 1) * hk3 - Y 0 1 * hd23
    · linear_combination (Y 1 1 - Y 2 2) * hd12 - (Y 0 0 - Y 1 1) * hd23
  · rintro ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩
    by_cases h01 : Y 0 1 = 0 <;> by_cases h02 : Y 0 2 = 0 <;> by_cases h12 : Y 1 2 = 0
    · rw [alshitsLotheR7_def, h01, h02, h12] at hR7
      have hfac : (Y 0 0 - Y 1 1) * (Y 1 1 - Y 2 2) * (Y 0 0 - Y 2 2) = 0 := by
        linear_combination hR7
      simp only [mul_eq_zero, sub_eq_zero] at hfac
      rw [isAcousticAxis_iff_adjoint hY htr]
      rcases hfac with (h01' | h12') | h02'
      · refine ⟨Y 0 0, ?_⟩
        rw [← adjugate_smul_one_sub_traceless htr _,
          adjugate_smul_one_sub_eq_zero_iff_entries hY _]
        simp [h01, h02, h12, h01']
      · refine ⟨Y 1 1, ?_⟩
        rw [← adjugate_smul_one_sub_traceless htr _,
          adjugate_smul_one_sub_eq_zero_iff_entries hY _]
        simp [h01, h02, h12, h12']
      · refine ⟨Y 0 0, ?_⟩
        rw [← adjugate_smul_one_sub_traceless htr _,
          adjugate_smul_one_sub_eq_zero_iff_entries hY _]
        simp [h01, h02, h12, h02']
    · rw [alshitsLotheR4_def, h01, h02] at hR4
      have hfac : ((Y 0 0 - Y 1 1) * (Y 0 0 - Y 2 2) - Y 1 2 ^ 2) * Y 1 2 = 0 := by
        linear_combination hR4
      have hquad : (Y 0 0 - Y 1 1) * (Y 0 0 - Y 2 2) - Y 1 2 ^ 2 = 0 :=
        (mul_eq_zero.mp hfac).resolve_right h12
      rw [isAcousticAxis_iff_adjoint hY htr]
      refine ⟨Y 0 0, ?_⟩
      rw [← adjugate_smul_one_sub_traceless htr _, adjugate_smul_one_sub_eq_zero_iff_entries hY _]
      simp [h01, h02, hquad]
    · rw [alshitsLotheR5_def, h01, h12] at hR5
      have hfac : ((Y 1 1 - Y 0 0) * (Y 1 1 - Y 2 2) - Y 0 2 ^ 2) * Y 0 2 = 0 := by
        linear_combination hR5
      have hquad : (Y 1 1 - Y 0 0) * (Y 1 1 - Y 2 2) - Y 0 2 ^ 2 = 0 :=
        (mul_eq_zero.mp hfac).resolve_right h02
      rw [isAcousticAxis_iff_adjoint hY htr]
      refine ⟨Y 1 1, ?_⟩
      rw [← adjugate_smul_one_sub_traceless htr _, adjugate_smul_one_sub_eq_zero_iff_entries hY _]
      simp [h01, h12, hquad]
    · rw [khatkevichR2_def, h01] at hR2
      have hzero : Y 0 2 * Y 1 2 ^ 2 = 0 := by linear_combination hR2
      exact absurd hzero (mul_ne_zero h02 (pow_ne_zero 2 h12))
    · rw [alshitsLotheR6_def, h02, h12] at hR6
      have hfac : ((Y 2 2 - Y 0 0) * (Y 2 2 - Y 1 1) - Y 0 1 ^ 2) * Y 0 1 = 0 := by
        linear_combination hR6
      have hquad : (Y 2 2 - Y 0 0) * (Y 2 2 - Y 1 1) - Y 0 1 ^ 2 = 0 :=
        (mul_eq_zero.mp hfac).resolve_right h01
      rw [isAcousticAxis_iff_adjoint hY htr]
      refine ⟨Y 2 2, ?_⟩
      rw [← adjugate_smul_one_sub_traceless htr _, adjugate_smul_one_sub_eq_zero_iff_entries hY _]
      simp [h02, h12, hquad]
    · rw [khatkevichR1_def, h02] at hR1
      have hzero : Y 0 1 * Y 1 2 ^ 2 = 0 := by linear_combination hR1
      exact absurd hzero (mul_ne_zero h01 (pow_ne_zero 2 h12))
    · rw [khatkevichR1_def, h12] at hR1
      have hzero : Y 0 1 * Y 0 2 ^ 2 = 0 := by linear_combination -hR1
      exact absurd hzero (mul_ne_zero h01 (pow_ne_zero 2 h02))
    · exact (isAcousticAxis_iff_khatkevich hY htr (mul_ne_zero (mul_ne_zero h01 h02) h12)).mpr
        ⟨hR1, hR2⟩

/-- Invariance of the Alshits–Lothe system under orthogonal coordinate transformations for
symmetric $3 \times 3$ matrices. -/
theorem satisfiesAlshitsLothe_conj_orthogonal {A Q : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    SatisfiesAlshitsLothe (Q * A * Qᵀ) ↔ SatisfiesAlshitsLothe A := by
  have hsymm : (Q * A * Qᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA.eq, Matrix.mul_assoc]
  rw [← isAcousticAxis_iff_alshitsLothe hsymm, isAcousticAxis_conj_orthogonal hQ,
    isAcousticAxis_iff_alshitsLothe hA]

end Papers.arxiv_2407_06717
