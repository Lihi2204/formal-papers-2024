module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Steen Hørsholt, John Bagterp
   Jørgensen, "Numerical Discretization Methods for the Discounted Linear Quadratic Control
   Problem", arXiv:2407.18769v1, https://arxiv.org/abs/2407.18769. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18769.MatrixDiscount
public import Papers.arxiv_2407_18769.MatrixExponential
public import Papers.arxiv_2407_18769.MimoTimeDelay

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

Compiling, genuine-carrier mathematical counterexamples for each mathematical discrepancy in
Zhanhao Zhang, Steen Hørsholt, and John Bagterp Jørgensen, *Numerical Discretization Methods for
the Discounted Linear Quadratic Control Problem* (`arXiv:2407.18769v1`), proved under all standing
assumptions (`Ts > 0`, `μ > 0`, `μ_i > 0`, symmetric positive semidefinite `Qc = Wzᵀ * Wz`,
nonnegative channel delays `τ ≥ 0`, and genuine continuous-time ODE trajectories) using standard
Lean axioms:
1. Non-commuting diagonal discount (`errata_remark1_noncommuting_counterexample`): when
   `diagDiscountMat μVec` and `Qc = Wzᵀ * Wz` do not commute, both asymmetric and symmetrized
   continuous-time discounted stage-cost integrals vanish while the quadratic form induced by
   `matrixDiscQ` is strictly positive.
2. Historical input block-selector index (`paperLiteralBlockSelect`,
   `dotProduct_paperLiteralBlockSelect_uAug`, `errata_historical_selector_index_counterexample`):
   the literal 1-based block index `p = m` extracts `u(k - m̄ - 1 + m, j)` rather than
   `u(k - m, j)` for `m̄ ≥ 2`, whereas `p = m̄ + 1 - m` (`augInputSelect`) selects `u(k - m, j)`.
3. Second block generator (`tdH2cLiteral`, `tdHcLiteral`,
   `errata_prop2_H2c_literal_counterexample`): placing `B_{2c}` instead of
   `B̄_{2c} = V (B_{2c} - B_{1c})` in `H_{2c}` breaks `E₁ exp(t H_c) E₂ = Γ(t)`.
4. Fractional-delay stage cost (`errata_prop2_fractional_delay_cost_counterexample`):
   for a strictly proper SISO channel with fractional delay `τ = Ts / 2`, the continuous-time
   trajectory satisfies `mimo_discrete_state_step_exact` at sampling endpoints, yet the surrogate
   output `[C_c D_o] Γ(t) [x_0; ũ_0]` vanishes identically while the true continuous-time
   discounted stage-cost integral is strictly positive.
5. Van Loan upper-right block transpose (`errata_matExp_phi2_missing_transpose_counterexample`):
   `Φ_{2,12}(t)` is strictly unequal to the untransposed integral `∫₀ᵗ H_m(s) ds`.

## Main declarations

- `errata_remark1_noncommuting_counterexample`
- `paperLiteralBlockSelect`, `dotProduct_paperLiteralBlockSelect_uAug`,
  `paperLiteralBlockSelect_repaired_eq_augInputSelect`,
  `errata_historical_selector_index_counterexample`
- `tdH2cLiteral`, `tdHcLiteral`, `errata_prop2_H2c_literal_counterexample`
- `errata_prop2_fractional_delay_cost_counterexample`
- `errata_matExp_phi2_missing_transpose_counterexample`

## Source correspondence

- `tex/IntroductionZhaz.tex`:
  - Remark `\label{remark:MatrixDiscountFactor}` (lines 136–152):
    `errata_remark1_noncommuting_counterexample`.
  - Eq. `\label{eq:AandB1andB2}` and selector definition (lines 272, 306, 309, 315):
    `paperLiteralBlockSelect`, `dotProduct_paperLiteralBlockSelect_uAug`,
    `paperLiteralBlockSelect_repaired_eq_augInputSelect`,
    `errata_historical_selector_index_counterexample`.
  - Proposition `\label{prop:DiscretizationoftheLQOCPWithTimeDelays}` proof (lines 371–377, 401):
    `tdH2cLiteral`, `tdHcLiteral`, `errata_prop2_H2c_literal_counterexample`,
    `errata_prop2_fractional_delay_cost_counterexample`.
- `tex/NumericalMethodsZHAZ.tex`:
  - Eq. `\label{eq:matrixExponentials}` (line 252):
    `errata_matExp_phi2_missing_transpose_counterexample`.
-/

public section

open MeasureTheory NormedSpace
open scoped Matrix

namespace Papers.arxiv_2407_18769

private lemma fromBlocks_mulVec_sumElim {m n p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (C : Matrix n p ℝ) (D : Matrix n q ℝ)
    (x : p → ℝ) (y : q → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

private lemma continuous_mat_mul {a b c : Type*} [Fintype b] {F : ℝ → Matrix a b ℝ}
    {G : ℝ → Matrix b c ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun t ↦ F t * G t :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_finsetSum _ fun k _ ↦
    (hF.matrix_elem i k).mul (hG.matrix_elem k j)

private lemma continuous_exp_affine_mat {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun t : ℝ ↦ exp (φ t • K) := by
  open scoped Matrix.Norms.L2Operator in
  exact continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_exp_smul_const K (φ t)).continuousAt.comp hφ.continuousAt

private lemma intervalIntegral_frobenius_apply {a b : Type*} [Fintype a] [Fintype b]
    {f : ℝ → Matrix a b ℝ} (hf : Continuous f) (s t : ℝ) (i : a) (j : b) :
    (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
    ∫ u in s..t, f u) i j = ∫ u in s..t, f u i j := by
  let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
  let ev : Matrix a b ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_id.matrix_elem i j }
  exact (ev.intervalIntegral_comp_comm (hf.intervalIntegrable s t)).symm

private lemma intervalIntegral_dotProduct_frobenius {m : Type*} [Fintype m]
    (a b : ℝ) {K : ℝ → Matrix m m ℝ} (hK : Continuous K) (v : m → ℝ) :
    dotProduct v ((let _ : NormedAddCommGroup (Matrix m m ℝ) := Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix m m ℝ) := Matrix.frobeniusNormedSpace
      ∫ s in a..b, K s) *ᵥ v) = ∫ s in a..b, dotProduct v (K s *ᵥ v) := by
  let _ : NormedAddCommGroup (Matrix m m ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix m m ℝ) := Matrix.frobeniusNormedSpace
  let L : Matrix m m ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ dotProduct v (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
      cont := continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const) }
  exact (L.intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

private lemma zohInputMat_zero_left {n m : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n m ℝ) (h : ℝ) : Dynamics.zohInputMat (0 : Matrix n n ℝ) B h = h • B := by
  open scoped Matrix.Norms.L2Operator in
  rw [Dynamics.zohInputMat_eq_integral_exp_mul]
  simp only [smul_zero, exp_zero, intervalIntegral.integral_const, sub_zero, Matrix.smul_mul,
    Matrix.one_mul]

/-! ### 1. Non-commuting diagonal matrix discount counterexample -/

/-- Genuine-carrier counterexample for the diagonal matrix discount ODE stage-cost formula when
`diagDiscountMat μVec` and `Qc = Wzᵀ * Wz` do not commute: under strictly positive discount rates
`μVec = ![1, 3]`, symmetric positive semidefinite weight `Qc = Wzᵀ * Wz`, sampling period
`Ts = 1 > 0`, and a constant continuous-time trajectory `z(t) = x(t) = ![1, -1]` in `ker Qc`, both
the asymmetric and symmetrized continuous-time discounted stage-cost integrals equal `0`, whereas
the discrete quadratic form generated by `matrixDiscQ` is strictly positive. -/
theorem errata_remark1_noncommuting_counterexample :
    let μVec : Fin 2 → ℝ := ![1, 3]
    let Wz : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let Qc : Matrix (Fin 2) (Fin 2) ℝ := Wzᵀ * Wz
    let Ts : ℝ := 1
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Bc : Matrix (Fin 2) (Fin 1) ℝ := 0
    let Cc : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Dc : Matrix (Fin 2) (Fin 1) ℝ := 0
    let zBar : Fin 2 → ℝ := 0
    let xk : Fin 2 → ℝ := ![1, -1]
    let uk : Fin 1 → ℝ := 0
    let x : ℝ → Fin 2 → ℝ := fun _ ↦ xk
    let z : ℝ → Fin 2 → ℝ := fun _ ↦ xk
    let v : (Fin 2 ⊕ Fin 1) → ℝ := Sum.elim xk uk
    let asymInt : ℝ := ∫ t in (0 : ℝ)..Ts, (1 / 2 : ℝ) *
      dotProduct (z t - zBar) ((exp (-(t • diagDiscountMat μVec)) * Qc) *ᵥ (z t - zBar))
    let symInt : ℝ := ∫ t in (0 : ℝ)..Ts, (1 / 2 : ℝ) * dotProduct (z t - zBar)
      (((1 / 2 : ℝ) • (exp (-(t • diagDiscountMat μVec)) * Qc +
        Qc * exp (-(t • diagDiscountMat μVec)))) *ᵥ (z t - zBar))
    let discQuad : ℝ := (1 / 2 : ℝ) * dotProduct v (matrixDiscQ Ac Bc Cc Dc Qc μVec Ts *ᵥ v)
    (∀ i : Fin 2, 0 < μVec i) ∧ Qc = Wzᵀ * Wz ∧ Qcᵀ = Qc ∧ 0 < Ts ∧ x 0 = xk ∧
      (∀ t : ℝ, HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ uk) t ∧ z t = Cc *ᵥ x t + Dc *ᵥ uk) ∧
      asymInt = 0 ∧ symInt = 0 ∧ 0 < discQuad ∧ asymInt ≠ discQuad ∧ symInt ≠ discQuad := by
  intro μVec Wz Qc Ts Ac Bc Cc Dc zBar xk uk x z v asymInt symInt discQuad
  have hμ_pos : ∀ i : Fin 2, 0 < μVec i := fun i ↦ by fin_cases i <;> norm_num [μVec]
  have hQc_sym : Qcᵀ = Qc := by simp [Qc, Matrix.transpose_mul]
  have hTs_pos : 0 < Ts := by norm_num [Ts]
  have hWz_xk : Wz *ᵥ xk = 0 := by
    ext i; fin_cases i <;> simp [Wz, xk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hQc_xk : Qc *ᵥ xk = 0 := by
    rw [show Qc = Wzᵀ * Wz from rfl, ← Matrix.mulVec_mulVec, hWz_xk, Matrix.mulVec_zero]
  have hode : ∀ t : ℝ, HasDerivAt x (Ac *ᵥ x t + Bc *ᵥ uk) t ∧ z t = Cc *ᵥ x t + Dc *ᵥ uk :=
    fun t ↦ ⟨by simpa [Ac, Bc] using hasDerivAt_const t xk, by simp [z, x, Cc, Dc]⟩
  have hasym : asymInt = 0 := by
    dsimp only [asymInt]
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
    rw [show z t - zBar = xk from sub_zero xk, ← Matrix.mulVec_mulVec, hQc_xk, Matrix.mulVec_zero,
      dotProduct_zero, mul_zero]
  have hsym : symInt = 0 := by
    dsimp only [symInt]
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
    let E := exp (-(t • diagDiscountMat μVec))
    have h1 : (E * Qc) *ᵥ xk = 0 := by rw [← Matrix.mulVec_mulVec, hQc_xk, Matrix.mulVec_zero]
    have h2 : dotProduct xk ((Qc * E) *ᵥ xk) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hQc_sym, hQc_xk, zero_dotProduct]
    rw [show z t - zBar = xk from sub_zero xk, Matrix.smul_mulVec, Matrix.add_mulVec, h1,
      zero_add, dotProduct_smul, h2, smul_zero, mul_zero]
  have hHq_eval : ∀ s : ℝ, matrixDiscHq Ac Bc Cc Dc μVec s *ᵥ v =
      ![Real.exp (-(1 / 2 : ℝ) * s), -Real.exp (-(3 / 2 : ℝ) * s)] := fun s ↦ by
    have hGamma : noDelayGamma Ac Bc s = 1 := by
      open scoped Matrix.Norms.L2Operator in
      have hHc : noDelayHc Ac Bc = 0 := by ext (i | i) (j | j) <;> simp [noDelayHc_def, Ac, Bc]
      rw [noDelayGamma_def, hHc, smul_zero, exp_zero]
    have hexp_diag : exp ((-(1 / 2 : ℝ) * s) • diagDiscountMat μVec) =
        Matrix.diagonal (fun i : Fin 2 ↦ Real.exp ((-(1 / 2 : ℝ) * s) * μVec i)) := by
      open scoped Matrix.Norms.L2Operator in
      rw [diagDiscountMat_def, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
      ext i j; simp [Matrix.diagonal_apply, Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [matrixDiscHq_def, hGamma, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      Matrix.fromCols_mulVec_sumElim, show Cc = 1 from rfl, show Dc = 0 from rfl,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, hexp_diag]
    ext i; fin_cases i
    · simp [Matrix.mulVec_diagonal, μVec, xk]
    · simp [Matrix.mulVec_diagonal, μVec, xk]; ring_nf
  have hWz_Hq : ∀ s : ℝ, dotProduct v (((matrixDiscHq Ac Bc Cc Dc μVec s)ᵀ * Qc *
      matrixDiscHq Ac Bc Cc Dc μVec s) *ᵥ v) =
      (Real.exp (-(1 / 2 : ℝ) * s) - Real.exp (-(3 / 2 : ℝ) * s)) ^ 2 := fun s ↦ by
    let w := matrixDiscHq Ac Bc Cc Dc μVec s *ᵥ v
    have hdot : dotProduct v (((matrixDiscHq Ac Bc Cc Dc μVec s)ᵀ * Qc *
        matrixDiscHq Ac Bc Cc Dc μVec s) *ᵥ v) = dotProduct (Wz *ᵥ w) (Wz *ᵥ w) := by
      simp only [w, Qc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hdot, show w = _ from hHq_eval s]
    simp only [Wz, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hHq_cont : Continuous (matrixDiscHq Ac Bc Cc Dc μVec) := by
    rw [show matrixDiscHq Ac Bc Cc Dc μVec = fun s : ℝ ↦
      exp ((-(1 / 2 : ℝ) * s) • diagDiscountMat μVec) * Matrix.fromCols Cc Dc *
        exp (s • noDelayHc Ac Bc) from funext fun s ↦ by rw [matrixDiscHq_def, noDelayGamma_def]]
    exact continuous_mat_mul (continuous_mat_mul
      (continuous_exp_affine_mat (diagDiscountMat μVec) (continuous_const.mul continuous_id))
      continuous_const) (continuous_exp_affine_mat (noDelayHc Ac Bc) continuous_id)
  have hK_cont : Continuous fun s : ℝ ↦
      (matrixDiscHq Ac Bc Cc Dc μVec s)ᵀ * Qc * matrixDiscHq Ac Bc Cc Dc μVec s :=
    continuous_mat_mul (continuous_mat_mul
      (continuous_pi fun i ↦ continuous_pi fun j ↦ hHq_cont.matrix_elem j i) continuous_const)
      hHq_cont
  have hdisc_pos : 0 < discQuad := by
    dsimp only [discQuad]
    rw [matrixDiscQ_def, intervalIntegral_dotProduct_frobenius 0 Ts hK_cont v]
    simp_rw [hWz_Hq]
    exact mul_pos (by norm_num) (intervalIntegral.integral_pos hTs_pos
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨1, ⟨by norm_num, by norm_num [Ts]⟩,
        sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))⟩)
  exact ⟨hμ_pos, rfl, hQc_sym, hTs_pos, rfl, hode, hasym, hsym, hdisc_pos,
    hasym ▸ hdisc_pos.ne, hsym ▸ hdisc_pos.ne⟩

/-! ### 2. Historical input block-selector index counterexample -/

/-- Literal 1-based block-row selector `e_j E_{m̄ + 1}^p` (`1 ≤ p ≤ m̄ + 1`) acting on the
augmented input vector `ũ_k = [u_{k - m̄}; ...; u_{k - 1}; u_k]` indexed from top (`p = 1`) to
bottom (`p = m̄ + 1`). -/
def paperLiteralBlockSelect {ιu : Type*} (mBar p : ℕ) [DecidableEq ιu] (j : ιu) :
    ((Fin mBar × ιu) ⊕ ιu) → ℝ
  | Sum.inl q => if 1 ≤ p ∧ p ≤ mBar ∧ q.1.1 = p - 1 ∧ q.2 = j then 1 else 0
  | Sum.inr j' => if p = mBar + 1 ∧ j' = j then 1 else 0

/-- Definitional unfolding of `paperLiteralBlockSelect`. -/
lemma paperLiteralBlockSelect_def {ιu : Type*} (mBar p : ℕ) [DecidableEq ιu] (j : ιu) :
    paperLiteralBlockSelect mBar p j = fun col ↦ match col with
      | Sum.inl q => if 1 ≤ p ∧ p ≤ mBar ∧ q.1.1 = p - 1 ∧ q.2 = j then 1 else 0
      | Sum.inr j' => if p = mBar + 1 ∧ j' = j then 1 else 0 := by rfl

/-- Historical-slot evaluation of `paperLiteralBlockSelect`. -/
@[simp, grind =]
lemma paperLiteralBlockSelect_apply_inl {ιu : Type*} (mBar p : ℕ) [DecidableEq ιu]
    (j : ιu) (q : Fin mBar × ιu) :
    paperLiteralBlockSelect mBar p j (Sum.inl q) =
      if 1 ≤ p ∧ p ≤ mBar ∧ q.1.1 = p - 1 ∧ q.2 = j then 1 else 0 := by rfl

/-- Current-input slot evaluation of `paperLiteralBlockSelect`. -/
@[simp, grind =]
lemma paperLiteralBlockSelect_apply_inr {ιu : Type*} (mBar p : ℕ) [DecidableEq ιu] (j j' : ιu) :
    paperLiteralBlockSelect mBar p j (Sum.inr j') =
      if p = mBar + 1 ∧ j' = j then 1 else 0 := by rfl

/-- For `1 ≤ p` and `p ≤ mBar + 1`, the 1-based block selector `paperLiteralBlockSelect mBar p j`
extracts `u (k - mBar - 1 + p) j` from `uAug u mBar k`. -/
@[simp]
theorem dotProduct_paperLiteralBlockSelect_uAug {ιu : Type*} [Fintype ιu] [DecidableEq ιu]
    (u : ℤ → ιu → ℝ) {mBar p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ mBar + 1) (k : ℤ) (j : ιu) :
    dotProduct (paperLiteralBlockSelect mBar p j) (uAug u mBar k) =
      u (k - (mBar : ℤ) - 1 + (p : ℤ)) j := by
  rw [uAug_def]
  simp only [dotProduct, Fintype.sum_sum_type, paperLiteralBlockSelect_apply_inl,
    paperLiteralBlockSelect_apply_inr, Sum.elim_inl, Sum.elim_inr]
  rcases eq_or_ne p (mBar + 1) with rfl | hp_ne
  · have hnot : ¬(mBar + 1 ≤ mBar) := by omega
    simp only [hnot, false_and, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
      true_and, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ]
    exact congr_arg (fun z ↦ u z j) (by push_cast; ring)
  · have hle : p ≤ mBar := by omega
    have hlt : p - 1 < mBar := by omega
    have hright : (∑ x : ιu, (if p = mBar + 1 ∧ x = j then (1 : ℝ) else 0) * u k x) = 0 := by
      simp [hp_ne]
    rw [hright, add_zero, Finset.sum_eq_single (⟨p - 1, hlt⟩, j)]
    · simp only [hp1, hle, and_self, ↓reduceIte, one_mul, uHist_apply]
      exact congr_arg (fun z ↦ u z j) (by rw [Int.ofNat_sub hp1]; push_cast; ring)
    · intro q _ hq
      have hne : ¬(1 ≤ p ∧ p ≤ mBar ∧ q.1.1 = p - 1 ∧ q.2 = j) := by
        rintro ⟨_, _, h1, h2⟩; apply hq; ext <;> assumption
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Substituting the repaired 1-based index `p = mBar + 1 - m` for `m ≤ mBar` into
`paperLiteralBlockSelect` recovers `augInputSelect mBar m j`. -/
theorem paperLiteralBlockSelect_repaired_eq_augInputSelect {ιu : Type*} [DecidableEq ιu]
    {mBar m : ℕ} (hm : m ≤ mBar) (j : ιu) :
    paperLiteralBlockSelect mBar (mBar + 1 - m) j = augInputSelect mBar m j := by
  ext (q | j')
  · simp only [paperLiteralBlockSelect_apply_inl, augInputSelect_apply_inl]
    rcases eq_or_ne m 0 with rfl | hm0
    · have hnot : ¬(mBar + 1 ≤ mBar) := by omega
      simp only [Nat.sub_zero, hnot, false_and, and_false, ne_eq, not_true_eq_false]
    · have h1 : 1 ≤ mBar + 1 - m := by omega
      have h2 : mBar + 1 - m ≤ mBar := by omega
      have h3 : mBar + 1 - m - 1 = mBar - m := by omega
      simp only [hm0, h1, h2, h3, ne_eq, not_false_eq_true, true_and]
  · simp only [paperLiteralBlockSelect_apply_inr, augInputSelect_apply_inr]
    have heq : (mBar + 1 - m = mBar + 1) ↔ m = 0 := by omega
    simp only [heq]

private lemma historical_selector_gen_aux {ιu : Type*} [Fintype ιu] [DecidableEq ιu]
    (u : ℤ → ιu → ℝ) (k : ℤ) (j : ιu) (hne : u (k - 2) j ≠ u (k - 1) j) :
    dotProduct (paperLiteralBlockSelect 2 1 j) (uAug u 2 k) = u (k - 2) j ∧
      dotProduct (augInputSelect 2 1 j) (uAug u 2 k) = u (k - ((1 : ℕ) : ℤ)) j ∧
      dotProduct (paperLiteralBlockSelect 2 1 j) (uAug u 2 k) ≠ u (k - ((1 : ℕ) : ℤ)) j := by
  have hlit : dotProduct (paperLiteralBlockSelect 2 1 j) (uAug u 2 k) = u (k - 2) j := by
    rw [dotProduct_paperLiteralBlockSelect_uAug u (by decide) (by decide) k j]
    exact congr_arg (fun z ↦ u z j) (by ring)
  exact ⟨hlit, dotProduct_augInputSelect_uAug u (mBar := 2) (m := 1) (by decide) k j,
    by rw [hlit]; simpa using hne⟩

private lemma historical_selector_counterexample_aux.{u} (mBar m : ℕ) (Ts τ : ℝ)
    (hTs : 0 < Ts) (hτ : 0 ≤ τ) (hmBar : mBar = 2) (hm : m = 1) :
    let u₀ : ℤ → Fin 1 → ℝ := fun n _ ↦ (n : ℝ)
    0 < Ts ∧ 0 ≤ τ ∧ m = 1 ∧ m ≤ mBar ∧
      (∀ {ιu : Type u} [Fintype ιu] [DecidableEq ιu] (u : ℤ → ιu → ℝ) (k : ℤ) (j : ιu),
        u (k - 2) j ≠ u (k - 1) j →
          dotProduct (paperLiteralBlockSelect mBar m j) (uAug u mBar k) = u (k - 2) j ∧
          dotProduct (augInputSelect mBar m j) (uAug u mBar k) = u (k - (m : ℤ)) j ∧
          dotProduct (paperLiteralBlockSelect mBar m j) (uAug u mBar k) ≠ u (k - (m : ℤ)) j) ∧
      u₀ (0 - 2) 0 ≠ u₀ (0 - 1) 0 ∧
      dotProduct (paperLiteralBlockSelect mBar m 0) (uAug u₀ mBar 0) ≠ u₀ (0 - (m : ℤ)) 0 := by
  subst hmBar; subst hm; intro u₀
  have hu₀_ne : u₀ (0 - 2) 0 ≠ u₀ (0 - 1) 0 := by norm_num [u₀]
  exact ⟨hTs, hτ, rfl, by decide, fun u k j hne ↦ historical_selector_gen_aux u k j hne,
    hu₀_ne, (historical_selector_gen_aux u₀ 0 0 hu₀_ne).2.2⟩

/-- Genuine-carrier counterexample for the literal historical block-selector index `p = m`: for
`mBar = 2`, `Ts = 1 > 0`, and `τ = 1 / 10 ≥ 0`, the ceiling delay index is
`m = delayIntPart τ Ts = 1 ≤ mBar`. For every input sequence `u` with `u (k - 2) j ≠ u (k - 1) j`
(and unconditionally for `u n = ![n]` at `k = 0`), the literal selector `p = m` extracts
`u (k - 2) j ≠ u (k - m) j`, whereas `augInputSelect mBar m j` (`p = mBar + 1 - m`) extracts
`u (k - m) j`. -/
theorem errata_historical_selector_index_counterexample.{u} :
    let mBar : ℕ := 2
    let Ts : ℝ := 1
    let τ : ℝ := 1 / 10
    let m : ℕ := delayIntPart τ Ts
    let u₀ : ℤ → Fin 1 → ℝ := fun n _ ↦ (n : ℝ)
    0 < Ts ∧ 0 ≤ τ ∧ m = 1 ∧ m ≤ mBar ∧
      (∀ {ιu : Type u} [Fintype ιu] [DecidableEq ιu] (u : ℤ → ιu → ℝ) (k : ℤ) (j : ιu),
        u (k - 2) j ≠ u (k - 1) j →
          dotProduct (paperLiteralBlockSelect mBar m j) (uAug u mBar k) = u (k - 2) j ∧
          dotProduct (augInputSelect mBar m j) (uAug u mBar k) = u (k - (m : ℤ)) j ∧
          dotProduct (paperLiteralBlockSelect mBar m j) (uAug u mBar k) ≠ u (k - (m : ℤ)) j) ∧
      u₀ (0 - 2) 0 ≠ u₀ (0 - 1) 0 ∧
      dotProduct (paperLiteralBlockSelect mBar m 0) (uAug u₀ mBar 0) ≠ u₀ (0 - (m : ℤ)) 0 :=
  historical_selector_counterexample_aux.{u} 2 (delayIntPart (1 / 10) 1) 1 (1 / 10)
    (by norm_num) (by norm_num) rfl
    ((delay_decomposition_unique (τ := (1 / 10 : ℝ)) (Ts := 1) (by norm_num)
      (m := 1) (v := 9 / 10) (by norm_num) (by norm_num) (by norm_num)).1.symm)

/-! ### 3. Fractional-delay second block generator `H_{2c}` counterexample -/

/-- Literal second block generator `[[V A_c, B_{2c}], [0, 0]]` written with `B_{2c}` in place of
`B̄_{2c} = V (B_{2c} - B_{1c})`. -/
def tdH2cLiteral {ιx ιu : Type*} [Fintype ιx] (Ac V : Matrix ιx ιx ℝ) (B2c : Matrix ιx ιu ℝ) :
    Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  Matrix.fromBlocks (V * Ac) B2c 0 0

/-- Definitional unfolding of `tdH2cLiteral`. -/
lemma tdH2cLiteral_def {ιx ιu : Type*} [Fintype ιx]
    (Ac V : Matrix ιx ιx ℝ) (B2c : Matrix ιx ιu ℝ) :
    tdH2cLiteral Ac V B2c = Matrix.fromBlocks (V * Ac) B2c 0 0 := by rfl

/-- Literal three-block diagonal generator `diag(H_{1c}, tdH2cLiteral, H_{3c})`. -/
def tdHcLiteral {ιx ιu : Type*} [Fintype ιx]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ :=
  Matrix.blockDiagonal ![tdH1c Ac B1c, tdH2cLiteral Ac V B2c, tdH3c Ac V]

/-- Definitional unfolding of `tdHcLiteral`. -/
lemma tdHcLiteral_def {ιx ιu : Type*} [Fintype ιx]
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ) :
    tdHcLiteral Ac V B1c B2c =
      Matrix.blockDiagonal ![tdH1c Ac B1c, tdH2cLiteral Ac V B2c, tdH3c Ac V] := by rfl

/-- Genuine-carrier counterexample for the literal `H_{2c}` generator display: on `Fin 1` with
`Ac = 0`, fractional advance `v = 1 / 2 ∈ (0, 1)`, `V = v • 1`, `B1c = 1`, `B2c = 1`, and
`t = 1 > 0`, the upper-right block of
`E₁ diag(exp(t H_{1c}), exp(t tdH2cLiteral), exp(t H_{3c})) E₂` equals `2 • 1`, whereas
`tdBo Ac V B1c B2c 1 = 1`, so the literal three-block matrix exponential does not equal
`tdGamma Ac V B1c B2c 1`. -/
theorem errata_prop2_H2c_literal_counterexample :
    let v : ℝ := 1 / 2
    let Ac : Matrix (Fin 1) (Fin 1) ℝ := 0
    let V : Matrix (Fin 1) (Fin 1) ℝ := v • 1
    let B1c : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B2c : Matrix (Fin 1) (Fin 1) ℝ := 1
    let t : ℝ := 1
    let gammaLit : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      tdE1 (Fin 1 ⊕ Fin 1) * Matrix.blockDiagonal
        ![exp (t • tdH1c Ac B1c), exp (t • tdH2cLiteral Ac V B2c), exp (t • tdH3c Ac V)] *
        tdE2 (Fin 1 ⊕ Fin 1)
    0 < v ∧ v < 1 ∧ 0 < t ∧
      gammaLit.toBlocks₁₂ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      tdBo Ac V B1c B2c t = (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      gammaLit ≠ tdGamma Ac V B1c B2c t ∧
      tdE1 (Fin 1 ⊕ Fin 1) * exp (t • tdHcLiteral Ac V B1c B2c) * tdE2 (Fin 1 ⊕ Fin 1) ≠
        tdGamma Ac V B1c B2c t := by
  intro v Ac V B1c B2c t gammaLit
  have hexpH2_lit : exp (t • tdH2cLiteral Ac V B2c) =
      Matrix.fromBlocks (tdAv Ac V t) (Dynamics.zohInputMat (V * Ac) B2c t) 0 1 := by
    simpa [tdH2cLiteral_def, noDelayHc_def, noDelayGamma_def, tdAv_def, noDelayA_def,
      noDelayB_def] using noDelayGamma_eq_fromBlocks (V * Ac) B2c t
  have hB1_eval : tdB1 Ac B1c t = 1 := by
    rw [tdB1_def, show Ac = 0 from rfl, zohInputMat_zero_left, show t = 1 from rfl, one_smul]
  have hB2_lit_eval : Dynamics.zohInputMat (V * Ac) B2c t = 1 := by
    rw [show Ac = 0 from rfl, Matrix.mul_zero, zohInputMat_zero_left, show t = 1 from rfl,
      one_smul]
  have hBo_eval : tdBo Ac V B1c B2c t = 1 := by
    rw [tdBo_def, hB1_eval, tdB2_def, tdBarB2c_def, show B2c = 1 from rfl, show B1c = 1 from rfl,
      sub_self, Matrix.mul_zero, Dynamics.zohInputMat_zero_right, add_zero]
  have htoBlocks : gammaLit.toBlocks₁₂ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hblocks : gammaLit =
        Matrix.fromBlocks (tdA Ac t) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1 := by
      dsimp only [gammaLit]; rw [tdE1_mul_blockDiagonal_mul_tdE2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [tdExpH1_eq_fromBlocks, hexpH2_lit, tdExpH3_eq_fromBlocks, hB1_eval, hB2_lit_eval,
        sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
      congr 1 <;> norm_num [two_smul]
    rw [hblocks, Matrix.toBlocks_fromBlocks₁₂]
  have hne : gammaLit ≠ tdGamma Ac V B1c B2c t := fun heq ↦ by
    have h12 : gammaLit.toBlocks₁₂ 0 0 = (tdGamma Ac V B1c B2c t).toBlocks₁₂ 0 0 := by rw [heq]
    rw [htoBlocks, tdGamma_def, Matrix.toBlocks_fromBlocks₁₂, hBo_eval] at h12; norm_num at h12
  have hexp_diag : exp (t • tdHcLiteral Ac V B1c B2c) = Matrix.blockDiagonal
      ![exp (t • tdH1c Ac B1c), exp (t • tdH2cLiteral Ac V B2c), exp (t • tdH3c Ac V)] := by
    open scoped Matrix.Norms.L2Operator in
    let _ : NormedAlgebra ℚ (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := .restrictScalars ℚ ℝ _
    rw [tdHcLiteral_def, ← Matrix.blockDiagonal_smul, Matrix.exp_blockDiagonal, Pi.exp_def]
    congr 1; ext k; fin_cases k <;> rfl
  exact ⟨by norm_num [v], by norm_num [v], by norm_num [t], htoBlocks, hBo_eval, hne,
    by rwa [hexp_diag]⟩

/-! ### 4. Fractional-delay stage-cost counterexample -/

/-- Genuine-carrier counterexample showing that for a strictly proper SISO channel (`Dc = 0`,
`Bc ≠ 0`, `Cc ≠ 0`) with fractional delay `τ = 1 / 2` and sampling period `Ts = 1`
(`delayIntPart = 1`, `delayFracAdvance = 1 / 2`), positive discount rate `μ = 1 > 0`, and positive
definite weight `Qc = 1 = Wzᵀ * Wz`, the continuous-time tent trajectory `x(t) = min(t, 1 - t)`
driven by the ZOH input `u(-1) = 1`, `u(0) = -1` satisfies every hypothesis of
`mimo_discrete_state_step_exact` and agrees with the discrete step at `t = 1`, yet the surrogate
output `[C_c D_o] Γ(t) [x_0; ũ_0]` vanishes identically for all `t ∈ ℝ` (yielding zero surrogate
discrete cost) while the true continuous-time discounted stage-cost integral is strictly
positive. -/
theorem errata_prop2_fractional_delay_cost_counterexample :
    let ιx : Fin 1 → Fin 1 → Type := fun _ _ ↦ Fin 1
    let Ts : ℝ := 1
    let μ : ℝ := 1
    let mBar : ℕ := 1
    let N : ℕ := 1
    let τ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let Ac : ∀ i j : Fin 1, Matrix (ιx i j) (ιx i j) ℝ := fun _ _ ↦ 0
    let Bc : ∀ i j : Fin 1, ιx i j → ℝ := fun _ _ ↦ ![1]
    let Cc : ∀ i j : Fin 1, ιx i j → ℝ := fun _ _ ↦ ![1]
    let Dc : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let Wz : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Qc : Matrix (Fin 1) (Fin 1) ℝ := Wzᵀ * Wz
    let zBar : Fin 1 → ℝ := 0
    let u : ℤ → Fin 1 → ℝ := fun k ↦ if k < 0 then ![1] else ![-1]
    let x : ∀ i j : Fin 1, ℝ → ιx i j → ℝ := fun _ _ t _ ↦ min t (1 - t)
    let B1c := mimoB1c Bc τ Ts mBar
    let B2c := mimoB2c Bc τ Ts mBar
    let Q := tdQ (mimoAc Ac) (mimoV τ Ts) B1c B2c (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts
    let M := tdM (mimoAc Ac) (mimoV τ Ts) B1c B2c (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc μ Ts
    let xi0 := Sum.elim (mimoStateVec x 0) (uAug u mBar 0)
    let zSurrogate : ℝ → Fin 1 → ℝ := fun t ↦
      Matrix.fromCols (mimoCc Cc) (mimoDo Dc τ Ts mBar) *ᵥ
        (tdGamma (mimoAc Ac) (mimoV τ Ts) B1c B2c t *ᵥ xi0)
    let trueCost : ℝ :=
      ∫ t in (0 : ℝ)..Ts, noDelayStageCost μ Qc t (mimoOutput Cc Dc x (uCont u 0 Ts) τ t - zBar)
    let surrQuad : ℝ := (1 / 2 : ℝ) * dotProduct xi0 (Q *ᵥ xi0)
    let surrStage : ℝ :=
      noDelayDiscreteStageCost μ Ts 0 Q M Qc (mimoStateVec x 0) (uAug u mBar 0) zBar
    0 < Ts ∧ 0 < μ ∧ Qc = Wzᵀ * Wz ∧ Qcᵀ = Qc ∧ (∀ i j, 0 ≤ τ i j) ∧
      delayIntPart (τ 0 0) Ts = 1 ∧ delayFracAdvance (τ 0 0) Ts = 1 / 2 ∧
      (∀ i j, delayIntPart (τ i j) Ts ≤ mBar) ∧ mimoStateVec x 0 = 0 ∧
      (∀ i j, ContinuousOn (x i j) (Set.Icc 0 (0 + (N : ℝ) * Ts))) ∧
      (∀ (k : ℕ), k < N → ∀ i j, ∀ t ∈ Set.Ioo (0 + (k : ℝ) * Ts)
            (0 + (k : ℝ) * Ts + (1 - delayFracAdvance (τ i j) Ts) * Ts) ∪
          Set.Ioo (0 + (k : ℝ) * Ts + (1 - delayFracAdvance (τ i j) Ts) * Ts)
            (0 + ((k : ℝ) + 1) * Ts),
          HasDerivAt (x i j) (Ac i j *ᵥ x i j t + uCont u 0 Ts (t - τ i j) j • Bc i j) t) ∧
      mimoStateVec x 1 = tdA (mimoAc Ac) Ts *ᵥ mimoStateVec x 0 +
        tdBo (mimoAc Ac) (mimoV τ Ts) B1c B2c Ts *ᵥ uAug u mBar 0 ∧
      (∀ t : ℝ, zSurrogate t = 0) ∧
      mimoOutput Cc Dc x (uCont u 0 Ts) τ (1 / 2) ≠ zSurrogate (1 / 2) ∧
      surrQuad = 0 ∧ surrStage = 0 ∧ 0 < trueCost ∧
      trueCost ≠ surrQuad ∧ trueCost ≠ surrStage := by
  intro ιx Ts μ mBar N τ Ac Bc Cc Dc Wz Qc zBar u x B1c B2c Q M xi0 zSurrogate
    trueCost surrQuad surrStage
  have hTs : 0 < Ts := by norm_num [Ts]
  have hμ : 0 < μ := by norm_num [μ]
  have hQc_sym : Qcᵀ = Qc := by simp [Qc, Wz]
  have hτ_nonneg : ∀ i j : Fin 1, 0 ≤ τ i j := fun _ _ ↦ by norm_num [τ]
  have hdec := delay_decomposition_unique (τ := (1 / 2 : ℝ)) (Ts := Ts) hTs
    (m := 1) (v := 1 / 2) (by norm_num) (by norm_num) (by norm_num [Ts])
  have hm_eq : delayIntPart (τ 0 0) Ts = 1 := hdec.1.symm
  have hv_eq : delayFracAdvance (τ 0 0) Ts = 1 / 2 := hdec.2.symm
  have hτ_bound : ∀ i j : Fin 1, delayIntPart (τ i j) Ts ≤ mBar := fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hm_eq]
  have hx0 : mimoStateVec x 0 = 0 := by ext ⟨⟨i, j⟩, r⟩; simp [mimoStateVec_apply, x]
  have hx_cont : ∀ i j : Fin 1, ContinuousOn (x i j) (Set.Icc 0 (0 + (N : ℝ) * Ts)) :=
    fun _ _ ↦ (continuous_pi fun _ ↦
      continuous_id.min (continuous_const.sub continuous_id)).continuousOn
  have hx_deriv : ∀ (k : ℕ), k < N → ∀ i j : Fin 1,
      ∀ t ∈ Set.Ioo (0 + (k : ℝ) * Ts)
          (0 + (k : ℝ) * Ts + (1 - delayFracAdvance (τ i j) Ts) * Ts) ∪
        Set.Ioo (0 + (k : ℝ) * Ts + (1 - delayFracAdvance (τ i j) Ts) * Ts)
          (0 + ((k : ℝ) + 1) * Ts),
        HasDerivAt (x i j) (Ac i j *ᵥ x i j t + uCont u 0 Ts (t - τ i j) j • Bc i j) t := by
    intro k hk i j t ht
    have hk0 : k = 0 := by dsimp [N] at hk; omega
    subst hk0
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at ht ⊢
    rw [hasDerivAt_pi]; intro r; rw [Subsingleton.elim r 0]
    rcases ht with htL | htR
    · have hu := congr_fun (uCont_sub_delay_left u hTs (0 : ℤ) (t₀ := 0) (τ := τ 0 0) (t := t)
        ⟨by simpa using htL.1.le, by simpa using htL.2⟩) 0
      have ht_half : t < 1 / 2 := by
        have h2 := htL.2; rw [hv_eq] at h2; norm_num [Ts] at h2; linarith
      have hev : (fun s : ℝ ↦ min s (1 - s)) =ᶠ[nhds t] fun s : ℝ ↦ s := by
        filter_upwards [gt_mem_nhds ht_half] with s hs; exact min_eq_left (by linarith)
      rw [show (Ac 0 0 *ᵥ x 0 0 t + uCont u 0 Ts (t - τ 0 0) 0 • Bc 0 0) 0 = 1 by
        rw [hu, hm_eq]; simp [Ac, Bc, u]]
      exact (hasDerivAt_id t).congr_of_eventuallyEq hev
    · have hu := congr_fun (uCont_sub_delay_right u (hτ_nonneg 0 0) hTs (0 : ℤ) (t₀ := 0)
        (τ := τ 0 0) (t := t) ⟨by simpa using htR.1.le, by simpa using htR.2⟩) 0
      have ht_half : 1 / 2 < t := by
        have h1 := htR.1; rw [hv_eq] at h1; norm_num [Ts] at h1; linarith
      have hev : (fun s : ℝ ↦ min s (1 - s)) =ᶠ[nhds t] fun s : ℝ ↦ 1 - s := by
        filter_upwards [lt_mem_nhds ht_half] with s hs; exact min_eq_right (by linarith)
      rw [show (Ac 0 0 *ᵥ x 0 0 t + uCont u 0 Ts (t - τ 0 0) 0 • Bc 0 0) 0 = -1 by
        rw [hu, hm_eq]; simp [Ac, Bc, u]]
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      norm_num at hd; exact hd.congr_of_eventuallyEq hev
  have hstep1 : mimoStateVec x 1 = tdA (mimoAc Ac) Ts *ᵥ mimoStateVec x 0 +
      tdBo (mimoAc Ac) (mimoV τ Ts) B1c B2c Ts *ᵥ uAug u mBar 0 := by
    simpa [Ts, B1c, B2c] using (mimo_discrete_state_step_exact Ac Bc Cc Dc τ
      (t₀ := 0) (Ts := Ts) hTs mBar N hτ_nonneg hτ_bound u (x := x)
      hx_cont hx_deriv).1 0 (by decide)
  have hmimoAc_zero : mimoAc Ac = 0 := by
    ext ⟨p, r⟩ ⟨q, s⟩
    rw [Subsingleton.elim p (0, 0), Subsingleton.elim q (0, 0),
      Subsingleton.elim r 0, Subsingleton.elim s 0]; simp [mimoAc_def, Ac]
  have hmimoDo_zero : mimoDo Dc τ Ts mBar = 0 := by ext i col; simp [mimoDo_apply, Dc]
  have hmimoV_half : mimoV (ιx := ιx) τ Ts = (1 / 2 : ℝ) • 1 := by
    ext ⟨p, r⟩ ⟨q, s⟩
    rw [Subsingleton.elim p (0, 0), Subsingleton.elim q (0, 0),
      Subsingleton.elim r 0, Subsingleton.elim s 0]; simp [mimoV_def, hv_eq]
  have hB_cancel : (B1c + tdBarB2c (mimoV τ Ts) B1c B2c) *ᵥ uAug u mBar 0 = 0 := by
    ext ⟨p, r⟩
    rw [Subsingleton.elim p (0, 0), Subsingleton.elim r 0, Matrix.add_mulVec, Pi.add_apply,
      tdBarB2c_def, ← Matrix.mulVec_mulVec, hmimoV_half, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h1 : (B1c *ᵥ uAug u mBar 0) ⟨(0, 0), 0⟩ = 1 := by
      have hrow : (B1c *ᵥ uAug u mBar 0) ⟨(0, 0), 0⟩ = Bc 0 0 0 *
          dotProduct (augInputSelect mBar (delayIntPart (τ 0 0) Ts) 0) (uAug u mBar 0) := by
        simp only [B1c, Matrix.mulVec, dotProduct, mimoB1c_apply, Finset.mul_sum, mul_assoc]
      rw [hrow, dotProduct_augInputSelect_uAug u (hτ_bound 0 0) 0 0, hm_eq]; simp [Bc, u]
    have h2 : (B2c *ᵥ uAug u mBar 0) ⟨(0, 0), 0⟩ = -1 := by
      have hrow : (B2c *ᵥ uAug u mBar 0) ⟨(0, 0), 0⟩ =
          Bc 0 0 0 * dotProduct (augInputSelect mBar 0 0) (uAug u mBar 0) := by
        simp only [B2c, Matrix.mulVec, dotProduct, mimoB2c_apply, hm_eq, one_ne_zero, ↓reduceIte,
          Nat.sub_self, Finset.mul_sum, mul_assoc]
      rw [hrow, dotProduct_augInputSelect_uAug u (Nat.zero_le mBar) 0 0]; simp [Bc, u]
    rw [h1, h2]; norm_num
  have hBo_uAug : ∀ t : ℝ, tdBo (mimoAc Ac) (mimoV τ Ts) B1c B2c t *ᵥ uAug u mBar 0 = 0 :=
    fun t ↦ by
      rw [tdBo_def, tdB1_def, tdB2_def, hmimoAc_zero, Matrix.mul_zero, zohInputMat_zero_left,
        zohInputMat_zero_left, ← smul_add, Matrix.smul_mulVec, hB_cancel, smul_zero]
  have hzSurr_zero : ∀ t : ℝ, zSurrogate t = 0 := fun t ↦ by
    dsimp only [zSurrogate, xi0]
    rw [tdGamma_def, fromBlocks_mulVec_sumElim, hx0, Matrix.mulVec_zero, zero_add, hBo_uAug t,
      Matrix.zero_mulVec, zero_add, Matrix.one_mulVec, Matrix.fromCols_mulVec_sumElim,
      Matrix.mulVec_zero, hmimoDo_zero, Matrix.zero_mulVec, add_zero]
  have hz_half : mimoOutput Cc Dc x (uCont u 0 Ts) τ (1 / 2) ≠ zSurrogate (1 / 2) := by
    rw [hzSurr_zero (1 / 2)]; intro heq; have h0 := congr_fun heq 0
    simp [mimoOutput_apply, mimoChannelOutput_def, Cc, Dc, x, dotProduct] at h0; norm_num at h0
  have hsurrStage : surrStage = 0 := by
    dsimp only [surrStage]
    have hprop2 := prop2_model_stage_cost_eq (mimoAc Ac) (mimoV τ Ts) B1c B2c
      (mimoCc Cc) (mimoDo Dc τ Ts mBar) Qc hQc_sym hμ Ts 0
      (mimoStateVec x 0) (uAug u mBar 0) zBar
    dsimp only [Q, M] at hprop2 ⊢; rw [← hprop2]
    refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
    change noDelayStageCost μ Qc (0 + s) (zSurrogate s - zBar) = 0
    rw [hzSurr_zero s, show zBar = 0 from rfl, sub_self, noDelayStageCost_def, Matrix.mulVec_zero,
      dotProduct_zero, mul_zero]
  have hsurrQuad : surrQuad = 0 := by
    have h := hsurrStage; dsimp only [surrStage, surrQuad, xi0] at h ⊢
    simpa [noDelayDiscreteStageCost_def, noDelayDiscreteQ_def, noDelayDiscreteM_def,
      noDelayDiscreteRho_def, zBar] using h
  have htrue_pos : 0 < trueCost := by
    dsimp only [trueCost]
    have hint_eq : ∀ t : ℝ,
        noDelayStageCost μ Qc t (mimoOutput Cc Dc x (uCont u 0 Ts) τ t - zBar) =
          (1 / 2 : ℝ) * Real.exp (-t) * (min t (1 - t)) ^ 2 := fun t ↦ by
      have hout : mimoOutput Cc Dc x (uCont u 0 Ts) τ t - zBar = fun _ ↦ min t (1 - t) := by
        ext i; rw [Subsingleton.elim i 0]
        simp [mimoOutput_apply, mimoChannelOutput_def, Cc, Dc, x, zBar, dotProduct]
      rw [hout, noDelayStageCost_def]
      simp only [μ, Qc, Wz, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mulVec,
        dotProduct, Fintype.sum_unique]; ring
    simp_rw [hint_eq]
    exact intervalIntegral.integral_pos hTs
      ((((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
        ((continuous_id.min (continuous_const.sub continuous_id)).pow 2))).continuousOn)
      (fun _ _ ↦ mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _))
      ⟨1 / 2, ⟨by norm_num, by norm_num [Ts]⟩,
        mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (by norm_num)⟩
  exact ⟨hTs, hμ, rfl, hQc_sym, hτ_nonneg, hm_eq, hv_eq, hτ_bound, hx0, hx_cont, hx_deriv,
    hstep1, hzSurr_zero, hz_half, hsurrQuad, hsurrStage, htrue_pos,
    hsurrQuad ▸ htrue_pos.ne', hsurrStage ▸ htrue_pos.ne'⟩

/-! ### 5. Van Loan upper-right block `Φ_{2,12}` missing-transpose counterexample -/

/-- Genuine-carrier counterexample for the untransposed Van Loan integral display: on `Fin 1` with
`Ac = 0`, `V = 0`, `B1c = 1`, `B2c = 0`, positive discount rate `μ = 1 > 0`, and sampling period
`t = 1 > 0`, the upper-right block `(matExpPhi2 Ac V B1c B2c μ t).toBlocks₁₂` is strictly unequal
to the untransposed integral `∫₀ᵗ tdHm Ac V B1c B2c μ s ds`. -/
theorem errata_matExp_phi2_missing_transpose_counterexample :
    let Ac : Matrix (Fin 1) (Fin 1) ℝ := 0
    let V : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B1c : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B2c : Matrix (Fin 1) (Fin 1) ℝ := 0
    let μ : ℝ := 1
    let t : ℝ := 1
    0 < μ ∧ 0 < t ∧
      (matExpPhi2 Ac V B1c B2c μ t).toBlocks₁₂ ≠
        (let _ : NormedAddCommGroup
            (Matrix ((Fin 1 ⊕ Fin 1) × Fin 3) ((Fin 1 ⊕ Fin 1) × Fin 3) ℝ) :=
            Matrix.frobeniusNormedAddCommGroup
        let _ : NormedSpace ℝ
            (Matrix ((Fin 1 ⊕ Fin 1) × Fin 3) ((Fin 1 ⊕ Fin 1) × Fin 3) ℝ) :=
            Matrix.frobeniusNormedSpace
        ∫ s in (0 : ℝ)..t, tdHm Ac V B1c B2c μ s) := by
  intro Ac V B1c B2c μ t
  have hμ : 0 < μ := by norm_num [μ]
  have ht : 0 < t := by norm_num [t]
  refine ⟨hμ, ht, fun heq ↦ ?_⟩
  let r₀ : (Fin 1 ⊕ Fin 1) × Fin 3 := (Sum.inr 0, 0)
  let c₀ : (Fin 1 ⊕ Fin 1) × Fin 3 := (Sum.inl 0, 0)
  have hHm_cont : Continuous (tdHm Ac V B1c B2c μ) := by
    rw [show tdHm Ac V B1c B2c μ = fun s : ℝ ↦ exp (s • tdHcm Ac V B1c B2c μ) from
      funext (tdHm_def Ac V B1c B2c μ)]
    exact continuous_exp_affine_mat (tdHcm Ac V B1c B2c μ) continuous_id
  have hHmT_cont : Continuous fun s : ℝ ↦ (tdHm Ac V B1c B2c μ s)ᵀ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hHm_cont.matrix_elem j i
  have hentry := congr_fun (congr_fun heq r₀) c₀
  rw [matExpPhi2_toBlocks₁₂, intervalIntegral_frobenius_apply hHmT_cont 0 t r₀ c₀,
    intervalIntegral_frobenius_apply hHm_cont 0 t r₀ c₀] at hentry
  have hRHS_zero : ∀ s : ℝ, tdHm Ac V B1c B2c μ s r₀ c₀ = 0 := fun s ↦ by
    rw [tdHm_eq_smul_H, tdH_eq_blockDiagonal]
    simp only [r₀, c₀, Matrix.smul_apply, Matrix.blockDiagonal_apply, ↓reduceIte, tdHcBlocks_zero,
      tdExpH1_eq_fromBlocks, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, smul_zero]
  have hLHS_eval : ∀ s : ℝ, (tdHm Ac V B1c B2c μ s)ᵀ r₀ c₀ = Real.exp (-s) * s := fun s ↦ by
    have hB1 : tdB1 Ac B1c s 0 0 = s := by
      rw [tdB1_def, show Ac = 0 from rfl, zohInputMat_zero_left, show B1c = 1 from rfl,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [Matrix.transpose_apply, tdHm_eq_smul_H, tdH_eq_blockDiagonal]
    simp only [r₀, c₀, Matrix.smul_apply, Matrix.blockDiagonal_apply, ↓reduceIte, tdHcBlocks_zero,
      tdExpH1_eq_fromBlocks, Matrix.fromBlocks_apply₁₂, hB1, μ, neg_one_mul, smul_eq_mul]
  simp_rw [hRHS_zero, intervalIntegral.integral_zero, hLHS_eval] at hentry
  exact (intervalIntegral.integral_pos ht
    (((Real.continuous_exp.comp continuous_neg).mul continuous_id).continuousOn)
    (fun _ hs ↦ mul_nonneg (Real.exp_pos _).le hs.1.le)
    ⟨1, ⟨by norm_num, by norm_num [t]⟩, mul_pos (Real.exp_pos _) (by norm_num)⟩).ne' hentry

/-! ### 6. Untransposed linear weight `-[C_c D_o] Q_c` and three-block dimension mismatch -/

/-- Genuine-carrier counterexample for omitting the transpose on `[C_c D_o]` in `M̄_c`: even when
`ιz = Fin 1 ⊕ Fin 1` matches the state-input dimension `Fin 1 ⊕ Fin 1` so
`-(Matrix.fromCols Cc Do) * Qc` is dimensionally well-formed, for
`Cc = Matrix.of fun r _ ↦ Sum.elim (![0]) (![1]) r`, `Do = 0`, symmetric positive semidefinite
`Qc = 1`, `Ac = 0`, `V = 0`, `B1c = 0`, `B2c = 0`, `μ = 1 > 0`, `Ts = 1 > 0`, `xk = ![1]`,
`uk = ![0]`, and `zBar = Sum.elim (![0]) (![1])`, the output satisfies `z(t) = zBar` so the true
discounted stage-cost integral vanishes (`= 0`), whereas replacing `tdBarMc Cc Do Qc` with
`-(Matrix.fromCols Cc Do) * Qc` yields a strictly positive discrete stage cost (`> 0`). -/
theorem errata_prop2_barMc_missing_transpose_counterexample :
    let Cc : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦ Sum.elim (![0]) (![1]) r
    let Do : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := 0
    let Wz : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let Qc : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Wzᵀ * Wz
    let Ac : Matrix (Fin 1) (Fin 1) ℝ := 0
    let V : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B1c : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B2c : Matrix (Fin 1) (Fin 1) ℝ := 0
    let μ : ℝ := 1
    let Ts : ℝ := 1
    let xk : Fin 1 → ℝ := ![1]
    let uk : Fin 1 → ℝ := ![0]
    let xi : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim xk uk
    let zBar : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (![0]) (![1])
    let z : ℝ → Fin 1 ⊕ Fin 1 → ℝ := fun t ↦
      Matrix.fromCols Cc Do *ᵥ (tdGamma Ac V B1c B2c t *ᵥ xi)
    let barMcLit : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := -(Matrix.fromCols Cc Do) * Qc
    let MLit : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      (let _ : NormedAddCommGroup (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :=
          Matrix.frobeniusNormedAddCommGroup
       let _ : NormedSpace ℝ (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :=
          Matrix.frobeniusNormedSpace
       ∫ s in (0 : ℝ)..Ts, (tdGammam Ac V B1c B2c μ s)ᵀ * barMcLit)
    let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := tdQ Ac V B1c B2c Cc Do Qc μ Ts
    0 < μ ∧ 0 < Ts ∧ Qc = Wzᵀ * Wz ∧ barMcLit ≠ tdBarMc Cc Do Qc ∧
      (∫ t in (0 : ℝ)..Ts, noDelayStageCost μ Qc t (z t - zBar)) = 0 ∧
      0 < noDelayDiscreteStageCost μ Ts 0 Q MLit Qc xk uk zBar := by
  intro Cc Do Wz Qc Ac V B1c B2c μ Ts xk uk xi zBar z barMcLit MLit Q
  have hμ : 0 < μ := by norm_num [μ]
  have hTs : 0 < Ts := by norm_num [Ts]
  have hQc1 : Qc = 1 := by simp [Qc, Wz]
  have hne : barMcLit ≠ tdBarMc Cc Do Qc := by
    intro heq
    have h := congr_fun (congr_fun heq (Sum.inl 0)) (Sum.inr 0)
    simp [barMcLit, tdBarMc_def, hQc1, Cc, Do] at h
  have hGamma_xi : ∀ t : ℝ, tdGamma Ac V B1c B2c t *ᵥ xi = xi := fun t ↦ by
    have hA : tdA Ac t = 1 := by simp [tdA_def, Ac]
    have hBo : tdBo Ac V B1c B2c t = 0 := by
      simp [tdBo_def, tdB1_def, tdB2_def, tdBarB2c_def, B1c, B2c]
    rw [tdGamma_def, hA, hBo]
    ext (i | j)
    · rw [Subsingleton.elim i 0]; simp [xi, xk, uk, Matrix.mulVec, dotProduct]
    · rw [Subsingleton.elim j 0]; simp [xi, xk, uk, Matrix.mulVec, dotProduct]
  have hz : ∀ t : ℝ, z t = zBar := fun t ↦ by
    dsimp only [z]
    rw [hGamma_xi t]
    ext (i | j)
    · rw [Subsingleton.elim i 0]; simp [Cc, Do, xi, xk, uk, zBar, Matrix.mulVec, dotProduct]
    · rw [Subsingleton.elim j 0]; simp [Cc, Do, xi, xk, uk, zBar, Matrix.mulVec, dotProduct]
  have hint0 : (∫ t in (0 : ℝ)..Ts, noDelayStageCost μ Qc t (z t - zBar)) = 0 := by
    simp_rw [hz, sub_self, noDelayStageCost_def, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
      intervalIntegral.integral_zero]
  have hcol_inr : ∀ r : Fin 1 ⊕ Fin 1, barMcLit r (Sum.inr 0) = 0 := fun r ↦ by
    simp [barMcLit, hQc1, Do]
  have hcontM : Continuous fun s : ℝ ↦ (tdGammam Ac V B1c B2c μ s)ᵀ * barMcLit := by
    have hG_cont : Continuous (tdGammam Ac V B1c B2c μ) := by
      have h : tdGammam Ac V B1c B2c μ = fun s : ℝ ↦
          tdE1 (Fin 1 ⊕ Fin 1) * exp (s • tdHcm Ac V B1c B2c μ) * tdE2 (Fin 1 ⊕ Fin 1) :=
        funext fun s ↦ by rw [tdGammam_def, tdHm_def]
      rw [h]
      exact (continuous_const.matrix_mul
        (continuous_exp_affine_mat (tdHcm Ac V B1c B2c μ) continuous_id)).matrix_mul
        continuous_const
    exact (continuous_pi fun a ↦ continuous_pi fun b ↦ hG_cont.matrix_elem b a).matrix_mul
      continuous_const
  have hMLit_inr : ∀ idx : Fin 1 ⊕ Fin 1, MLit idx (Sum.inr 0) = 0 := fun idx ↦ by
    dsimp only [MLit]
    rw [intervalIntegral_frobenius_apply hcontM 0 Ts idx (Sum.inr 0)]
    have hz_s : ∀ s : ℝ, ((tdGammam Ac V B1c B2c μ s)ᵀ * barMcLit) idx (Sum.inr 0) = 0 :=
      fun s ↦ by simp [Matrix.mul_apply, hcol_inr]
    simp_rw [hz_s, intervalIntegral.integral_zero]
  have hMLit_zBar : MLit *ᵥ zBar = 0 := by
    ext idx
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      Pi.zero_apply, zBar, Sum.elim_inl, Sum.elim_inr]
    simp [hMLit_inr idx]
  have hQ_nonneg : 0 ≤ dotProduct xi (Q *ᵥ xi) := by
    let _ : NormedAddCommGroup (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :=
      Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :=
      Matrix.frobeniusNormedSpace
    let K : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun s ↦
      (tdGammaq Ac V B1c B2c μ s)ᵀ * tdBarQc Cc Do Qc * tdGammaq Ac V B1c B2c μ s
    have hG_cont : Continuous (tdGammaq Ac V B1c B2c μ) := by
      have h : tdGammaq Ac V B1c B2c μ = fun s : ℝ ↦
          tdE1 (Fin 1 ⊕ Fin 1) * exp (s • tdHcq Ac V B1c B2c μ) * tdE2 (Fin 1 ⊕ Fin 1) :=
        funext fun s ↦ by rw [tdGammaq_def, tdHq_def]
      rw [h]
      exact (continuous_const.matrix_mul
        (continuous_exp_affine_mat (tdHcq Ac V B1c B2c μ) continuous_id)).matrix_mul
        continuous_const
    have hK_cont : Continuous K :=
      ((continuous_pi fun a ↦ continuous_pi fun b ↦ hG_cont.matrix_elem b a).matrix_mul
        continuous_const).matrix_mul hG_cont
    let L : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ dotProduct xi (M *ᵥ xi)
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
        cont := by
          simp only [dotProduct, Matrix.mulVec]
          exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul
            (continuous_finsetSum _ fun b _ ↦
              (continuous_id.matrix_elem a b).mul continuous_const) }
    have hQ_int : dotProduct xi (Q *ᵥ xi) = ∫ s in (0 : ℝ)..Ts, dotProduct xi (K s *ᵥ xi) := by
      dsimp only [Q]
      rw [tdQ_def]
      exact (L.intervalIntegral_comp_comm (hK_cont.intervalIntegrable 0 Ts)).symm
    rw [hQ_int]
    refine intervalIntegral.integral_nonneg hTs.le fun s _ ↦ ?_
    let w : Fin 1 ⊕ Fin 1 → ℝ := Matrix.fromCols Cc Do *ᵥ (tdGammaq Ac V B1c B2c μ s *ᵥ xi)
    have hsq : dotProduct xi (K s *ᵥ xi) = dotProduct w w := by
      dsimp only [K, w]
      rw [tdBarQc_def, tdBarMc_def, hQc1, Matrix.mul_one, neg_neg, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hsq]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hrho_pos : 0 < noDelayDiscreteRho μ Ts 0 Qc zBar := by
    rw [noDelayDiscreteRho_def, hQc1, Matrix.one_mulVec]
    have hzz : dotProduct zBar zBar = 1 := by
      simp [dotProduct, Fintype.sum_sum_type, zBar]
    have hexp_lt : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    rw [hzz]
    dsimp only [μ, Ts]
    simp only [neg_one_mul, neg_zero, Real.exp_zero, one_mul, mul_one]
    linarith
  have hdisc_pos : 0 < noDelayDiscreteStageCost μ Ts 0 Q MLit Qc xk uk zBar := by
    rw [noDelayDiscreteStageCost_def, noDelayDiscreteQ_def, noDelayDiscreteM_def]
    simp only [mul_zero, Real.exp_zero, one_smul, hMLit_zBar, zero_dotProduct, add_zero]
    change 0 < (1 / 2 : ℝ) * dotProduct xi (Q *ᵥ xi) + noDelayDiscreteRho μ Ts 0 Qc zBar
    linarith
  exact ⟨hμ, hTs, rfl, hne, hint0, hdisc_pos⟩

/-- Whenever `ιx ⊕ ιu` is nonempty, the three-block index space `(ιx ⊕ ιu) × Fin 3` has strictly
larger cardinality than `ιx ⊕ ιu`, witnessing the dimension incompatibility between `I_{xu}` and
`I_h` (and between `M̄_c` and `E₁' M̄_c`) on three-block matrices. -/
theorem errata_three_block_card_ne (ιx ιu : Type*) [Fintype ιx] [Fintype ιu]
    [Nonempty (ιx ⊕ ιu)] :
    Fintype.card ((ιx ⊕ ιu) × Fin 3) ≠ Fintype.card (ιx ⊕ ιu) := by
  have hpos : 0 < Fintype.card (ιx ⊕ ιu) := Fintype.card_pos
  rw [Fintype.card_prod, Fintype.card_fin]
  omega

end Papers.arxiv_2407_18769
