module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roxane Atchekzai, Xavier Claeys,
   "Accelerating non-local exchange in generalized optimized Schwarz methods", arXiv:2401.03073v1,
   https://arxiv.org/abs/2401.03073v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03073.PreconditionedCG

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coupled $2 \times 2$ Error Recursion and Zero-Consistency-Error Convergence

Coupled $2 \times 2$ symmetric matrix recursion $\mathfrak{e}^{(n+1)} \le \mathfrak{R}
\mathfrak{e}^{(n)}$ for the approximate Richardson iteration with PCG initial-guess recycling,
spectral/Euclidean operator norm bound $|\mathfrak{R}| \le \rho + 4\epsilon + 2\sqrt{\epsilon}$,
zero-consistency-error convergence under $|\mathfrak{R}| < 1$ (Lemma 7.1), and explicit geometric
rate $(\rho + 4\sqrt{\epsilon})^{n-1}$ under the PCG iteration threshold $\epsilon <
(\alpha(1-\alpha)\gamma_h^2 / 8)^2$ (Lemma 7.2).

## Main declarations

- `Papers.arxiv_2401_03073.coupledErrorMatrix`,
  `Papers.arxiv_2401_03073.coupledErrorVec`,
  `Papers.arxiv_2401_03073.coupledErrorMatrix_lambdaMax`.
- `Papers.arxiv_2401_03073.coupledErrorVec_step_le`,
  `Papers.arxiv_2401_03073.coupledErrorVec_le_pow`,
  `Papers.arxiv_2401_03073.coupledErrorMatrix_opNorm_le_lambdaMax`,
  `Papers.arxiv_2401_03073.coupledErrorMatrix_opNorm_le`.
- `Papers.arxiv_2401_03073.approxRichardson_converges_of_opNorm_lt_one`,
  `Papers.arxiv_2401_03073.pcg_threshold_implies_rate_lt_one`,
  `Papers.arxiv_2401_03073.approxRichardson_geometric_rate_of_pcg_threshold`.

## Source correspondence

- `draft.tex` (`arXiv:2401.03073v1`):
  - Section 7 (Eqs. (26)–(29), Lemma 7.1, Lemma 7.2): `coupledErrorMatrix`,
    `coupledErrorVec`, `coupledErrorVec_step_le`, `coupledErrorVec_le_pow`,
    `coupledErrorMatrix_lambdaMax`, `coupledErrorMatrix_opNorm_le_lambdaMax`,
    `coupledErrorMatrix_opNorm_le`, `approxRichardson_converges_of_opNorm_lt_one`,
    `pcg_threshold_implies_rate_lt_one`, `approxRichardson_geometric_rate_of_pcg_threshold`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03073

open scoped Matrix MatrixOrder InnerProductSpace ComplexConjugate ComplexOrder
  Matrix.Norms.L2Operator

section MatrixHelpers

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (X : Matrix m n ℂ) (Y : Matrix n p ℂ) (v : EuclideanSpace ℂ p) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [Matrix.mulVec_mulVec])

private lemma toEuclideanLin_add_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    (X + Y).toEuclideanLin v = X.toEuclideanLin v + Y.toEuclideanLin v :=
  WithLp.ofLp_injective 2
    (by change (X + Y) *ᵥ v.ofLp = X *ᵥ v.ofLp + Y *ᵥ v.ofLp; rw [Matrix.add_mulVec])

private lemma toEuclideanLin_sub_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    (X - Y).toEuclideanLin v = X.toEuclideanLin v - Y.toEuclideanLin v :=
  WithLp.ofLp_injective 2
    (by change (X - Y) *ᵥ v.ofLp = X *ᵥ v.ofLp - Y *ᵥ v.ofLp; rw [Matrix.sub_mulVec])

private lemma toEuclideanLin_smul_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (X : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    (c • X).toEuclideanLin v = c • X.toEuclideanLin v :=
  WithLp.ofLp_injective 2
    (by change (c • X) *ᵥ v.ofLp = c • (X *ᵥ v.ofLp); rw [Matrix.smul_mulVec])

private lemma toEuclideanLin_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (v : EuclideanSpace ℂ m) :
    (1 : Matrix m m ℂ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (by change (1 : Matrix m m ℂ) *ᵥ v.ofLp = v.ofLp; rw [Matrix.one_mulVec])

private lemma toEuclideanLin_mul_inv_cancel {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) (v : EuclideanSpace ℂ m) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), toEuclideanLin_one_apply]

private lemma toEuclideanLin_inv_cancel {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) (v : EuclideanSpace ℂ m) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM), toEuclideanLin_one_apply]

private lemma inner_toEuclideanLin_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) (x : EuclideanSpace ℂ n)
    (y : EuclideanSpace ℂ m) :
    ⟪y, M.toEuclideanLin x⟫_ℂ = ⟪Mᴴ.toEuclideanLin y, x⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma toEuclideanLin_real_mul_apply {m n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (X : Matrix m n ℝ) (Y : Matrix n p ℝ) (v : EuclideanSpace ℝ p) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2
    (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [Matrix.mulVec_mulVec])

private lemma toEuclideanLin_real_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (v : EuclideanSpace ℝ m) :
    (1 : Matrix m m ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (by change (1 : Matrix m m ℝ) *ᵥ v.ofLp = v.ofLp; rw [Matrix.one_mulVec])

end MatrixHelpers

section CoupledSystem

/-- Symmetric $2 \times 2$ recursion matrix
$\mathfrak{R} = \begin{bmatrix} \rho + 2\epsilon & 2\sqrt{\epsilon(1+\epsilon)} \\
2\sqrt{\epsilon(1+\epsilon)} & 2\epsilon \end{bmatrix}$. -/
noncomputable def coupledErrorMatrix (ρ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ρ + 2 * ε, 2 * Real.sqrt (ε * (1 + ε));
     2 * Real.sqrt (ε * (1 + ε)), 2 * ε]

/-- Larger eigenvalue $\lambda_+ = \frac{1}{2}(\rho + 4\epsilon) +
\frac{1}{2}\sqrt{(\rho + 4\epsilon)^2 + 8(2 - \rho)\epsilon}$ of $\mathfrak{R}$. -/
noncomputable def coupledErrorMatrix_lambdaMax (ρ ε : ℝ) : ℝ :=
  (ρ + 4 * ε + Real.sqrt ((ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε)) / 2

/-- Coupled error vector $\mathfrak{e}^{(n)} =
\big(\|\tilde{\mathbf{q}}^{(n)} - \tilde{\mathbf{q}}^{(n-1)}\|_{T^{-1}},
\|\tilde{\mathbf{p}}_\infty^{(n)} - \tilde{\mathbf{p}}^{(n)}\|_{R^* T R}\sqrt{1 + 1/\epsilon}
\big)^\top$ for $n \ge 1$, with $\mathfrak{e}^{(0)} = 0$. -/
noncomputable def coupledErrorVec {I_vol I_tr I_skel : Type*} [Fintype I_vol] [DecidableEq I_vol]
    [Fintype I_tr] [DecidableEq I_tr] [Fintype I_skel] [DecidableEq I_skel]
    (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (P : Matrix I_skel I_skel ℂ)
    (l : EuclideanSpace ℂ I_vol) (α : ℝ) (k : ℕ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | n + 1 =>
      let L₀ := galerkinImpedance T R
      let ε := pcgContractionFactor L₀ P k
      let seq := approxRichardsonSeq A B R T P l α k
      let pinf := exactPcgTarget A B R T P l α k
      WithLp.toLp 2 ![dualImpedanceNorm T ((seq (n + 1)).2 - (seq n).2),
        L₀.energyNorm (pinf (n + 1) - (seq (n + 1)).1) * Real.sqrt (1 + 1 / ε)]

/-- Componentwise non-negativity of `coupledErrorVec`. -/
theorem coupledErrorVec_nonneg {I_vol I_tr I_skel : Type*} [Fintype I_vol] [DecidableEq I_vol]
    [Fintype I_tr] [DecidableEq I_tr] [Fintype I_skel] [DecidableEq I_skel]
    (A : Matrix I_vol I_vol ℂ) (B : Matrix I_tr I_vol ℂ)
    (R : Matrix I_tr I_skel ℂ) (T : Matrix I_tr I_tr ℂ) (P : Matrix I_skel I_skel ℂ)
    (l : EuclideanSpace ℂ I_vol) (α : ℝ) (k n : ℕ) (i : Fin 2) :
    0 ≤ (coupledErrorVec A B R T P l α k n).ofLp i := by
  cases n with
  | zero => simp [coupledErrorVec]
  | succ m =>
    fin_cases i
    · exact T⁻¹.energyNorm_nonneg _
    · exact mul_nonneg ((galerkinImpedance T R).energyNorm_nonneg _) (Real.sqrt_nonneg _)

/-- Componentwise one-step coupled inequality $\mathfrak{e}^{(n+1)} \le \mathfrak{R}
\mathfrak{e}^{(n)}$ for all $n \ge 1$, $\alpha \in (0, 1)$, and $\epsilon > 0$. -/
theorem coupledErrorVec_step_le {I_vol I_tr I_skel : Type*} [Fintype I_vol] [DecidableEq I_vol]
    [Fintype I_tr] [DecidableEq I_tr] [Fintype I_skel] [DecidableEq I_skel] [Nonempty I_skel]
    {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} {P : Matrix I_skel I_skel ℂ}
    (hT : T.PosDef) (hR : Function.Injective R.mulVec) (hP : P.PosDef)
    (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (l : EuclideanSpace ℂ I_vol) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ)
    (hε : 0 < pcgContractionFactor (galerkinImpedance T R) P k) {n : ℕ} (hn : 1 ≤ n)
    (i : Fin 2) :
    let ρ := richardsonContractionModulus A B R T α
    let ε := pcgContractionFactor (galerkinImpedance T R) P k
    (coupledErrorVec A B R T P l α k (n + 1)).ofLp i ≤
      ((coupledErrorMatrix ρ ε).toEuclideanLin (coupledErrorVec A B R T P l α k n)).ofLp i := by
  intro ρ ε
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  let L₀ := galerkinImpedance T R
  let seq := approxRichardsonSeq A B R T P l α k
  let pinf := exactPcgTarget A B R T P l α k
  set e0 := dualImpedanceNorm T ((seq (m + 1)).2 - (seq m).2)
  set ep := L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1)
  have he0_nonneg : 0 ≤ e0 := T⁻¹.energyNorm_nonneg _
  have hep_nonneg : 0 ≤ ep := L₀.energyNorm_nonneg _
  have hsqrt_id : Real.sqrt (ε * (1 + ε)) * Real.sqrt (1 + 1 / ε) = 1 + ε := by
    rw [← Real.sqrt_mul (by positivity)]
    have harg : ε * (1 + ε) * (1 + 1 / ε) = (1 + ε) ^ 2 := by
      calc ε * (1 + ε) * (1 + 1 / ε) = (1 + ε) * (ε * (1 + 1 / ε)) := by ring
        _ = (1 + ε) * (ε + 1) := by rw [mul_add, mul_one, mul_one_div_cancel hε.ne']
        _ = (1 + ε) ^ 2 := by ring
    rw [harg, Real.sqrt_sq (by linarith)]
  have hsqrt_id2 : ε * Real.sqrt (1 + 1 / ε) = Real.sqrt (ε * (1 + ε)) := by
    have hε_nonneg : 0 ≤ ε := hε.le
    calc ε * Real.sqrt (1 + 1 / ε)
        = Real.sqrt (ε ^ 2) * Real.sqrt (1 + 1 / ε) := by rw [Real.sqrt_sq hε_nonneg]
      _ = Real.sqrt (ε ^ 2 * (1 + 1 / ε)) := (Real.sqrt_mul (sq_nonneg ε) _).symm
      _ = Real.sqrt (ε * (ε * (1 + 1 / ε))) := by congr 1; ring
      _ = Real.sqrt (ε * (ε + 1)) := by rw [mul_add, mul_one, mul_one_div_cancel hε.ne']
      _ = Real.sqrt (ε * (1 + ε)) := by congr 1; ring
  have hrow : ∀ j : Fin 2, ((coupledErrorMatrix ρ ε).toEuclideanLin
      (coupledErrorVec A B R T P l α k (m + 1))).ofLp j =
      ∑ r : Fin 2, coupledErrorMatrix ρ ε j r *
        (coupledErrorVec A B R T P l α k (m + 1)).ofLp r := fun _ ↦ rfl
  fin_cases i
  · dsimp only
    rw [hrow, Fin.sum_univ_two]
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.succ_eq_add_one]
    change dualImpedanceNorm T ((seq (m + 1 + 1)).2 - (seq (m + 1)).2) ≤
      (ρ + 2 * ε) * e0 + 2 * Real.sqrt (ε * (1 + ε)) * (ep * Real.sqrt (1 + 1 / ε))
    have hdiff := approxRichardson_diff_bound hT hR hP haug hA_diss l hα0 k hn
    dsimp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hdiff
    change dualImpedanceNorm T ((seq (m + 1 + 1)).2 - (seq (m + 1)).2) ≤
      (ρ + 2 * α * ε) * e0 + 2 * α * (1 + ε) * ep at hdiff
    have hα_term1 : (ρ + 2 * α * ε) * e0 ≤ (ρ + 2 * ε) * e0 := by
      have h1 : 2 * α * ε ≤ 2 * ε := by nlinarith
      nlinarith
    have hα_term2 : 2 * α * (1 + ε) * ep ≤ 2 * (1 + ε) * ep := by
      have h1 : 2 * α * (1 + ε) ≤ 2 * (1 + ε) := by nlinarith
      nlinarith
    have hrewrite : 2 * Real.sqrt (ε * (1 + ε)) * (ep * Real.sqrt (1 + 1 / ε)) =
        2 * (1 + ε) * ep := by
      calc
        2 * Real.sqrt (ε * (1 + ε)) * (ep * Real.sqrt (1 + 1 / ε))
            = 2 * (Real.sqrt (ε * (1 + ε)) * Real.sqrt (1 + 1 / ε)) * ep := by ring
        _ = 2 * (1 + ε) * ep := by rw [hsqrt_id]
    linarith
  · dsimp only
    rw [hrow, Fin.sum_univ_two]
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.succ_eq_add_one]
    change L₀.energyNorm (pinf (m + 1 + 1) - (seq (m + 1 + 1)).1) * Real.sqrt (1 + 1 / ε) ≤
      2 * Real.sqrt (ε * (1 + ε)) * e0 + 2 * ε * (ep * Real.sqrt (1 + 1 / ε))
    have hpcg := pcg_error_step_bound hT hR hP haug hA_diss l α k hn
    dsimp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hpcg
    change L₀.energyNorm (pinf (m + 1 + 1) - (seq (m + 1 + 1)).1) ≤ ε * ep + ε * e0 at hpcg
    have hmul := mul_le_mul_of_nonneg_right hpcg (Real.sqrt_nonneg (1 + 1 / ε))
    have h1 : (ε * ep + ε * e0) * Real.sqrt (1 + 1 / ε) =
        Real.sqrt (ε * (1 + ε)) * e0 + ε * (ep * Real.sqrt (1 + 1 / ε)) := by
      calc
        (ε * ep + ε * e0) * Real.sqrt (1 + 1 / ε)
            = (ε * Real.sqrt (1 + 1 / ε)) * e0 + ε * (ep * Real.sqrt (1 + 1 / ε)) := by ring
        _ = Real.sqrt (ε * (1 + ε)) * e0 + ε * (ep * Real.sqrt (1 + 1 / ε)) := by rw [hsqrt_id2]
    have hle_a : Real.sqrt (ε * (1 + ε)) * e0 ≤ (2 * Real.sqrt (ε * (1 + ε))) * e0 := by
      have hX : 0 ≤ Real.sqrt (ε * (1 + ε)) * e0 :=
        mul_nonneg (Real.sqrt_nonneg _) he0_nonneg
      linarith
    have hle_b : ε * (ep * Real.sqrt (1 + 1 / ε)) ≤ (2 * ε) * (ep * Real.sqrt (1 + 1 / ε)) := by
      have hY : 0 ≤ ep * Real.sqrt (1 + 1 / ε) :=
        mul_nonneg hep_nonneg (Real.sqrt_nonneg _)
      nlinarith [hε.le, hY]
    calc L₀.energyNorm (pinf (m + 1 + 1) - (seq (m + 1 + 1)).1) * Real.sqrt (1 + 1 / ε)
        ≤ (ε * ep + ε * e0) * Real.sqrt (1 + 1 / ε) := hmul
      _ = Real.sqrt (ε * (1 + ε)) * e0 + ε * (ep * Real.sqrt (1 + 1 / ε)) := h1
      _ ≤ (2 * Real.sqrt (ε * (1 + ε))) * e0 + (2 * ε) * (ep * Real.sqrt (1 + 1 / ε)) :=
            add_le_add hle_a hle_b
      _ = 2 * Real.sqrt (ε * (1 + ε)) * e0 + 2 * ε * (ep * Real.sqrt (1 + 1 / ε)) := rfl

/-- Iterated matrix power inequality $\mathfrak{e}^{(m+1)} \le \mathfrak{R}^m \mathfrak{e}^{(1)}$
for all $m \in \mathbb{N}$. -/
theorem coupledErrorVec_le_pow {I_vol I_tr I_skel : Type*} [Fintype I_vol] [DecidableEq I_vol]
    [Fintype I_tr] [DecidableEq I_tr] [Fintype I_skel] [DecidableEq I_skel] [Nonempty I_skel]
    {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} {P : Matrix I_skel I_skel ℂ}
    (hT : T.PosDef) (hR : Function.Injective R.mulVec) (hP : P.PosDef)
    (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (l : EuclideanSpace ℂ I_vol) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ)
    (hε : 0 < pcgContractionFactor (galerkinImpedance T R) P k)
    (hρ : 0 ≤ richardsonContractionModulus A B R T α) (m : ℕ) (i : Fin 2) :
    let ρ := richardsonContractionModulus A B R T α
    let ε := pcgContractionFactor (galerkinImpedance T R) P k
    (coupledErrorVec A B R T P l α k (m + 1)).ofLp i ≤
      (((coupledErrorMatrix ρ ε) ^ m).toEuclideanLin
        (coupledErrorVec A B R T P l α k 1)).ofLp i := by
  intro ρ ε
  induction m generalizing i with
  | zero =>
    rw [pow_zero, toEuclideanLin_real_one_apply]
  | succ m ih =>
    have hstep := coupledErrorVec_step_le hT hR hP haug hA_diss l hα0 hα1 k hε
      (Nat.succ_le_succ (Nat.zero_le m)) i
    dsimp only at hstep
    have hmono : ((coupledErrorMatrix ρ ε).toEuclideanLin
        (coupledErrorVec A B R T P l α k (m + 1))).ofLp i ≤
        ((coupledErrorMatrix ρ ε).toEuclideanLin
          (((coupledErrorMatrix ρ ε) ^ m).toEuclideanLin
            (coupledErrorVec A B R T P l α k 1))).ofLp i := by
      have hentry : ∀ a b : Fin 2, 0 ≤ coupledErrorMatrix ρ ε a b := by
        intro a b
        fin_cases a <;> fin_cases b
        · change 0 ≤ ρ + 2 * ε; positivity
        · change 0 ≤ 2 * Real.sqrt (ε * (1 + ε)); positivity
        · change 0 ≤ 2 * Real.sqrt (ε * (1 + ε)); positivity
        · change 0 ≤ 2 * ε; positivity
      change ∑ j : Fin 2, coupledErrorMatrix ρ ε i j *
          (coupledErrorVec A B R T P l α k (m + 1)).ofLp j ≤
        ∑ j : Fin 2, coupledErrorMatrix ρ ε i j *
          (((coupledErrorMatrix ρ ε) ^ m).toEuclideanLin
            (coupledErrorVec A B R T P l α k 1)).ofLp j
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hentry i j)
    rw [pow_succ', toEuclideanLin_real_mul_apply]
    exact hstep.trans hmono

/-- Euclidean operator norm bound $\|\mathfrak{R}\mathbf{x}\|_2 \le \lambda_+ \|\mathbf{x}\|_2$
for the symmetric $2 \times 2$ recursion matrix $\mathfrak{R}$. -/
theorem coupledErrorMatrix_opNorm_le_lambdaMax {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(coupledErrorMatrix ρ ε).toEuclideanLin x‖ ≤
      coupledErrorMatrix_lambdaMax ρ ε * ‖x‖ := by
  let a := ρ + 2 * ε
  let b := 2 * Real.sqrt (ε * (1 + ε))
  let c := 2 * ε
  let lam := coupledErrorMatrix_lambdaMax ρ ε
  have hdisc_nonneg : 0 ≤ (ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε := by positivity
  have hlam_ge_a : a ≤ lam := by
    have hsq : ρ ^ 2 ≤ (ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε := by nlinarith
    have hsqrt : ρ ≤ Real.sqrt ((ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε) := by
      calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ0).symm
        _ ≤ Real.sqrt ((ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε) := Real.sqrt_le_sqrt hsq
    dsimp only [a, lam, coupledErrorMatrix_lambdaMax]
    linarith
  have hlam_nonneg : 0 ≤ lam := (by positivity : 0 ≤ a).trans hlam_ge_a
  have hb_sq : b ^ 2 = 4 * ε * (1 + ε) := by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hchar : (lam - a) * (lam - c) = b ^ 2 := by
    have hsqrt_sq : Real.sqrt ((ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε) ^ 2 =
        (ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε := Real.sq_sqrt hdisc_nonneg
    dsimp only [lam, a, c, coupledErrorMatrix_lambdaMax]
    rw [hb_sq]
    nlinarith
  let x0 := x.ofLp 0
  let x1 := x.ofLp 1
  have hnorm_x : ‖x‖ ^ 2 = x0 ^ 2 + x1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x0, x1, Real.norm_eq_abs, sq_abs]
  have hnorm_Rx : ‖(coupledErrorMatrix ρ ε).toEuclideanLin x‖ ^ 2 =
      (a * x0 + b * x1) ^ 2 + (b * x0 + c * x1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ((coupledErrorMatrix ρ ε).toEuclideanLin x).ofLp 0 = a * x0 + b * x1 := by
      change ∑ r : Fin 2, coupledErrorMatrix ρ ε 0 r * x.ofLp r = _
      simp [Fin.sum_univ_two, coupledErrorMatrix, a, b, x0, x1]
    have h1 : ((coupledErrorMatrix ρ ε).toEuclideanLin x).ofLp 1 = b * x0 + c * x1 := by
      change ∑ r : Fin 2, coupledErrorMatrix ρ ε 1 r * x.ofLp r = _
      simp [Fin.sum_univ_two, coupledErrorMatrix, b, c, x0, x1]
    rw [h0, h1]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq_bound : ‖(coupledErrorMatrix ρ ε).toEuclideanLin x‖ ^ 2 ≤ (lam * ‖x‖) ^ 2 := by
    rw [mul_pow, hnorm_x, hnorm_Rx]
    by_cases hlam_eq : lam = a
    · have hb0 : b = 0 := by
        have hb2 : b ^ 2 = 0 := by rw [← hchar, hlam_eq]; ring
        exact sq_eq_zero_iff.mp hb2
      have hca : c ≤ a := by dsimp only [a, c]; linarith
      have hc0 : 0 ≤ c := by positivity
      have ha0 : 0 ≤ a := by positivity
      have hca_sq : c ^ 2 ≤ a ^ 2 := by nlinarith
      have hterm1 : c ^ 2 * x1 ^ 2 ≤ a ^ 2 * x1 ^ 2 :=
        mul_le_mul_of_nonneg_right hca_sq (sq_nonneg x1)
      rw [hlam_eq, hb0]
      nlinarith
    · have hlam_gt : 0 < lam - a := sub_pos.mpr (lt_of_le_of_ne hlam_ge_a (Ne.symm hlam_eq))
      have hac_nonneg : 0 ≤ a + c := by positivity
      have hsos : 0 ≤ (a + c) * ((lam - a) * x0 - b * x1) ^ 2 :=
        mul_nonneg hac_nonneg (sq_nonneg _)
      have hid : (lam - a) * (lam ^ 2 * (x0 ^ 2 + x1 ^ 2) -
          ((a * x0 + b * x1) ^ 2 + (b * x0 + c * x1) ^ 2)) =
          (a + c) * ((lam - a) * x0 - b * x1) ^ 2 := by
        have h1 : lam ^ 2 - a ^ 2 - b ^ 2 = (lam - a) * (a + c) := by
          calc lam ^ 2 - a ^ 2 - b ^ 2
              = lam ^ 2 - a ^ 2 - (lam - a) * (lam - c) := by rw [← hchar]
            _ = (lam - a) * (a + c) := by ring
        have h2 : lam ^ 2 - b ^ 2 - c ^ 2 = (lam - c) * (a + c) := by
          calc lam ^ 2 - b ^ 2 - c ^ 2
              = lam ^ 2 - (lam - a) * (lam - c) - c ^ 2 := by rw [← hchar]
            _ = (lam - c) * (a + c) := by ring
        calc
          (lam - a) * (lam ^ 2 * (x0 ^ 2 + x1 ^ 2) -
              ((a * x0 + b * x1) ^ 2 + (b * x0 + c * x1) ^ 2))
              = (lam - a) * ((lam ^ 2 - a ^ 2 - b ^ 2) * x0 ^ 2 -
                  2 * b * (a + c) * x0 * x1 +
                  (lam ^ 2 - b ^ 2 - c ^ 2) * x1 ^ 2) := by ring
          _ = (lam - a) * (((lam - a) * (a + c)) * x0 ^ 2 -
                  2 * b * (a + c) * x0 * x1 +
                  ((lam - c) * (a + c)) * x1 ^ 2) := by rw [h1, h2]
          _ = (a + c) * ((lam - a) ^ 2 * x0 ^ 2 - 2 * b * (lam - a) * x0 * x1 +
                  ((lam - a) * (lam - c)) * x1 ^ 2) := by ring
          _ = (a + c) * ((lam - a) * x0 - b * x1) ^ 2 := by rw [hchar]; ring
      have hdiff_nonneg : 0 ≤ lam ^ 2 * (x0 ^ 2 + x1 ^ 2) -
          ((a * x0 + b * x1) ^ 2 + (b * x0 + c * x1) ^ 2) :=
        nonneg_of_mul_nonneg_right (hid ▸ hsos) hlam_gt
      linarith
  have h1 : 0 ≤ ‖(coupledErrorMatrix ρ ε).toEuclideanLin x‖ := norm_nonneg _
  have h2 : 0 ≤ lam * ‖x‖ := mul_nonneg hlam_nonneg (norm_nonneg x)
  nlinarith

/-- Explicit upper bound $\lambda_+ \le \rho + 4\epsilon + 2\sqrt{\epsilon}$ and operator norm
bound $\|\mathfrak{R}\| \le \rho + 4\epsilon + 2\sqrt{\epsilon}$. -/
theorem coupledErrorMatrix_opNorm_le {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) (hε : 0 ≤ ε) :
    coupledErrorMatrix_lambdaMax ρ ε ≤ ρ + 4 * ε + 2 * Real.sqrt ε ∧
      ‖coupledErrorMatrix ρ ε‖ ≤ ρ + 4 * ε + 2 * Real.sqrt ε := by
  have hlam_le : coupledErrorMatrix_lambdaMax ρ ε ≤ ρ + 4 * ε + 2 * Real.sqrt ε := by
    have hsq : (ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε ≤ (ρ + 4 * ε + 4 * Real.sqrt ε) ^ 2 := by
      have hsqrt_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
      have h1 : (ρ + 4 * ε + 4 * Real.sqrt ε) ^ 2 =
          (ρ + 4 * ε) ^ 2 + 8 * (ρ + 4 * ε) * Real.sqrt ε + 16 * ε := by
        linear_combination 16 * hsqrt_sq
      have h2 : 0 ≤ 8 * (ρ + 4 * ε) * Real.sqrt ε := by positivity
      have h3 : 8 * (2 - ρ) * ε ≤ 16 * ε := by nlinarith
      linarith
    have hsqrt : Real.sqrt ((ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε) ≤
        ρ + 4 * ε + 4 * Real.sqrt ε := by
      calc Real.sqrt ((ρ + 4 * ε) ^ 2 + 8 * (2 - ρ) * ε)
          ≤ Real.sqrt ((ρ + 4 * ε + 4 * Real.sqrt ε) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ρ + 4 * ε + 4 * Real.sqrt ε := Real.sqrt_sq (by positivity)
    dsimp only [coupledErrorMatrix_lambdaMax]
    linarith
  have hop : ‖coupledErrorMatrix ρ ε‖ ≤ ρ + 4 * ε + 2 * Real.sqrt ε := by
    rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro x
    exact (coupledErrorMatrix_opNorm_le_lambdaMax hρ0 hρ2 hε x).trans
      (mul_le_mul_of_nonneg_right hlam_le (norm_nonneg x))
  exact ⟨hlam_le, hop⟩

end CoupledSystem

section ConvergenceTheorems

variable {I_vol I_tr I_skel : Type*} [Fintype I_vol] [DecidableEq I_vol]
  [Fintype I_tr] [DecidableEq I_tr] [Fintype I_skel] [DecidableEq I_skel]

private lemma exists_dualImpedanceNorm_le_smul_inv_bound
    {T M : Matrix I_tr I_tr ℂ} (hT : T.PosDef) (hM_unit : IsUnit M) {α : ℝ} (hα0 : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℂ I_tr,
      dualImpedanceNorm T v ≤ C * dualImpedanceNorm T (((α : ℂ) • M).toEuclideanLin v) := by
  obtain ⟨MinvOp, hMinv⟩ :
      ∃ MinvOp : Matrix I_tr I_tr ℂ, MinvOp = ((α : ℂ))⁻¹ • M⁻¹ := ⟨_, rfl⟩
  let f : EuclideanSpace ℂ I_tr → ℝ := fun z ↦
    dualImpedanceNorm T (MinvOp.toEuclideanLin z) / dualImpedanceNorm T z
  have hC_bdd : BddAbove (f '' {z | z ≠ 0}) := by
    obtain ⟨ST, hST_herm, hST_sq⟩ :
        ∃ ST : Matrix I_tr I_tr ℂ, ST.IsHermitian ∧ ST * ST = T :=
      ⟨CFC.sqrt T, by simpa using (CFC.sqrt_nonneg T).1,
        by rw [← sq, CFC.sq_sqrt T hT.posSemidef.nonneg]⟩
    have hST_unit : IsUnit ST := isUnit_iff_exists_inv.mpr ⟨ST * T⁻¹, by
      rw [← Matrix.mul_assoc, hST_sq,
        Matrix.mul_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT.isUnit)]⟩
    have hTinv_sqrt : ST⁻¹ * ST⁻¹ = T⁻¹ := by
      refine (Matrix.inv_eq_left_inv ?_).symm
      calc (ST⁻¹ * ST⁻¹) * T = (ST⁻¹ * ST⁻¹) * (ST * ST) := by rw [hST_sq]
        _ = ST⁻¹ * ((ST⁻¹ * ST) * ST) := by simp only [Matrix.mul_assoc]
        _ = ST⁻¹ * (1 * ST) := by
              rw [Matrix.nonsing_inv_mul ST (ST.isUnit_iff_isUnit_det.mp hST_unit)]
        _ = ST⁻¹ * ST := by rw [Matrix.one_mul]
        _ = 1 := Matrix.nonsing_inv_mul ST (ST.isUnit_iff_isUnit_det.mp hST_unit)
    have hnorm_STinv : ∀ z : EuclideanSpace ℂ I_tr,
        dualImpedanceNorm T z = ‖ST⁻¹.toEuclideanLin z‖ := by
      intro z
      rw [dualImpedanceNorm_def, Matrix.energyNorm_def, ← hTinv_sqrt, toEuclideanLin_mul_apply,
        inner_toEuclideanLin_conjTranspose]
      have hSTinv_herm : (ST⁻¹)ᴴ = ST⁻¹ := by
        rw [Matrix.conjTranspose_nonsing_inv, hST_herm.eq]
      rw [hSTinv_herm, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
      norm_cast
      exact Real.sqrt_sq (norm_nonneg _)
    refine ⟨‖ST⁻¹ * MinvOp * ST‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_pos : 0 < dualImpedanceNorm T z := by
      have hne : dualImpedanceNorm T z ≠ 0 := by
        rwa [dualImpedanceNorm_def, ne_eq, Matrix.energyNorm_eq_zero_iff hT.inv]
      exact lt_of_le_of_ne (T⁻¹.energyNorm_nonneg z) hne.symm
    change dualImpedanceNorm T (MinvOp.toEuclideanLin z) / dualImpedanceNorm T z ≤ _
    rw [div_le_iff₀ hz_pos, hnorm_STinv, hnorm_STinv]
    have hconj : ST⁻¹.toEuclideanLin (MinvOp.toEuclideanLin z) =
        (ST⁻¹ * MinvOp * ST).toEuclideanLin (ST⁻¹.toEuclideanLin z) := by
      calc ST⁻¹.toEuclideanLin (MinvOp.toEuclideanLin z)
          = (ST⁻¹ * MinvOp).toEuclideanLin z := (toEuclideanLin_mul_apply _ _ z).symm
        _ = ((ST⁻¹ * MinvOp) * 1).toEuclideanLin z := by rw [Matrix.mul_one]
        _ = ((ST⁻¹ * MinvOp) * (ST * ST⁻¹)).toEuclideanLin z := by
              rw [Matrix.mul_nonsing_inv ST (ST.isUnit_iff_isUnit_det.mp hST_unit)]
        _ = ((ST⁻¹ * MinvOp * ST) * ST⁻¹).toEuclideanLin z := by simp only [Matrix.mul_assoc]
        _ = (ST⁻¹ * MinvOp * ST).toEuclideanLin (ST⁻¹.toEuclideanLin z) :=
              toEuclideanLin_mul_apply _ _ z
    rw [hconj]
    exact (ST⁻¹ * MinvOp * ST).l2_opNorm_mulVec (ST⁻¹.toEuclideanLin z)
  let C := sSup (f '' {z | z ≠ 0})
  have hC_nonneg : 0 ≤ C := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨z, _, rfl⟩
    exact div_nonneg (T⁻¹.energyNorm_nonneg _) (T⁻¹.energyNorm_nonneg _)
  refine ⟨C, hC_nonneg, fun v ↦ ?_⟩
  have hv_eq : MinvOp.toEuclideanLin (((α : ℂ) • M).toEuclideanLin v) = v := by
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    rw [hMinv, toEuclideanLin_smul_apply, toEuclideanLin_smul_apply, map_smul, smul_smul,
      inv_mul_cancel₀ hα_ne, one_smul, toEuclideanLin_inv_cancel hM_unit]
  conv_lhs => rw [← hv_eq]
  set w := ((α : ℂ) • M).toEuclideanLin v
  by_cases hw : w = 0
  · simp [hw, dualImpedanceNorm_def]
  · have hw_pos : 0 < dualImpedanceNorm T w := by
      have hne : dualImpedanceNorm T w ≠ 0 := by
        rwa [dualImpedanceNorm_def, ne_eq, Matrix.energyNorm_eq_zero_iff hT.inv]
      exact lt_of_le_of_ne (T⁻¹.energyNorm_nonneg w) hne.symm
    have hle : f w ≤ C := le_csSup hC_bdd ⟨w, hw, rfl⟩
    change dualImpedanceNorm T (MinvOp.toEuclideanLin w) ≤ C * dualImpedanceNorm T w
    exact (div_le_iff₀ hw_pos).mp hle

private lemma dualImpedanceNorm_sub_limit_le_of_cauchy
    {T : Matrix I_tr I_tr ℂ} (hT : T.PosDef)
    (q : ℕ → EuclideanSpace ℂ I_tr) (q_inf : EuclideanSpace ℂ I_tr)
    (hq_tendsto : Filter.Tendsto (fun m ↦ dualImpedanceNorm T (q m - q_inf)) Filter.atTop (nhds 0))
    {n : ℕ} {B : ℝ} (hB : ∀ m : ℕ, n ≤ m → dualImpedanceNorm T (q m - q n) ≤ B) :
    dualImpedanceNorm T (q n - q_inf) ≤ B := by
  have hlim_dist : Filter.Tendsto
      (fun m ↦ dualImpedanceNorm T (q n - q m))
      Filter.atTop (nhds (dualImpedanceNorm T (q n - q_inf))) := by
    rw [Metric.tendsto_nhds] at hq_tendsto ⊢
    intro δ hδ_pos
    filter_upwards [hq_tendsto δ hδ_pos] with m hm
    rw [Real.dist_eq, sub_zero, abs_lt] at hm
    have htri1 : dualImpedanceNorm T (q n - q m) ≤
        dualImpedanceNorm T (q n - q_inf) + dualImpedanceNorm T (q m - q_inf) := by
      have hsp : q n - q m = (q n - q_inf) - (q m - q_inf) := by abel
      rw [hsp, sub_eq_add_neg, dualImpedanceNorm_def]
      exact (T⁻¹.energyNorm_add_le hT.inv _ _).trans (by rw [Matrix.energyNorm_neg]; rfl)
    have htri2 : dualImpedanceNorm T (q n - q_inf) ≤
        dualImpedanceNorm T (q n - q m) + dualImpedanceNorm T (q m - q_inf) := by
      have hsp : q n - q_inf = (q n - q m) + (q m - q_inf) := by abel
      rw [hsp, dualImpedanceNorm_def]
      exact T⁻¹.energyNorm_add_le hT.inv _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hlim_shift : Filter.Tendsto
      (fun d ↦ dualImpedanceNorm T (q n - q (n + d)))
      Filter.atTop (nhds (dualImpedanceNorm T (q n - q_inf))) := by
    have h1 := (Filter.tendsto_add_atTop_iff_nat n).mpr hlim_dist
    simpa [Nat.add_comm] using h1
  refine le_of_tendsto' hlim_shift fun d ↦ ?_
  have hsym : dualImpedanceNorm T (q n - q (n + d)) =
      dualImpedanceNorm T (q (n + d) - q n) := by
    rw [← neg_sub (q (n + d)), dualImpedanceNorm_def, Matrix.energyNorm_neg,
      ← dualImpedanceNorm_def]
  rw [hsym]
  exact hB (n + d) (Nat.le_add_right n d)

/-- **Lemma 7.1 (Zero-consistency-error convergence under $|\mathfrak{R}| < 1$)**:
when $\|\mathfrak{R}\| < 1$, the approximate Richardson iterates $\tilde{\mathbf{q}}^{(n)}$ with
PCG recycling converge in the $T^{-1}$-norm to the exact skeleton solution
$\mathbf{q}^{(\infty)} = (I + \Pi S)^{-1}\mathbf{g}$ without consistency error, and satisfy
$\|\tilde{\mathbf{q}}^{(n)} - \mathbf{q}^{(\infty)}\|_{T^{-1}} \le
\frac{\|\mathfrak{e}^{(1)}\|}{1 - \|\mathfrak{R}\|} \|\mathfrak{R}\|^{n-1}$ for all $n \ge 1$. -/
theorem approxRichardson_converges_of_opNorm_lt_one [Nonempty I_tr] [Nonempty I_skel]
    {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} {P : Matrix I_skel I_skel ℂ}
    (hT : T.PosDef) (hB_inj : Function.Injective Bᴴ.mulVec)
    (hR : Function.Injective R.mulVec) (hP : P.PosDef)
    (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (hA_uniq : ∀ u : EuclideanSpace ℂ I_vol,
      B.toEuclideanLin u ∈ LinearMap.range R.toEuclideanLin →
      (∀ v : EuclideanSpace ℂ I_vol,
        B.toEuclideanLin v ∈ LinearMap.range R.toEuclideanLin →
        ⟪v, A.toEuclideanLin u⟫_ℂ = 0) → u = 0)
    (l : EuclideanSpace ℂ I_vol) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ)
    (hε : 0 < pcgContractionFactor (galerkinImpedance T R) P k)
    (hR_lt : ‖coupledErrorMatrix (richardsonContractionModulus A B R T α)
      (pcgContractionFactor (galerkinImpedance T R) P k)‖ < 1) :
    let L₀ := galerkinImpedance T R
    let ε := pcgContractionFactor L₀ P k
    let ρ := richardsonContractionModulus A B R T α
    let Rmat := coupledErrorMatrix ρ ε
    let seq := approxRichardsonSeq A B R T P l α k
    let pinf := exactPcgTarget A B R T P l α k
    let e1 := coupledErrorVec A B R T P l α k 1
    let q_inf := (1 + exchangeOp T R * scatteringOp A B T)⁻¹.toEuclideanLin (skeletonRhs A B T l)
    (∀ {n : ℕ}, 1 ≤ n →
      dualImpedanceNorm T ((seq n).2 - q_inf) ≤
        ‖e1‖ * ‖Rmat‖ ^ (n - 1) / (1 - ‖Rmat‖)) ∧
    Filter.Tendsto (fun n ↦ dualImpedanceNorm T ((seq n).2 - q_inf)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n ↦ L₀.energyNorm (pinf n - (seq n).1)) Filter.atTop (nhds 0) := by
  intro L₀ ε ρ Rmat seq pinf e1 q_inf
  have hρ_bounds := richardsonContractionModulus_le_sqrt hT hR haug hA_diss hα0 hα1
  have hρ0 : 0 ≤ ρ := hρ_bounds.1
  have hR_nonneg : 0 ≤ ‖Rmat‖ := norm_nonneg Rmat
  have h1mR_pos : 0 < 1 - ‖Rmat‖ := sub_pos.mpr hR_lt
  have he_norm_le : ∀ m : ℕ, ‖coupledErrorVec A B R T P l α k (m + 1)‖ ≤ ‖e1‖ * ‖Rmat‖ ^ m := by
    intro m
    have hcomp := coupledErrorVec_le_pow hT hR hP haug hA_diss l hα0.le hα1.le k hε hρ0 m
    dsimp only at hcomp
    have hvec_le : ‖coupledErrorVec A B R T P l α k (m + 1)‖ ≤
        ‖(Rmat ^ m).toEuclideanLin e1‖ := by
      have hsq : ‖coupledErrorVec A B R T P l α k (m + 1)‖ ^ 2 ≤
          ‖(Rmat ^ m).toEuclideanLin e1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 := coupledErrorVec_nonneg A B R T P l α k (m + 1) 0
        have h1 := coupledErrorVec_nonneg A B R T P l α k (m + 1) 1
        have hle0 := hcomp 0
        have hle1 := hcomp 1
        nlinarith
      nlinarith [norm_nonneg (coupledErrorVec A B R T P l α k (m + 1)),
        norm_nonneg ((Rmat ^ m).toEuclideanLin e1)]
    have hop_pow : ‖(Rmat ^ m).toEuclideanLin e1‖ ≤ ‖Rmat‖ ^ m * ‖e1‖ :=
      ((Rmat ^ m).l2_opNorm_mulVec e1).trans
        (mul_le_mul_of_nonneg_right (norm_pow_le Rmat m) (norm_nonneg e1))
    linarith [show ‖Rmat‖ ^ m * ‖e1‖ = ‖e1‖ * ‖Rmat‖ ^ m by ring]
  have hstep_q : ∀ m : ℕ,
      dualImpedanceNorm T ((seq (m + 1)).2 - (seq m).2) ≤ ‖e1‖ * ‖Rmat‖ ^ m := by
    intro m
    have hcomp0 : dualImpedanceNorm T ((seq (m + 1)).2 - (seq m).2) ≤
        ‖coupledErrorVec A B R T P l α k (m + 1)‖ := by
      have h0 : (coupledErrorVec A B R T P l α k (m + 1)).ofLp 0 =
          dualImpedanceNorm T ((seq (m + 1)).2 - (seq m).2) := by
        simp [coupledErrorVec, seq]
      rw [← h0]
      exact (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (coupledErrorVec A B R T P l α k (m + 1)) 0)
    exact hcomp0.trans (he_norm_le m)
  have hstep_p : ∀ m : ℕ,
      L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1) * Real.sqrt (1 + 1 / ε) ≤
        ‖e1‖ * ‖Rmat‖ ^ m := by
    intro m
    have hcomp1 : L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1) * Real.sqrt (1 + 1 / ε) ≤
        ‖coupledErrorVec A B R T P l α k (m + 1)‖ := by
      have h1 : (coupledErrorVec A B R T P l α k (m + 1)).ofLp 1 =
          L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1) * Real.sqrt (1 + 1 / ε) := by
        simp [coupledErrorVec, L₀, ε, seq, pinf]
      rw [← h1]
      exact (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (coupledErrorVec A B R T P l α k (m + 1)) 1)
    exact hcomp1.trans (he_norm_le m)
  have htelescoping_partial : ∀ n d : ℕ,
      dualImpedanceNorm T ((seq (n + d)).2 - (seq n).2) ≤
        ‖e1‖ * (‖Rmat‖ ^ n - ‖Rmat‖ ^ (n + d)) / (1 - ‖Rmat‖) := by
    intro n d
    induction d with
    | zero =>
      simp [dualImpedanceNorm_def, Matrix.energyNorm_zero_right]
    | succ d ih =>
      have htri : dualImpedanceNorm T ((seq (n + (d + 1))).2 - (seq n).2) ≤
          dualImpedanceNorm T ((seq (n + d)).2 - (seq n).2) +
            dualImpedanceNorm T ((seq (n + (d + 1))).2 - (seq (n + d)).2) := by
        have hsplit : (seq (n + (d + 1))).2 - (seq n).2 =
            ((seq (n + d)).2 - (seq n).2) +
              ((seq (n + (d + 1))).2 - (seq (n + d)).2) := by abel
        rw [dualImpedanceNorm_def, hsplit]
        exact T⁻¹.energyNorm_add_le hT.inv _ _
      have hlast : dualImpedanceNorm T ((seq (n + (d + 1))).2 - (seq (n + d)).2) ≤
          ‖e1‖ * ‖Rmat‖ ^ (n + d) := by
        rw [← Nat.add_assoc]
        exact hstep_q (n + d)
      have hid : ‖e1‖ * (‖Rmat‖ ^ n - ‖Rmat‖ ^ (n + d)) / (1 - ‖Rmat‖) +
          ‖e1‖ * ‖Rmat‖ ^ (n + d) =
          ‖e1‖ * (‖Rmat‖ ^ n - ‖Rmat‖ ^ (n + (d + 1))) / (1 - ‖Rmat‖) := by
        rw [div_add' _ _ _ h1mR_pos.ne']
        congr 1
        have hpow : ‖Rmat‖ ^ (n + (d + 1)) = ‖Rmat‖ ^ (n + d) * ‖Rmat‖ := by
          rw [← Nat.add_assoc, pow_succ]
        linear_combination -‖e1‖ * hpow
      linarith
  have htelescoping : ∀ n m : ℕ, 1 ≤ n → n ≤ m →
      dualImpedanceNorm T ((seq m).2 - (seq n).2) ≤
        ‖e1‖ * ‖Rmat‖ ^ (n - 1) / (1 - ‖Rmat‖) := by
    intro n m hn hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    refine (htelescoping_partial n d).trans ?_
    refine div_le_div_of_nonneg_right ?_ h1mR_pos.le
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg e1)
    have hpow_mono : ‖Rmat‖ ^ n ≤ ‖Rmat‖ ^ (n - 1) :=
      pow_le_pow_of_le_one hR_nonneg hR_lt.le (Nat.sub_le n 1)
    linarith [pow_nonneg hR_nonneg (n + d)]
  have hpow_tendsto : Filter.Tendsto (fun m : ℕ ↦ ‖e1‖ * ‖Rmat‖ ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hR_nonneg hR_lt).const_mul ‖e1‖
  have hp_tendsto : Filter.Tendsto
      (fun n ↦ L₀.energyNorm (pinf n - (seq n).1)) Filter.atTop (nhds 0) := by
    have hsqrt_pos : 0 < Real.sqrt (1 + 1 / ε) := Real.sqrt_pos.mpr (by positivity)
    have hscaled : Filter.Tendsto
        (fun m : ℕ ↦ L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1) * Real.sqrt (1 + 1 / ε))
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun m ↦ mul_nonneg (L₀.energyNorm_nonneg _) hsqrt_pos.le)
        hstep_p hpow_tendsto
    have hdiv : Filter.Tendsto
        (fun m : ℕ ↦ L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1))
        Filter.atTop (nhds 0) := by
      have heq : (fun m : ℕ ↦ L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1)) =
          (fun m : ℕ ↦ (L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1) *
            Real.sqrt (1 + 1 / ε)) / Real.sqrt (1 + 1 / ε)) := by
        ext m; rw [mul_div_cancel_right₀ _ hsqrt_pos.ne']
      rw [heq]
      simpa using hscaled.div_const (Real.sqrt (1 + 1 / ε))
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hdiv
  let M : Matrix I_tr I_tr ℂ := 1 + exchangeOp T R * scatteringOp A B T
  have hM_unit : IsUnit M := (coercivity_skeleton_operator hT hB_inj hR haug hA_diss hA_uniq).1
  have hq_inf_eq : M.toEuclideanLin q_inf = skeletonRhs A B T l :=
    toEuclideanLin_mul_inv_cancel hM_unit (skeletonRhs A B T l)
  have hres_id : ∀ m : ℕ,
      ((α : ℂ) • M).toEuclideanLin ((seq m).2 - q_inf) =
        ((seq m).2 - (seq (m + 1)).2) -
          ((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin ((seq (m + 1)).1 - pinf (m + 1)) := by
    intro m
    have hrec := approxRichardsonSeq_rearranged A B R T P l α k m
    dsimp only at hrec
    have h1 : (seq m).2 - ((1 - (α : ℂ)) • (1 : Matrix I_tr I_tr ℂ) -
        (α : ℂ) • (exchangeOp T R * scatteringOp A B T)).toEuclideanLin (seq m).2 =
        (α : ℂ) • M.toEuclideanLin (seq m).2 := by
      simp only [M, toEuclideanLin_sub_apply, toEuclideanLin_add_apply, toEuclideanLin_smul_apply,
        toEuclideanLin_one_apply, sub_smul, one_smul, smul_add]
      abel_nf
    rw [toEuclideanLin_smul_apply, map_sub, hq_inf_eq, smul_sub, ← h1, hrec]
    abel
  obtain ⟨C, hC_nonneg, hC_bound⟩ := exists_dualImpedanceNorm_le_smul_inv_bound hT hM_unit hα0
  have hq_tendsto : Filter.Tendsto
      (fun m ↦ dualImpedanceNorm T ((seq m).2 - q_inf)) Filter.atTop (nhds 0) := by
    have hupper : ∀ m : ℕ, dualImpedanceNorm T ((seq m).2 - q_inf) ≤
        C * (‖e1‖ * ‖Rmat‖ ^ m +
          2 * α * (L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1))) := by
      intro m
      refine (hC_bound ((seq m).2 - q_inf)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
      rw [hres_id m, dualImpedanceNorm_def, sub_eq_add_neg]
      have htri := T⁻¹.energyNorm_add_le hT.inv ((seq m).2 - (seq (m + 1)).2)
        (-(((2 : ℂ) * (α : ℂ)) • (T * R).toEuclideanLin ((seq (m + 1)).1 - pinf (m + 1))))
      rw [Matrix.energyNorm_neg, T⁻¹.energyNorm_smul hT.inv, ← dualImpedanceNorm_def,
        ← dualImpedanceNorm_def, ← dualImpedanceNorm_def,
        dualImpedanceNorm_TR_eq_galerkinImpedance_energyNorm hT R] at htri
      have hnorm_2α : ‖(2 : ℂ) * (α : ℂ)‖ = 2 * α := by
        rw [show (2 : ℂ) * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      rw [hnorm_2α] at htri
      have hsym_q : dualImpedanceNorm T ((seq m).2 - (seq (m + 1)).2) =
          dualImpedanceNorm T ((seq (m + 1)).2 - (seq m).2) := by
        rw [← neg_sub (seq (m + 1)).2, dualImpedanceNorm_def, Matrix.energyNorm_neg,
          ← dualImpedanceNorm_def]
      have hsym_p : L₀.energyNorm ((seq (m + 1)).1 - pinf (m + 1)) =
          L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1) := by
        rw [← neg_sub (pinf (m + 1)), Matrix.energyNorm_neg]
      rw [hsym_q, hsym_p] at htri
      rw [← dualImpedanceNorm_def]
      linarith [hstep_q m]
    have hp_shift : Filter.Tendsto
        (fun m ↦ L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1)) Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr hp_tendsto
    have hrhs_tendsto : Filter.Tendsto
        (fun m ↦ C * (‖e1‖ * ‖Rmat‖ ^ m +
          2 * α * (L₀.energyNorm (pinf (m + 1) - (seq (m + 1)).1))))
        Filter.atTop (nhds 0) := by
      simpa using (hpow_tendsto.add (hp_shift.const_mul (2 * α))).const_mul C
    exact squeeze_zero (fun m ↦ T⁻¹.energyNorm_nonneg _) hupper hrhs_tendsto
  exact ⟨fun {n} hn ↦ dualImpedanceNorm_sub_limit_le_of_cauchy hT (fun m ↦ (seq m).2) q_inf
    hq_tendsto (fun m hnm ↦ htelescoping n m hn hnm), hq_tendsto, hp_tendsto⟩

/-- **PCG iteration threshold (Section 7, Eq. (29))**: when
$\epsilon < (\alpha(1-\alpha)\gamma_h^2 / 8)^2$, we have $\rho + 4\sqrt{\epsilon} < 1$ and
$\|\mathfrak{R}\| \le \rho + 4\epsilon + 2\sqrt{\epsilon} \le \rho + 4\sqrt{\epsilon} < 1$. -/
theorem pcg_threshold_implies_rate_lt_one [Nonempty I_tr]
    {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ}
    (hT : T.PosDef) (hR : Function.Injective R.mulVec) (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 ≤ ε)
    (hε_lt : ε < (α * (1 - α) * (skeletonInfSup A B R T) ^ 2 / 8) ^ 2) :
    let ρ := richardsonContractionModulus A B R T α
    ρ + 4 * Real.sqrt ε < 1 ∧
      ‖coupledErrorMatrix ρ ε‖ ≤ ρ + 4 * ε + 2 * Real.sqrt ε ∧
      ρ + 4 * ε + 2 * Real.sqrt ε ≤ ρ + 4 * Real.sqrt ε := by
  intro ρ
  have hρ := richardsonContractionModulus_le_sqrt hT hR haug hA_diss hα0 hα1
  set γ := skeletonInfSup A B R T
  have hγ_nonneg : 0 ≤ γ := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨z, _, rfl⟩
    exact div_nonneg (T⁻¹.energyNorm_nonneg _) (T⁻¹.energyNorm_nonneg _)
  have hterm_nonneg : 0 ≤ α * (1 - α) * γ ^ 2 / 8 := by positivity
  have hterm_pos : 0 < α * (1 - α) * γ ^ 2 / 8 := by
    refine lt_of_le_of_ne hterm_nonneg fun h0 ↦ ?_
    rw [← h0, zero_pow two_ne_zero] at hε_lt
    linarith
  have hsqrt_lt : Real.sqrt ε < α * (1 - α) * γ ^ 2 / 8 :=
    (Real.sqrt_lt' hterm_pos).mpr hε_lt
  have hrate_lt : ρ + 4 * Real.sqrt ε < 1 := by
    linarith [hρ.2.1, hρ.2.2]
  have hρ2 : ρ ≤ 2 := by
    have hsqrt_le_one : Real.sqrt (1 - α * (1 - α) * γ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨zero_le_one, ?_⟩
      have hpos : 0 ≤ α * (1 - α) * γ ^ 2 := by positivity
      linarith
    linarith [hρ.2.1]
  have hop := (coupledErrorMatrix_opNorm_le hρ.1 hρ2 hε0).2
  have h4ε : 4 * ε + 2 * Real.sqrt ε ≤ 4 * Real.sqrt ε := by
    have h4s_lt : 4 * Real.sqrt ε < 1 := by linarith [hρ.1]
    have h2s_le : 2 * Real.sqrt ε ≤ 1 := by linarith
    have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
    have hprod : (2 * Real.sqrt ε) * (2 * Real.sqrt ε) ≤ 1 * (2 * Real.sqrt ε) :=
      mul_le_mul_of_nonneg_right h2s_le (by positivity)
    linarith [show (2 * Real.sqrt ε) * (2 * Real.sqrt ε) = 4 * ε by linear_combination 4 * hsq]
  exact ⟨hrate_lt, hop, by linarith⟩

/-- **Lemma 7.2 (Geometric convergence rate under PCG truncation threshold)**:
if $k$ is chosen so that $0 < \epsilon < (\alpha(1-\alpha)\gamma_h^2 / 8)^2$, then
$\rho + 4\sqrt{\epsilon} < 1$, the approximate Richardson iterates $\tilde{\mathbf{q}}^{(n)}$
converge to the exact skeleton solution $\mathbf{q}^{(\infty)}$ without consistency error, and
$\|\tilde{\mathbf{q}}^{(n)} - \mathbf{q}^{(\infty)}\|_{T^{-1}} \le
\frac{\|\mathfrak{e}^{(1)}\|}{1 - (\rho + 4\sqrt{\epsilon})} (\rho + 4\sqrt{\epsilon})^{n-1}$
for all $n \ge 1$. -/
theorem approxRichardson_geometric_rate_of_pcg_threshold [Nonempty I_tr] [Nonempty I_skel]
    {A : Matrix I_vol I_vol ℂ} {B : Matrix I_tr I_vol ℂ}
    {R : Matrix I_tr I_skel ℂ} {T : Matrix I_tr I_tr ℂ} {P : Matrix I_skel I_skel ℂ}
    (hT : T.PosDef) (hB_inj : Function.Injective Bᴴ.mulVec)
    (hR : Function.Injective R.mulVec) (hP : P.PosDef)
    (haug : IsUnit (augmentedVolumeOp A B T))
    (hA_diss : ∀ u : EuclideanSpace ℂ I_vol, RCLike.im ⟪u, A.toEuclideanLin u⟫_ℂ ≤ 0)
    (hA_uniq : ∀ u : EuclideanSpace ℂ I_vol,
      B.toEuclideanLin u ∈ LinearMap.range R.toEuclideanLin →
      (∀ v : EuclideanSpace ℂ I_vol,
        B.toEuclideanLin v ∈ LinearMap.range R.toEuclideanLin →
        ⟪v, A.toEuclideanLin u⟫_ℂ = 0) → u = 0)
    (l : EuclideanSpace ℂ I_vol) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ)
    (hε0 : 0 < pcgContractionFactor (galerkinImpedance T R) P k)
    (hε_lt : pcgContractionFactor (galerkinImpedance T R) P k <
      (α * (1 - α) * (skeletonInfSup A B R T) ^ 2 / 8) ^ 2) :
    let L₀ := galerkinImpedance T R
    let ε := pcgContractionFactor L₀ P k
    let ρ := richardsonContractionModulus A B R T α
    let r := ρ + 4 * Real.sqrt ε
    let seq := approxRichardsonSeq A B R T P l α k
    let e1 := coupledErrorVec A B R T P l α k 1
    let q_inf := (1 + exchangeOp T R * scatteringOp A B T)⁻¹.toEuclideanLin (skeletonRhs A B T l)
    r < 1 ∧
      (∀ {n : ℕ}, 1 ≤ n →
        dualImpedanceNorm T ((seq n).2 - q_inf) ≤ ‖e1‖ * r ^ (n - 1) / (1 - r)) ∧
      Filter.Tendsto (fun n ↦ dualImpedanceNorm T ((seq n).2 - q_inf)) Filter.atTop (nhds 0) := by
  intro L₀ ε ρ r seq e1 q_inf
  have hthresh := pcg_threshold_implies_rate_lt_one hT hR haug hA_diss hα0 hα1 hε0.le hε_lt
  dsimp only at hthresh
  set Rmat := coupledErrorMatrix ρ ε
  have hR_le_r : ‖Rmat‖ ≤ r := hthresh.2.1.trans hthresh.2.2
  have hR_lt : ‖Rmat‖ < 1 := lt_of_le_of_lt hR_le_r hthresh.1
  have hconv := approxRichardson_converges_of_opNorm_lt_one hT hB_inj hR hP haug hA_diss hA_uniq
    l hα0 hα1 k hε0 hR_lt
  dsimp only at hconv
  refine ⟨hthresh.1, fun {n} hn ↦ ?_, hconv.2.1⟩
  have hR_nonneg : 0 ≤ ‖Rmat‖ := norm_nonneg Rmat
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hthresh.1
  have h1mR_ge : 1 - r ≤ 1 - ‖Rmat‖ := by linarith
  have hpow_le : ‖Rmat‖ ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ hR_nonneg hR_le_r (n - 1)
  have hnum_le : ‖e1‖ * ‖Rmat‖ ^ (n - 1) ≤ ‖e1‖ * r ^ (n - 1) :=
    mul_le_mul_of_nonneg_left hpow_le (norm_nonneg e1)
  have hr_nonneg : 0 ≤ r := by
    have hρ0 := (richardsonContractionModulus_le_sqrt hT hR haug hA_diss hα0 hα1).1
    linarith [Real.sqrt_nonneg ε]
  exact (hconv.1 hn).trans
    (div_le_div₀ (mul_nonneg (norm_nonneg e1) (pow_nonneg hr_nonneg _)) hnum_le h1mr_pos h1mR_ge)

end ConvergenceTheorems

end Papers.arxiv_2401_03073
