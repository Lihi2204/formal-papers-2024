module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v1), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2404_19261.Defs
public import Papers.arxiv_2404_19261.SecondMomentDynamics
public import Papers.arxiv_2404_19261.KernelNormSpectral
public import Papers.arxiv_2404_19261.KernelNormExtensions
public import Papers.arxiv_2404_19261.QuadraticModel
public import Papers.arxiv_2404_19261.QuadraticEnsemble
public import Papers.arxiv_2404_19261.ConservativeSharpening

/-!
# Concrete Discrepancy Witnesses and Repairs for Source Formulas

Formalizes concrete rational and probabilistic counterexamples documenting every literal formula
discrepancy identified in `sgd_eos.tex` (`arXiv:2404.19261v1`),
alongside the repaired theorems established across the main modules under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_19261.detDiagMatrix_vs_literal_L518`: witness for `sgd_eos.tex:518`
  (omitted $\eta^2$ in $\mathbf{A}$ and off-by-one exponent $t$ vs. $t+1$ in Eq. (8)).
- `Papers.arxiv_2404_19261.stochDiagMatrix_vs_literal_L1330`: witness for `sgd_eos.tex:1330`
  (with-replacement $(\beta^{-1} - 1)$ vs. without-replacement
  $(\beta^{-1} - \tilde{\beta}\beta^{-1})$).
- `Papers.arxiv_2404_19261.noiseKernelNormTrace_literal_L1565_gt_noiseKernelNormHD`: witness
  for `sgd_eos.tex:1565` (omitted $1/2$ factor in $\hat{\mathcal{K}}_{\mathrm{tr}}$ violating
  $\hat{\mathcal{K}}_{\mathrm{tr}} \le \hat{\mathcal{K}}_{\mathrm{HD}}$).
- `Papers.arxiv_2404_19261.nonMseModeCouplingMatrixLiteral_ne`: witness for `sgd_eos.tex:1978`
  (sums placed outside squares and swapped indices in $\tilde{\mathbf{C}}_{\beta\mu}$).
- `Papers.arxiv_2404_19261.cons_sharp_secondDeriv_fullBatch_literal_counterexample`: witness for
  `sgd_eos.tex:753-755` (Theorem 3.1 Eq. (17) missing $-D^{-1}$ in the full-batch subtraction).
- `Papers.arxiv_2404_19261.cons_sharp_secondDeriv_finiteP_literal_counterexample`: witness for
  `sgd_eos.tex:753-755` (Theorem 3.1 Eq. (17) finite-$P$ cubic curvature contribution).

See `Papers/arxiv_2404_19261/README.md` (`## Formalization Notes`) for full correspondence with
`sgd_eos.tex`.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology MatrixOrder

/-- Concrete discrepancy witness for `sgd_eos.tex:518` (Eq. (8)):
(1) omitting $\eta^2$ from $(\tilde{\beta}\beta^{-1}-1)\eta^2\boldsymbol{\Lambda}^2$ in
$\mathbf{A}$ yields $0 \neq -3$ at $(0, 0)$ for $D = 2, B = 1, \eta = 2,
\boldsymbol{\Lambda} = \mathbf{I}_2$;
(2) writing $(\mathbf{A}+\mathbf{B})^t \tilde{\mathbf{p}}_0$ instead of
$(\mathbf{A}+\mathbf{B})^{t+1}\tilde{\mathbf{p}}_0$ fails at $t = 0$ ($5 \neq 1$). -/
theorem detDiagMatrix_vs_literal_L518 :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ 1)
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let p₀ : Fin 2 → ℝ := ![1, 0]
    let ALit : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 - (2 : ℝ) • Λ) ^ 2 + (pairBatchFraction 1 2 * (batchFraction 1 2)⁻¹ - 1) • Λ ^ 2
    ALit ≠ detDiagMatrix 2 1 Λ ∧
    normalizedDiagVec Λ (diagCovOperator 2 1 V Λ *ᵥ p₀) ≠
      (detDiagMatrix 2 1 Λ + stochDiagMatrix 2 1 Λ (modeCouplingMatrix V)) ^ 0 *ᵥ
        normalizedDiagVec Λ p₀ := by
  intro Λ V p₀ ALit
  constructor
  · intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp only [ALit, detDiagMatrix_def, Λ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h00
    rw [show (1 - (2 : ℝ) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))) ^ 2 =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) from by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
      show (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))) ^ 2 =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) from by
      rw [sq, Matrix.diagonal_mul_diagonal]; simp] at h00
    simp only [Matrix.diagonal_apply_eq, pairBatchFraction_def, batchFraction_def] at h00
    norm_num at h00
  · intro hStep
    rw [normalizedDiagVec_diagCovOperator_eq 2 1 V rfl (fun _ ↦ one_ne_zero) p₀, pow_zero,
      Matrix.one_mulVec] at hStep
    have h0 := congrFun hStep 0
    have hMC : modeCouplingMatrix V = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [modeCouplingMatrix_apply, V]
    have hp : normalizedDiagVec Λ p₀ = p₀ := by
      rw [normalizedDiagVec_apply, normalizedDiagVec_diagonal_nonzero _ (fun _ ↦ one_ne_zero)]
      ext i; fin_cases i <;> simp [p₀]
    rw [hMC, hp, detDiagMatrix_def, stochDiagMatrix_def] at h0
    simp only [pairBatchFraction_def, batchFraction_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_one, p₀] at h0
    rw [show (1 - (2 : ℝ) • Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))) ^ 2 =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) from by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
      show (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))) ^ 2 =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) from by
      rw [sq, Matrix.diagonal_mul_diagonal]; simp] at h0
    simp only [Matrix.diagonal_apply] at h0
    norm_num at h0

/-- Concrete discrepancy witness for `sgd_eos.tex:1330` (Appendix A.2): the literal prefactor
$(\beta^{-1} - 1)$ (`stochDiagMatrixWR`) disagrees with
$(\beta^{-1} - \tilde{\beta}\beta^{-1})$ (`stochDiagMatrix`) under without-replacement sampling
at $D = 3, B = 2, \eta = 1, \boldsymbol{\Lambda} = \mathbf{I}_3, \mathbf{C} = \mathbf{I}_3$
($1/2 \neq 3/4$). -/
theorem stochDiagMatrix_vs_literal_L1330 :
    let Λ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun _ ↦ 1)
    let C : Matrix (Fin 3) (Fin 3) ℝ := 1
    stochDiagMatrixWR 1 2 Λ C ≠ stochDiagMatrix 1 2 Λ C := by
  intro Λ C hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp only [stochDiagMatrixWR_def, stochDiagMatrix_def, Λ, C, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, batchFraction_def,
    pairBatchFraction_def] at h00
  norm_num at h00

/-- Concrete discrepancy witness for `sgd_eos.tex:1565` (Appendix A.3): the literal expression
$\frac{\eta}{B}\mathrm{tr}[\hat{\boldsymbol{\Theta}}]$ omitting the $\frac{1}{2}$ factor of
Eq. (11) exceeds `noiseKernelNormHD` at $D = B = 1, \eta = 1/2, \lambda_0 = 1$ ($1/2 > 1/3$),
whereas `noiseKernelNormTrace` satisfies $\hat{\mathcal{K}}_{\mathrm{tr}} \le
\hat{\mathcal{K}}_{\mathrm{HD}}$ ($1/4 \le 1/3$). -/
theorem noiseKernelNormTrace_literal_L1565_gt_noiseKernelNormHD :
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    noiseKernelNormTrace (1 / 2) 1 (Matrix.diagonal lam) ≤
      noiseKernelNormHD (1 / 2) 1 lam ∧
    noiseKernelNormHD (1 / 2) 1 lam <
      ((1 / 2 : ℝ) / (1 : ℕ)) * (Matrix.diagonal lam).trace := by
  intro lam
  norm_num [noiseKernelNormTrace_apply, noiseKernelNormHD_apply, Matrix.trace_diagonal, lam]

/-- Concrete discrepancy witness for `sgd_eos.tex:1978` (Appendix A.7): for positive definite
$\mathbf{H} = \mathbf{S}^2$ with
$\mathbf{S} = \frac{1}{2}\begin{pmatrix}3 & 1 \\ 1 & 3\end{pmatrix}$ and orthogonal
$\mathbf{V} = \frac{1}{5}\begin{pmatrix}3 & 4 \\ -4 & 3\end{pmatrix}$, the literal `L1978`
expression `nonMseModeCouplingMatrixLiteral` disagrees with `nonMseModeCouplingMatrix`
($16409/20000 \neq 449/800$ at entry $(0, 0)$). -/
theorem nonMseModeCouplingMatrixLiteral_ne :
    let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![3, 1; 1, 3]
    let H : Matrix (Fin 2) (Fin 2) ℝ := S * S
    let V : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • !![3, 4; -4, 3]
    H.PosDef ∧ Vᵀ * V = 1 ∧
    nonMseModeCouplingMatrixLiteral H V ≠ nonMseModeCouplingMatrix H V := by
  intro S H V
  have hS_herm : S.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
    have hx2 : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      have h0 : x 0 ^ 2 + x 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [star_trivial]
    have hq : x ⬝ᵥ (S *ᵥ x) =
        x 0 ^ 2 + x 1 ^ 2 + (1 / 2 : ℝ) * (x 0 + x 1) ^ 2 := by
      simp only [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    nlinarith [sq_nonneg (x 0 + x 1)]
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • !![3, -1; -1, 3]
  have hS_invR : S * Sinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS_invL : Sinv * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Sinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH_herm : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, S]
  have hH_pd : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_herm fun x hx ↦ ?_
    have hSx_ne : S *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      calc
        x = (Sinv * S) *ᵥ x := by rw [hS_invL, Matrix.one_mulVec]
        _ = Sinv *ᵥ (S *ᵥ x) := (Matrix.mulVec_mulVec x Sinv S).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hSx_sq : 0 < (S *ᵥ x) 0 ^ 2 + (S *ᵥ x) 1 ^ 2 := by
      by_contra hle
      have h0 : (S *ᵥ x) 0 ^ 2 + (S *ᵥ x) 1 ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (by positivity)
      have h00 : (S *ᵥ x) 0 = 0 := by nlinarith [sq_nonneg ((S *ᵥ x) 0), sq_nonneg ((S *ᵥ x) 1)]
      have h01 : (S *ᵥ x) 1 = 0 := by nlinarith [sq_nonneg ((S *ᵥ x) 0), sq_nonneg ((S *ᵥ x) 1)]
      exact hSx_ne (funext fun i ↦ by fin_cases i <;> assumption)
    have hST : Sᵀ = S := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm.eq
    have hq : star x ⬝ᵥ (H *ᵥ x) = (S *ᵥ x) 0 ^ 2 + (S *ᵥ x) 1 ^ 2 := by
      rw [star_trivial]
      calc
        x ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ (S *ᵥ (S *ᵥ x)) := by simp [H, Matrix.mulVec_mulVec]
        _ = (x ᵥ* S) ⬝ᵥ (S *ᵥ x) := Matrix.dotProduct_mulVec x S (S *ᵥ x)
        _ = (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by rw [← Matrix.mulVec_transpose, hST]
        _ = (S *ᵥ x) 0 ^ 2 + (S *ᵥ x) 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
    linarith
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSq : CFC.sqrt H = S :=
    CFC.sqrt_mul_self S (Matrix.nonneg_iff_posSemidef.mpr hS_pd.posSemidef)
  have hS_inv : S⁻¹ = Sinv := Matrix.inv_eq_right_inv hS_invR
  refine ⟨hH_pd, hV, fun hEq ↦ ?_⟩
  have h00 := congrFun (congrFun hEq 0) 0
  rw [nonMseModeCouplingMatrixLiteral_apply, nonMseModeCouplingMatrix_apply, hSq, hS_inv] at h00
  simp only [Fin.sum_univ_two, S, Sinv, V, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
  norm_num at h00

private lemma not_isBigO_pow3_pow4 {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun η : ℝ ↦ c * η ^ 3) =O[𝓝 (0 : ℝ)] (fun η ↦ η ^ 4)) := by
  intro hO
  rcases hO.bound with ⟨C, hEv⟩
  rcases Metric.eventually_nhds_iff.mp hEv with ⟨δ, hδ, hBnd⟩
  have hC1 : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := min (δ / 2) (|c| / (2 * max C 1))
  have hη_pos : 0 < η := lt_min (half_pos hδ) (div_pos (abs_pos.mpr hc) (by positivity))
  have hη_dist : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hη_le : η ≤ |c| / (2 * max C 1) := min_le_right _ _
  have hb := hBnd hη_dist
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos hη_pos] at hb
  have hb' : |c| * η ^ 3 ≤ max C 1 * η ^ 4 :=
    hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hη_pos.le 4))
  have hcancel : |c| ≤ max C 1 * η := by
    have hpow : 0 < η ^ 3 := pow_pos hη_pos 3
    have hpow' : max C 1 * η ^ 4 = (max C 1 * η) * η ^ 3 := by ring
    rw [hpow'] at hb'
    exact le_of_mul_le_mul_right hb' hpow
  have hhalf : max C 1 * η ≤ |c| / 2 := by
    calc
      max C 1 * η ≤ max C 1 * (|c| / (2 * max C 1)) := mul_le_mul_of_nonneg_left hη_le hC1.le
      _ = |c| / 2 := by field_simp [hC1.ne']
  linarith [abs_pos.mpr hc]

private lemma quadEnsemblePseq_fullBatch_eq (D r P : ℕ) :
    quadEnsemblePseq D D r P =
      fun _ _ ↦ minibatchDiagMatrix (Finset.univ : Finset (Fin D)) := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp
    (quadEnsemblePseq_isUniformMinibatchSeq (D := D) (B := D) (r := r) (P := P) le_rfl) with
    ⟨S, hPS, hcard, _⟩
  ext t ω i j
  rw [hPS t ω, Finset.eq_univ_of_card (S t ω) (by simp [hcard t ω])]

/-- Counterexample to the literal $-B^{-1}$ full-batch subtraction in `sgd_eos.tex:753-755`
(Theorem 3.1, Eq. (17)): on `quadEnsembleMeasure 2 2 1 1` ($D = B = 2, P = r = 1, \sigma_0 = 1,
V \equiv 1, V_z = 1$), all Theorem 3.1 hypotheses hold, the exact minibatch minus full-batch
expectation difference is identically $0$, and subtracting the literal `-B⁻¹ D⁻² η³ σ₀³ V(σ₀) P
Vz = -(1/8) η³` leaves `(1/8) η^3`, which is not `=O[𝓝 0] (fun η ↦ η ^ 4)`. -/
theorem cons_sharp_secondDeriv_fullBatch_literal_counterexample :
    let D := 2; let B := 2; let r := 1; let P := 1
    let σ : Fin 1 → ℝ := ![1]
    let V : ℝ → ℝ := fun _ ↦ 1
    let Vz : ℝ := 1
    let μ := quadEnsembleMeasure D B r P
    let J₀ := diagSingularMatrix (D := D) (P := P) σ
    let w : Fin r → Fin D → ℝ := fun γ ↦ Pi.single ⟨γ.1, by omega⟩ 1
    let v : Fin r → Fin P → ℝ := fun γ ↦ Pi.single ⟨γ.1, by omega⟩ 1
    let Pseq := quadEnsemblePseq D B r P
    let M := quadEnsembleM (D := D) (r := r) (P := P) σ V
    let z₀ := quadEnsembleZ₀ (D := D) (r := r) (P := P) Vz
    let Q := fun ω ↦ curvatureFromModes w (fun γ ↦ M γ ω)
    IsProbabilityMeasure μ ∧
    IsSingularTripleFamily J₀ w v σ ∧
    IsUniformMinibatchSeq B μ Pseq ∧
    IsSymmetricCurvatureEnsemble σ V μ M ∧
    IsMeanZeroVarResidual Vz μ z₀ ∧
    IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ ∧
    IndepFun (fun ω γ ↦ M γ ω) z₀ μ ∧
    (∀ η : ℝ, (∫ ω, discreteSecondDeriv (fun t ↦ approxSingularValue (w 0) (v 0)
        (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 ∂μ -
      fullBatchSecondDerivExpect μ Q z₀ J₀ (w 0) (v 0) η) = 0) ∧
    ¬ ((fun η : ℝ ↦
        (∫ ω, discreteSecondDeriv (fun t ↦ approxSingularValue (w 0) (v 0)
            (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 ∂μ -
          fullBatchSecondDerivExpect μ Q z₀ J₀ (w 0) (v 0) η) -
        (-((B : ℝ)⁻¹ * ((D : ℝ) ^ 2)⁻¹ * η ^ 3 * (σ 0) ^ 3 * V (σ 0) * (P : ℝ) * Vz)))
      =O[𝓝 (0 : ℝ)] (fun η ↦ η ^ 4)) := by
  intro D B r P σ V Vz μ J₀ w v Pseq M z₀ Q
  have hprob : IsProbabilityMeasure μ := quadEnsembleMeasure_isProbabilityMeasure (by omega)
  have hST : IsSingularTripleFamily J₀ w v σ :=
    diagSingularMatrix_isSingularTripleFamily (D := D) (P := P) (r := r) (by omega) σ
  have hP : IsUniformMinibatchSeq B μ Pseq := quadEnsemblePseq_isUniformMinibatchSeq (by omega)
  have hM : IsSymmetricCurvatureEnsemble σ V μ M :=
    quadEnsembleM_isSymmetricCurvatureEnsemble (by omega) σ V (fun _ ↦ zero_le_one)
  have hz : IsMeanZeroVarResidual Vz μ z₀ :=
    quadEnsembleZ₀_isMeanZeroVarResidual (by omega) Vz zero_le_one
  have hIndPMz := quadEnsemble_indep_Pseq_pair_M_z₀ (D := D) (B := B) (r := r) (P := P)
    (by omega) σ V Vz
  have hIndMz := quadEnsemble_indep_M_z₀ (D := D) (B := B) (r := r) (P := P)
    (by omega) σ V Vz
  have hzero : ∀ η : ℝ, (∫ ω, discreteSecondDeriv (fun t ↦ approxSingularValue (w 0) (v 0)
      (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 ∂μ -
      fullBatchSecondDerivExpect μ Q z₀ J₀ (w 0) (v 0) η) = 0 := fun η ↦ by
    rw [fullBatchSecondDerivExpect_def, show Pseq =
      fun _ _ ↦ minibatchDiagMatrix (Finset.univ : Finset (Fin D)) from
      quadEnsemblePseq_fullBatch_eq D r P, sub_self]
  refine ⟨hprob, hST, hP, hM, hz, hIndPMz, hIndMz, hzero, ?_⟩
  have hfun : (fun η : ℝ ↦
      (∫ ω, discreteSecondDeriv (fun t ↦ approxSingularValue (w 0) (v 0)
          (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 ∂μ -
        fullBatchSecondDerivExpect μ Q z₀ J₀ (w 0) (v 0) η) -
      (-((B : ℝ)⁻¹ * ((D : ℝ) ^ 2)⁻¹ * η ^ 3 * (σ 0) ^ 3 * V (σ 0) * (P : ℝ) * Vz))) =
      fun η : ℝ ↦ (1 / 8 : ℝ) * η ^ 3 := by
    ext η; rw [hzero η]; dsimp [B, D, σ, V, P, Vz]; norm_num
  rw [hfun]
  exact not_isBigO_pow3_pow4 (by norm_num)

/-- Counterexample to both the literal `-B⁻¹ D⁻² P` and naive `-(B⁻¹ - D⁻¹) D⁻² P` cubic
coefficients in `sgd_eos.tex:753-755` (Theorem 3.1, Eq. (17)): on `quadEnsembleMeasure 2 1 1 1`
($D = 2, B = 1, P = r = 1, \sigma_0 = 1, V \equiv 1, V_z = 1$), all Theorem 3.1 hypotheses hold,
the exact $\eta^3$ coefficient from `cons_sharp_secondDeriv_isBigO` is $-3/16$ (via
$((P + 1)\sigma_0^3 - \frac{1}{2}\sigma_0 \sum_i v_{0,i}^2 (\mathbf{J}_0^\top\mathbf{J}_0)_{ii})
= 3/2$), while literal $-B^{-1} D^{-2} P = -1/4$ and naive $-(B^{-1} - D^{-1}) D^{-2} P = -1/8$
both leave nonzero $O(\eta^3)$ remainders not in $O(\eta^4)$. -/
theorem cons_sharp_secondDeriv_finiteP_literal_counterexample :
    let D := 2; let B := 1; let r := 1; let P := 1
    let σ : Fin 1 → ℝ := ![1]
    let V : ℝ → ℝ := fun _ ↦ 1
    let Vz : ℝ := 1
    let μ := quadEnsembleMeasure D B r P
    let J₀ := diagSingularMatrix (D := D) (P := P) σ
    let w : Fin r → Fin D → ℝ := fun γ ↦ Pi.single ⟨γ.1, by omega⟩ 1
    let v : Fin r → Fin P → ℝ := fun γ ↦ Pi.single ⟨γ.1, by omega⟩ 1
    let Pseq := quadEnsemblePseq D B r P
    let M := quadEnsembleM (D := D) (r := r) (P := P) σ V
    let z₀ := quadEnsembleZ₀ (D := D) (r := r) (P := P) Vz
    let Q := fun ω ↦ curvatureFromModes w (fun γ ↦ M γ ω)
    let diff := fun η : ℝ ↦ ∫ ω, discreteSecondDeriv (fun t ↦ approxSingularValue (w 0) (v 0)
        (quadSgdState η B Pseq Q z₀ J₀ t ω).2) 0 ∂μ -
      fullBatchSecondDerivExpect μ Q z₀ J₀ (w 0) (v 0) η
    IsProbabilityMeasure μ ∧
    IsSingularTripleFamily J₀ w v σ ∧
    IsUniformMinibatchSeq B μ Pseq ∧
    IsSymmetricCurvatureEnsemble σ V μ M ∧
    IsMeanZeroVarResidual Vz μ z₀ ∧
    IndepFun (fun ω t ↦ Pseq t ω) (fun ω ↦ (fun γ ↦ M γ ω, z₀ ω)) μ ∧
    IndepFun (fun ω γ ↦ M γ ω) z₀ μ ∧
    ((fun η : ℝ ↦ diff η - (-(3 / 16 : ℝ) * η ^ 3)) =O[𝓝 (0 : ℝ)] (fun η ↦ η ^ 4)) ∧
    ¬ ((fun η : ℝ ↦ diff η -
        (-((B : ℝ)⁻¹ * ((D : ℝ) ^ 2)⁻¹ * η ^ 3 * (σ 0) ^ 3 * V (σ 0) * (P : ℝ) * Vz)))
      =O[𝓝 (0 : ℝ)] (fun η ↦ η ^ 4)) ∧
    ¬ ((fun η : ℝ ↦ diff η -
        (-(((B : ℝ)⁻¹ - (D : ℝ)⁻¹) * ((D : ℝ) ^ 2)⁻¹ *
          η ^ 3 * (σ 0) ^ 3 * V (σ 0) * (P : ℝ) * Vz)))
      =O[𝓝 (0 : ℝ)] (fun η ↦ η ^ 4)) := by
  intro D B r P σ V Vz μ J₀ w v Pseq M z₀ Q diff
  have hprob : IsProbabilityMeasure μ := quadEnsembleMeasure_isProbabilityMeasure (by omega)
  have hST : IsSingularTripleFamily J₀ w v σ :=
    diagSingularMatrix_isSingularTripleFamily (D := D) (P := P) (r := r) (by omega) σ
  have hP : IsUniformMinibatchSeq B μ Pseq := quadEnsemblePseq_isUniformMinibatchSeq (by omega)
  have hM : IsSymmetricCurvatureEnsemble σ V μ M :=
    quadEnsembleM_isSymmetricCurvatureEnsemble (by omega) σ V (fun _ ↦ zero_le_one)
  have hz : IsMeanZeroVarResidual Vz μ z₀ :=
    quadEnsembleZ₀_isMeanZeroVarResidual (by omega) Vz zero_le_one
  have hIndPMz := quadEnsemble_indep_Pseq_pair_M_z₀ (D := D) (B := B) (r := r) (P := P)
    (by omega) σ V Vz
  have hIndMz := quadEnsemble_indep_M_z₀ (D := D) (B := B) (r := r) (P := P)
    (by omega) σ V Vz
  have hbig : (fun η : ℝ ↦ diff η - (-(3 / 16 : ℝ) * η ^ 3)) =O[𝓝 (0 : ℝ)] (fun η ↦ η ^ 4) := by
    have hO := cons_sharp_secondDeriv_isBigO (B := B) (by omega) hST hP hM hz (fun _ ↦ rfl)
      hIndPMz hIndMz (0 : Fin 1)
    rcases (isSingularTripleFamily_iff _ _ _ _).mp hST with ⟨hw, _, hJvST, _⟩
    have hJv : J₀ *ᵥ v 0 = fun j ↦ J₀ j 0 := by
      ext j; simp [v, Matrix.mulVec, dotProduct]
    have hdot : (J₀ᵀ * J₀) 0 0 = (J₀ *ᵥ v 0) ⬝ᵥ (J₀ *ᵥ v 0) := by
      simp [hJv, Matrix.mul_apply, dotProduct]
    have hST_dot : (J₀ *ᵥ v 0) ⬝ᵥ (J₀ *ᵥ v 0) = 1 := by
      rw [hJvST 0, dotProduct_smul, smul_dotProduct, hw 0 0]; simp [σ]
    have hJJ : ∑ i : Fin P, (v 0 i) ^ 2 * (J₀ᵀ * J₀) i i = 1 := by
      simp only [P, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, v,
        Pi.single_eq_same, one_pow, one_mul, hdot, hST_dot]
    refine hO.congr' (Filter.Eventually.of_forall fun η ↦ ?_) Filter.EventuallyEq.rfl
    change (diff η - (-((B : ℝ)⁻¹ - (D : ℝ)⁻¹) * ((D : ℝ) ^ 2)⁻¹ * η ^ 3 * V (σ 0) * Vz *
        (((P : ℝ) + 1) * (σ 0) ^ 3 -
          (1 / 2 : ℝ) * σ 0 * ∑ i : Fin P, (v 0 i) ^ 2 * (J₀ᵀ * J₀) i i))) =
      diff η - (-(3 / 16 : ℝ) * η ^ 3)
    rw [hJJ]; dsimp [B, D, P, σ, V, Vz]; norm_num; ring
  refine ⟨hprob, hST, hP, hM, hz, hIndPMz, hIndMz, hbig, ?_, ?_⟩
  · intro hLit
    have hrem : (fun η : ℝ ↦ (-(3 / 16 : ℝ) - (-(1 / 4 : ℝ))) * η ^ 3) =O[𝓝 (0 : ℝ)]
        (fun η ↦ η ^ 4) := by
      have hsub := hLit.sub hbig
      refine hsub.congr' (Filter.Eventually.of_forall fun η ↦ ?_) Filter.EventuallyEq.rfl
      dsimp only [B, D, σ, V, P, Vz]; norm_num; ring
    exact not_isBigO_pow3_pow4 (by norm_num) hrem
  · intro hNaive
    have hrem : (fun η : ℝ ↦ (-(3 / 16 : ℝ) - (-(1 / 8 : ℝ))) * η ^ 3) =O[𝓝 (0 : ℝ)]
        (fun η ↦ η ^ 4) := by
      have hsub := hNaive.sub hbig
      refine hsub.congr' (Filter.Eventually.of_forall fun η ↦ ?_) Filter.EventuallyEq.rfl
      dsimp only [B, D, σ, V, P, Vz]; norm_num; ring
    exact not_isBigO_pow3_pow4 (by norm_num) hrem

end Papers.arxiv_2404_19261
