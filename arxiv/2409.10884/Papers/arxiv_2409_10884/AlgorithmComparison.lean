module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10884.BilevelConvergence
public import Papers.arxiv_2409_10884.BilevelHessian
public import Papers.arxiv_2409_10884.NoisySensitivity

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Algorithm Comparison, Set-Theoretic Taxonomy, and Multi-Dimensional Joint Non-Vacuity

This module formalizes under standard Lean axioms the set-theoretic and noisy comparisons between
KKT-based 3DIOC and bilevel inverse optimal control (BLO-IOC), together with a multi-dimensional
minimal-LTI joint non-vacuity witness for `arXiv:2409.10884`:
1. Proposition 4 (`bloStationarySet`, inclusion $\mathcal{I}_1 \subseteq \mathcal{I}_2$ under the
   upper-bound or rescaling hypothesis, minimal-LTI counterexample showing necessity of the upper
   bound), and the Table 1 set-theoretic taxonomy ($\mathcal{I}_1 \subseteq \Theta$,
   $\mathcal{I}_1 \subseteq \mathcal{I}_2$, $\mathcal{I}_2 \not\subseteq \Theta$ both in the
   noise-free identifiable minimal-LTI projected-GD regime and in the unidentifiable interior
   regime).
2. Exact noisy weighted-residual identity relating `bilevelObjective` to `noisyKKTObjective` via
   $(K_f^T \mathcal{Q} K_f + \mathcal{R})^{-1}$, and a concrete minimal-LTI noisy witness proving
   non-equivalence of their optimal parameters even up to positive scaling.
3. Concrete $n = 2, m = 1, p = 2$ minimal controllable and observable LTI witness simultaneously
   certifying generalized PE rank, non-scalar positive-definite
   $(Q_{\mathrm{true}}, R_{\mathrm{true}})$, exact forward LQ optimality, full identifiability
   $\dim \ker \tilde{\Phi} = 1$, and membership in `bilevelParamSet`, `bloStationarySet`, and
   `kktIOCSolutionSet`.

## Main declarations

* `Papers.arxiv_2409_10884.bloStationarySet`,
  `Papers.arxiv_2409_10884.kktIOCSolutionSet_subset_bloStationarySet`,
  `Papers.arxiv_2409_10884.kktIOCSolutionSet_rescaled_mem_bloStationarySet`,
  `Papers.arxiv_2409_10884.kktIOCSolutionSet_subset_scalingInvariantSet_of_identifiable`,
  `Papers.arxiv_2409_10884.exists_identifiable_bloProjectedStationary_not_in_scalingInvariantSet`,
  `Papers.arxiv_2409_10884.exists_bloStationary_not_in_scalingInvariantSet`.
* `Papers.arxiv_2409_10884.bilevelObjective_eq_norm_invHessian_simplifiedResidual_sq`,
  `Papers.arxiv_2409_10884.noisy_kkt_bilevel_nonequivalent`.
* `Papers.arxiv_2409_10884.exists_multidim_identifiable_lti_witness`,
  `Papers.arxiv_2409_10884.prop4_needs_upper_bound`.

## Source correspondence

Corresponds to `main.tex` Section 4.3 (`\label{subsec-dis}`,
lines 820–867) and Appendix G (`\label{pro-4-pf}`, lines 1309–1332):
- Proposition 4 (`\label{connect}`, Appendix G) & Table 1:
  `bloStationarySet`, `kktIOCSolutionSet_subset_bloStationarySet`,
  `kktIOCSolutionSet_rescaled_mem_bloStationarySet`, `prop4_needs_upper_bound`,
  `kktIOCSolutionSet_subset_scalingInvariantSet_of_identifiable`,
  `exists_identifiable_bloProjectedStationary_not_in_scalingInvariantSet`,
  `exists_bloStationary_not_in_scalingInvariantSet`.
- Case 2 noisy comparison (Section 4.3):
  `bilevelObjective_eq_norm_invHessian_simplifiedResidual_sq`, `noisy_kkt_bilevel_nonequivalent`.
- Multi-dimensional joint non-vacuity: `exists_multidim_identifiable_lti_witness`.

## Formalization notes

Proposition 4 (`main.tex:824–826`) states only $\underline{\varepsilon} \le 1$, omitting the upper
spectral bound $\hat{Q}, \hat{R} \preceq \bar{\varepsilon} I$ (or
$\hat{\kappa} \le \bar{\varepsilon}/\underline{\varepsilon}$ after positive rescaling) needed for
membership in `bilevelParamSet`. `prop4_needs_upper_bound` proves necessity of the upper bound on a
minimal controllable and observable identifiable LTI system with
$0 < \underline{\varepsilon} \le 1 < \bar{\varepsilon}$, while
`kktIOCSolutionSet_subset_bloStationarySet` and
`kktIOCSolutionSet_rescaled_mem_bloStationarySet` establish the sharp repaired inclusions.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2409_10884

/-! ### 1. Proposition 4 and Table 1 Set-Theoretic Taxonomy -/

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma loewner_smul_one_le_of_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsSymm)
    {a b : ℝ} (hab : a ≤ b) (hbM : b • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M) :
    a • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M := by
  rw [(loewner_iff_dotProduct hM a 0).1]
  have hb := (loewner_iff_dotProduct hM b 0).1.mp hbM
  exact fun v ↦ le_trans (mul_le_mul_of_nonneg_right hab (dotProduct_self_nonneg v)) (hb v)

private lemma loewner_le_smul_one_of_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsSymm)
    {a b : ℝ} (hab : a ≤ b) (hMa : M ≤ a • (1 : Matrix (Fin k) (Fin k) ℝ)) :
    M ≤ b • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [(loewner_iff_dotProduct hM 0 b).2]
  have ha := (loewner_iff_dotProduct hM 0 a).2.mp hMa
  exact fun v ↦ le_trans (ha v) (mul_le_mul_of_nonneg_right hab (dotProduct_self_nonneg v))

private lemma loewner_smul_pos_bounds {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsSymm)
    {α a b : ℝ} (hα : 0 < α)
    (ha : a • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M)
    (hb : M ≤ b • (1 : Matrix (Fin k) (Fin k) ℝ)) :
    (α * a) • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ α • M ∧
      α • M ≤ (α * b) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hαM : (α • M).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_smul, hM.eq]
  have ha' := (loewner_iff_dotProduct hM a b).1.mp ha
  have hb' := (loewner_iff_dotProduct hM a b).2.mp hb
  refine ⟨(loewner_iff_dotProduct hαM (α * a) (α * b)).1.mpr fun v ↦ ?_,
    (loewner_iff_dotProduct hαM (α * a) (α * b)).2.mpr fun v ↦ ?_⟩ <;>
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    first | exact mul_le_mul_of_nonneg_left (ha' v) hα.le
          | exact mul_le_mul_of_nonneg_left (hb' v) hα.le

private lemma loewner_diag_bounds {k : ℕ} {d : Fin k → ℝ} {a b : ℝ}
    (ha : ∀ i, a ≤ d i) (hb : ∀ i, d i ≤ b) :
    a • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ Matrix.diagonal d ∧
      Matrix.diagonal d ≤ b • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  refine ⟨(loewner_iff_dotProduct (Matrix.isSymm_diagonal d) a b).1.mpr fun v ↦ ?_,
    (loewner_iff_dotProduct (Matrix.isSymm_diagonal d) a b).2.mpr fun v ↦ ?_⟩ <;>
  · simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      first | nlinarith [ha i, mul_self_nonneg (v i)]
            | nlinarith [hb i, mul_self_nonneg (v i)]

private lemma loewner_one_bounds {k : ℕ} {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b) :
    a • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ 1 ∧ 1 ≤ b • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  simpa [Matrix.diagonal_one] using
    loewner_diag_bounds (d := fun _ : Fin k ↦ (1 : ℝ)) (fun _ ↦ ha) (fun _ ↦ hb)

private lemma posDef_diagonal_of_pos {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d), fun x hx ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  have ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  exact Finset.sum_pos' (fun i _ ↦ by nlinarith [hd i, mul_self_nonneg (x i)])
    ⟨i₀, Finset.mem_univ _, by nlinarith [hd i₀, sq_pos_of_ne_zero hi₀]⟩

private lemma diag_bounds_of_loewner {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsSymm)
    {a b : ℝ} (i : Fin k) :
    (a • (1 : Matrix (Fin k) (Fin k) ℝ) ≤ M → a ≤ M i i) ∧
      (M ≤ b • (1 : Matrix (Fin k) (Fin k) ℝ) → M i i ≤ b) :=
  ⟨fun h ↦ by
      simpa [dotProduct_single, Matrix.mulVec_single_one] using
        (loewner_iff_dotProduct hM a b).1.mp h (Pi.single i 1),
    fun h ↦ by
      simpa [dotProduct_single, Matrix.mulVec_single_one] using
        (loewner_iff_dotProduct hM a b).2.mp h (Pi.single i 1)⟩

/-- Second-order stationary solution set $\mathcal{I}_2$ of the bilevel IOC problem over
`bilevelParamSet p m ε_low ε_high`: feasible parameters $\theta$ with
$\nabla \mathcal{S}(\theta) = 0$ and $\nabla^2 \mathcal{S}(\theta) \succeq 0$. -/
def bloStationarySet {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    Set (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :=
  {θ | θ ∈ bilevelParamSet p m ε_low ε_high ∧
    bilevelGrad K_p K_f z_ini u_tilde θ = 0 ∧
    ∀ δ, 0 ≤ ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ δ⟫_ℝ}

/-- Definitional unfolding of `bloStationarySet`. -/
theorem bloStationarySet_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    bloStationarySet ε_low ε_high K_p K_f z_ini u_tilde =
      {θ | θ ∈ bilevelParamSet p m ε_low ε_high ∧
        bilevelGrad K_p K_f z_ini u_tilde θ = 0 ∧
        ∀ δ, 0 ≤ ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ δ⟫_ℝ} := by rfl

/-- Membership characterization for `bloStationarySet`. -/
@[simp, grind =] theorem mem_bloStationarySet_iff {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} {K_p : Matrix (Fin N × Fin p) ι_ini ℝ}
    {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)} :
    θ ∈ bloStationarySet ε_low ε_high K_p K_f z_ini u_tilde ↔
      θ ∈ bilevelParamSet p m ε_low ε_high ∧
        bilevelGrad K_p K_f z_ini u_tilde θ = 0 ∧
        ∀ δ, 0 ≤ ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ δ⟫_ℝ := by rfl

/-- Repaired inclusion $\mathcal{I}_1 \subseteq \mathcal{I}_2$: every KKT-based 3DIOC solution
$(Q_1, R_1) \in \mathcal{I}_1$ satisfying $Q_1, R_1 \preceq \bar{\varepsilon} I$ embeds into
`bloStationarySet` whenever $0 < \underline{\varepsilon} \le 1$. -/
theorem kktIOCSolutionSet_subset_bloStationarySet {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε_pos : 0 < ε_low) (hε_le : ε_low ≤ 1)
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q₁ : Matrix (Fin p) (Fin p) ℝ} {R₁ : Matrix (Fin m) (Fin m) ℝ}
    (hSol : (Q₁, R₁) ∈ kktIOCSolutionSet K_p K_f z_ini u_tilde)
    (hQ_ub : Q₁ ≤ ε_high • (1 : Matrix (Fin p) (Fin p) ℝ))
    (hR_ub : R₁ ≤ ε_high • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    WithLp.toLp 2 (weightVech Q₁ R₁) ∈ bloStationarySet ε_low ε_high K_p K_f z_ini u_tilde := by
  obtain ⟨κ, hOpt⟩ := mem_kktIOCSolutionSet_iff.mp hSol
  have hFeas := (isSimplifiedIOCOptimal_iff.mp hOpt).1
  obtain ⟨hQ_pd, hR_pd⟩ := posDef_of_isSimplifiedIOCFeasible hFeas
  have hQ_symm : Q₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_pd.1
  have hR_symm : R₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_pd.1
  obtain ⟨hRes, hLow, _⟩ := isSimplifiedIOCFeasible_iff.mp hFeas
  obtain ⟨hQ_one, hR_one⟩ := one_le_blockDiagPair_iff.mp hLow
  let θ₁ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
    WithLp.toLp 2 (weightVech Q₁ R₁)
  have hQ_eq : symmQOfParam θ₁.ofLp = Q₁ := symmQOfParam_weightVech hQ_symm R₁
  have hR_eq : symmROfParam θ₁.ofLp = R₁ := symmROfParam_weightVech Q₁ hR_symm
  have hmem_set : θ₁ ∈ bilevelParamSet p m ε_low ε_high := by
    rw [mem_bilevelParamSet_iff, hQ_eq, hR_eq]
    exact ⟨loewner_smul_one_le_of_le hQ_symm hε_le (by rwa [one_smul]), hQ_ub,
      loewner_smul_one_le_of_le hR_symm hε_le (by rwa [one_smul]), hR_ub⟩
  have hmem_cone := bilevelParamSet_subset_posDefParamCone hε_pos hmem_set
  have hRes' : simplifiedResidual (symmQOfParam θ₁.ofLp) (symmROfParam θ₁.ofLp)
      K_p K_f z_ini u_tilde = 0 := by rwa [hQ_eq, hR_eq]
  have hzero := innerOptInput_eq_of_simplifiedResidual_eq_zero hmem_cone hRes'
  refine ⟨hmem_set, bilevelGrad_eq_zero_of_simplifiedResidual_eq_zero hmem_cone hRes', fun δ ↦ ?_⟩
  rw [(bilevelObjectiveHessian_at_zeroResidual K_p K_f z_ini u_tilde hzero δ).2]; positivity

/-- Rescaled inclusion $\mathcal{I}_1 \to \mathcal{I}_2$: for any $0 < \underline{\varepsilon}$ and
any KKT-IOC solution $(Q_1, R_1) \in \mathcal{I}_1$ with $Q_1, R_1 \preceq \kappa I$ and
$\kappa \le \bar{\varepsilon}/\underline{\varepsilon}$, the positive rescaling
$\theta_1 = \underline{\varepsilon}\,\mathrm{col}(\mathrm{vech}(Q_1), \mathrm{vech}(R_1))$ lies in
`bloStationarySet`, attains zero bilevel loss and gradient, and under $\dim \ker \tilde{\Phi} = 1$
has strictly positive Hessian curvature transverse to $\theta_1$. -/
theorem kktIOCSolutionSet_rescaled_mem_bloStationarySet {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} {ε_low ε_high κ : ℝ} (hε_pos : 0 < ε_low)
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q₁ : Matrix (Fin p) (Fin p) ℝ} {R₁ : Matrix (Fin m) (Fin m) ℝ}
    (hSol : (Q₁, R₁) ∈ kktIOCSolutionSet K_p K_f z_ini u_tilde)
    (hQ_κ : Q₁ ≤ κ • (1 : Matrix (Fin p) (Fin p) ℝ))
    (hR_κ : R₁ ≤ κ • (1 : Matrix (Fin m) (Fin m) ℝ))
    (hκ_le : κ ≤ ε_high / ε_low) :
    let θ₁ := ε_low • WithLp.toLp 2 (weightVech Q₁ R₁)
    θ₁ ∈ bloStationarySet ε_low ε_high K_p K_f z_ini u_tilde ∧
      bilevelObjective K_p K_f z_ini u_tilde θ₁ = 0 ∧
      bilevelGrad K_p K_f z_ini u_tilde θ₁ = 0 ∧
      (Module.finrank ℝ
          (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1 →
        ∀ δ, ⟪δ, θ₁⟫_ℝ = 0 → δ ≠ 0 →
          0 < ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ₁ δ⟫_ℝ) := by
  intro θ₁
  obtain ⟨κ₀, hOpt⟩ := mem_kktIOCSolutionSet_iff.mp hSol
  have hFeas := (isSimplifiedIOCOptimal_iff.mp hOpt).1
  obtain ⟨hQ_pd, hR_pd⟩ := posDef_of_isSimplifiedIOCFeasible hFeas
  have hQ_symm : Q₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_pd.1
  have hR_symm : R₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_pd.1
  obtain ⟨hRes, hLow, _⟩ := isSimplifiedIOCFeasible_iff.mp hFeas
  obtain ⟨hQ_one, hR_one⟩ := one_le_blockDiagPair_iff.mp hLow
  have hQ_eq : symmQOfParam θ₁.ofLp = ε_low • Q₁ := by
    change symmQOfParam (ε_low • weightVech Q₁ R₁) = ε_low • Q₁
    rw [symmQOfParam_smul, symmQOfParam_weightVech hQ_symm R₁]
  have hR_eq : symmROfParam θ₁.ofLp = ε_low • R₁ := by
    change symmROfParam (ε_low • weightVech Q₁ R₁) = ε_low • R₁
    rw [symmROfParam_smul, symmROfParam_weightVech Q₁ hR_symm]
  have hεk : ε_low * κ ≤ ε_high := by
    have := mul_le_mul_of_nonneg_left hκ_le hε_pos.le
    rwa [mul_div_cancel₀ _ hε_pos.ne'] at this
  have hQ_bds := loewner_smul_pos_bounds hQ_symm hε_pos (a := 1) (by rwa [one_smul]) hQ_κ
  have hR_bds := loewner_smul_pos_bounds hR_symm hε_pos (a := 1) (by rwa [one_smul]) hR_κ
  have hmem_set : θ₁ ∈ bilevelParamSet p m ε_low ε_high := by
    rw [mem_bilevelParamSet_iff, hQ_eq, hR_eq]
    exact ⟨by simpa using hQ_bds.1,
      loewner_le_smul_one_of_le (by rw [Matrix.IsSymm, Matrix.transpose_smul, hQ_symm.eq])
        hεk hQ_bds.2,
      by simpa using hR_bds.1,
      loewner_le_smul_one_of_le (by rw [Matrix.IsSymm, Matrix.transpose_smul, hR_symm.eq])
        hεk hR_bds.2⟩
  have hmem_cone := bilevelParamSet_subset_posDefParamCone hε_pos hmem_set
  have hbase_cone : WithLp.toLp 2 (weightVech Q₁ R₁) ∈ posDefParamCone p m := by
    rw [mem_posDefParamCone_iff, symmQOfParam_weightVech hQ_symm R₁,
      symmROfParam_weightVech Q₁ hR_symm]
    exact ⟨hQ_pd, hR_pd⟩
  have hzero : innerOptInput K_p K_f z_ini θ₁ = WithLp.toLp 2 u_tilde := by
    dsimp only [θ₁]
    rw [innerOptInput_smul_pos K_p K_f z_ini hbase_cone hε_pos]
    exact innerOptInput_eq_of_simplifiedResidual_eq_zero hbase_cone (by
      rwa [symmQOfParam_weightVech hQ_symm R₁, symmROfParam_weightVech Q₁ hR_symm])
  have hRes' : simplifiedResidual (symmQOfParam θ₁.ofLp) (symmROfParam θ₁.ofLp)
      K_p K_f z_ini u_tilde = 0 := by
    simpa [hzero] using simplifiedResidual_innerOptInput_eq_zero K_p K_f z_ini hmem_cone
  have hgrad0 := bilevelGrad_eq_zero_of_simplifiedResidual_eq_zero hmem_cone hRes'
  refine ⟨⟨hmem_set, hgrad0, fun δ ↦ ?_⟩,
    (bilevelObjective_eq_zero_iff K_p K_f z_ini u_tilde θ₁).mpr hzero, hgrad0,
    fun hKer ↦ (bilevelObjectiveHessian_transverse_pos_of_identifiable
      K_p K_f z_ini u_tilde hmem_cone hzero hKer).2⟩
  rw [(bilevelObjectiveHessian_at_zeroResidual K_p K_f z_ini u_tilde hzero δ).2]; positivity

/-- Set-theoretic taxonomy ($\mathcal{I}_1 \subseteq \Theta$): in the noiseless identifiable regime
($\dim \ker \tilde{\Phi} = 1$), every KKT-based 3DIOC solution lies in the true scaling-invariant
set $\Theta$. -/
theorem kktIOCSolutionSet_subset_scalingInvariantSet_of_identifiable {ι_ini : Type*}
    [Fintype ι_ini] {N m p : ℕ} (hmp : 0 < m + p)
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {Q_true : Matrix (Fin p) (Fin p) ℝ} {R_true : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q_true.PosDef) (hR : R_true.PosDef)
    (hRes : simplifiedResidual Q_true R_true K_p K_f z_ini u_tilde = 0)
    (hKer : Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1) :
    kktIOCSolutionSet K_p K_f z_ini u_tilde ⊆ scalingInvariantSet Q_true R_true := by
  obtain ⟨_, _, _, hsub⟩ := kktIOCSolutionSet_eq_singleton_and_subset hmp hQ hR hRes hKer
  exact hsub

/-- Table 1 ($\mathcal{I}_2 \not\subseteq \Theta$) and Appendix G (`main.tex:1331`) witness in the
noise-free identifiable minimal-LTI regime: on a controllable and observable $1$D minimal LTI
system with persistently exciting offline data, exact forward-LQ-optimal expert trajectory, and
full identifiability $\dim \ker \tilde{\Phi} = 1$, there exists a global constrained minimizer
$\theta_2 \in \mathcal{D}$ of Problem 5 that is stationary for Algorithm 2's projected gradient
descent ($\mathcal{G}_\alpha(\theta_2) = 0$ for every $\alpha > 0$ and
$-\nabla \mathcal{S}(\theta_2) \in N_{\mathcal{D}}(\theta_2)$), yet attains strictly positive
bilevel loss $\mathcal{S}(\theta_2) > 0$, violates the simplified KKT equation `(11)`
(`simplifiedResidual ≠ 0`), and lies outside both `kktIOCSolutionSet` and
`scalingInvariantSet Q_true R_true`. -/
theorem exists_identifiable_bloProjectedStationary_not_in_scalingInvariantSet :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (u_d : Fin 5 → Fin 1 → ℝ) (y_d : Fin 5 → Fin 1 → ℝ)
      (Q_true : Matrix (Fin 1) (Fin 1) ℝ) (R_true : Matrix (Fin 1) (Fin 1) ℝ)
      (x_bar : Fin 1 → ℝ) (u_o : Fin 2 → Fin 1 → ℝ) (y_o : Fin 2 → Fin 1 → ℝ)
      (θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1)),
      let K_p := predictorKp 1 1 5 (by omega) u_d y_d
      let K_f := predictorKf 1 1 5 (by omega) u_d y_d
      let z_ini := stackInitIO (prefixSeq (L₁ := 1) (L₂ := 1) u_o)
        (prefixSeq (L₁ := 1) (L₂ := 1) y_o)
      let u_tilde := stackSeq (suffixSeq (L₁ := 1) (L₂ := 1) u_o)
      IsMinimalRealization A B C ∧
        systemLag A C = 1 ∧
        IsLTITrajectory A B C D 5 u_d y_d ∧
        IsPersistentlyExciting 3 5 (by omega) (by omega) u_d ∧
        (offlineDataMatrix 1 1 5 (by omega) u_d y_d).rank = 1 * (1 + 1) + 1 ∧
        Q_true.PosDef ∧ R_true.PosDef ∧
        IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o ∧
        IsSimplifiedLQOptimal Q_true R_true K_p K_f z_ini u_tilde ∧
        Module.finrank ℝ
          (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1 ∧
        θ₂ ∈ bilevelParamSet 1 1 1 2 ∧
        (∀ η ∈ bilevelParamSet 1 1 1 2,
          bilevelObjective K_p K_f z_ini u_tilde θ₂ ≤
            bilevelObjective K_p K_f z_ini u_tilde η) ∧
        (∀ α > 0, projGradMapping 1 2 K_p K_f z_ini u_tilde α θ₂ = 0) ∧
        -bilevelGrad K_p K_f z_ini u_tilde θ₂ ∈
          Optimization.normalCone (bilevelParamSet 1 1 1 2) θ₂ ∧
        0 < bilevelObjective K_p K_f z_ini u_tilde θ₂ ∧
        simplifiedResidual (symmQOfParam θ₂.ofLp) (symmROfParam θ₂.ofLp)
          K_p K_f z_ini u_tilde ≠ 0 ∧
        (symmQOfParam θ₂.ofLp, symmROfParam θ₂.ofLp) ∉
          kktIOCSolutionSet K_p K_f z_ini u_tilde ∧
        (symmQOfParam θ₂.ofLp, symmROfParam θ₂.ofLp) ∉
          scalingInvariantSet Q_true R_true := by
  obtain ⟨A, B, C, D, u_d, y_d, Q_true, R_true, x_bar, u_o, y_o, θ₀, u₀,
    hMin, hLag, hTraj, hPE, hRank, hQ_pd, hR_pd, hFwdOpt, hSimOpt,
    hθ₀_mem, hθ₀_min, hAll⟩ := theorem2_boundary_counterexample
  let K_p := predictorKp 1 1 5 (by omega) u_d y_d
  let K_f := predictorKf 1 1 5 (by omega) u_d y_d
  let z_ini := stackInitIO (prefixSeq (L₁ := 1) (L₂ := 1) u_o)
    (prefixSeq (L₁ := 1) (L₂ := 1) y_o)
  let u_tilde := stackSeq (suffixSeq (L₁ := 1) (L₂ := 1) u_o)
  have hPG : ∀ α > 0, projGradMapping 1 2 K_p K_f z_ini u_tilde α θ₀ = 0 := fun α hα ↦
    (hAll α 1 (fun k ↦ (1 / 2 : ℝ) ^ k) hα (by norm_num) (fun _ ↦ by positivity)
      summable_geometric_two).2.2.1
  have h1 := hAll 1 1 (fun k ↦ (1 / 2 : ℝ) ^ k) (by norm_num) (by norm_num)
    (fun _ ↦ by positivity) summable_geometric_two
  have hNC : -bilevelGrad K_p K_f z_ini u_tilde θ₀ ∈
      Optimization.normalCone (bilevelParamSet 1 1 1 2) θ₀ := h1.2.2.2.1
  have hGradPos : 0 < ‖bilevelGrad K_p K_f z_ini u_tilde θ₀‖ := h1.2.2.2.2.1 0
  have hθ₀_cone := bilevelParamSet_subset_posDefParamCone (by norm_num) hθ₀_mem
  have hQ_symm : Q_true.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_pd.1
  have hR_symm : R_true.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_pd.1
  have hRes_true : simplifiedResidual Q_true R_true K_p K_f z_ini u_tilde = 0 :=
    (isSimplifiedLQOptimal_iff_simplifiedResidual_eq_zero hQ_pd.posSemidef hR_pd.posSemidef
      K_p K_f z_ini u_tilde).mp hSimOpt
  have hRes_ne : simplifiedResidual (symmQOfParam θ₀.ofLp) (symmROfParam θ₀.ofLp)
      K_p K_f z_ini u_tilde ≠ 0 := fun h0 ↦ by
    have hgrad := bilevelGrad_eq_zero_of_simplifiedResidual_eq_zero hθ₀_cone h0
    rw [hgrad, norm_zero] at hGradPos
    exact lt_irrefl _ hGradPos
  have hObjPos : 0 < bilevelObjective K_p K_f z_ini u_tilde θ₀ := by
    have hnn : 0 ≤ bilevelObjective K_p K_f z_ini u_tilde θ₀ := by
      rw [bilevelObjective_apply]; positivity
    refine lt_of_le_of_ne hnn fun h0 ↦ hRes_ne ?_
    have hzero := (bilevelObjective_eq_zero_iff K_p K_f z_ini u_tilde θ₀).mp h0.symm
    simpa [hzero] using simplifiedResidual_innerOptInput_eq_zero K_p K_f z_ini hθ₀_cone
  have hNotKKT : (symmQOfParam θ₀.ofLp, symmROfParam θ₀.ofLp) ∉
      kktIOCSolutionSet K_p K_f z_ini u_tilde := by
    intro hmem
    obtain ⟨κ, hOpt⟩ := mem_kktIOCSolutionSet_iff.mp hmem
    exact hRes_ne (isSimplifiedIOCFeasible_iff.mp (isSimplifiedIOCOptimal_iff.mp hOpt).1).1
  have hNotTheta : (symmQOfParam θ₀.ofLp, symmROfParam θ₀.ofLp) ∉
      scalingInvariantSet Q_true R_true := by
    rw [mem_scalingInvariantSet_iff]
    rintro ⟨α, _, hpair⟩
    obtain ⟨hQeq, hReq⟩ := Prod.mk.inj hpair
    apply hRes_ne
    rw [hQeq, hReq]
    have hαQ : (α • Q_true).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_smul, hQ_symm.eq]
    have hαR : (α • R_true).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_smul, hR_symm.eq]
    rw [← simplifiedPhiMatrix_mulVec_weightVech hαQ hαR, weightVech_smul, Matrix.mulVec_smul,
      simplifiedPhiMatrix_mulVec_weightVech hQ_symm hR_symm, hRes_true, smul_zero]
  have hKer : Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1 := by
    let f := (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin
    have hmem_true : weightVech Q_true R_true ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        simplifiedPhiMatrix_mulVec_weightVech hQ_symm hR_symm, hRes_true]
    have hne_true : weightVech Q_true R_true ≠ 0 := by
      intro h0
      have hQ0 : Q_true = 0 := by
        rw [← symmQOfParam_weightVech hQ_symm R_true, h0]
        simpa using symmQOfParam_smul (0 : ℝ)
          (0 : TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1 → ℝ)
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ_pd).2
        (x := Pi.single (0 : Fin 1) (1 : ℝ))
        (by intro h; have := congrFun h 0; simp at this)
      rw [hQ0, Matrix.zero_mulVec, dotProduct_zero] at hpos
      exact lt_irrefl _ hpos
    have h1_le : 1 ≤ Module.finrank ℝ (LinearMap.ker f) :=
      (finrank_span_singleton hne_true).symm.trans_le
        (Submodule.finrank_mono (Submodule.span_le.mpr (by simpa using hmem_true)))
    have hnot_mem : θ₀.ofLp ∉ LinearMap.ker f := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplifiedPhiMatrix_mulVec]
      exact hRes_ne
    have hne_top : LinearMap.ker f ≠ ⊤ := fun htop ↦ hnot_mem (by rw [htop]; trivial)
    have hlt : Module.finrank ℝ (LinearMap.ker f) <
        Module.finrank ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1 → ℝ) :=
      Submodule.finrank_lt hne_top
    have hdim : Module.finrank ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1 → ℝ) = 2 := by
      rw [Module.finrank_pi, Fintype.card_sum]
      decide
    change Module.finrank ℝ (LinearMap.ker f) = 1
    omega
  exact ⟨A, B, C, D, u_d, y_d, Q_true, R_true, x_bar, u_o, y_o, θ₀,
    hMin, hLag, hTraj, hPE, hRank, hQ_pd, hR_pd, hFwdOpt, hSimOpt, hKer,
    hθ₀_mem, hθ₀_min, hPG, hNC, hObjPos, hRes_ne, hNotKKT, hNotTheta⟩

/-- Unconstrained interior-stationary separation witness in the unidentifiable regime: on
$p = 2, m = 1, N = 1$ where $(Q_{\mathrm{true}}, R_{\mathrm{true}}) = (I_2, I_1)$ belongs to
`kktIOCSolutionSet`,
$\theta_2 = \mathrm{col}(\mathrm{vech}(\mathrm{diag}(1, 2)), \mathrm{vech}(I_1))$ lies in
`bloStationarySet` yet outside both `kktIOCSolutionSet` and `scalingInvariantSet Q_true R_true`.
(For Table 1's noise-free identifiable minimal-LTI regime and Appendix G's failure of simplified
KKT eq. `(11)`, see `exists_identifiable_bloProjectedStationary_not_in_scalingInvariantSet`.) -/
theorem exists_bloStationary_not_in_scalingInvariantSet :
    ∃ (K_p : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ)
      (K_f : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℝ)
      (z_ini : Fin 1 → ℝ) (u_tilde : Fin 1 × Fin 1 → ℝ)
      (Q_true : Matrix (Fin 2) (Fin 2) ℝ) (R_true : Matrix (Fin 1) (Fin 1) ℝ)
      (θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle 2 ⊕ TauCeti.upperTriangle 1)),
      Q_true.PosDef ∧ R_true.PosDef ∧
        IsSimplifiedLQOptimal Q_true R_true K_p K_f z_ini u_tilde ∧
        (Q_true, R_true) ∈ kktIOCSolutionSet K_p K_f z_ini u_tilde ∧
        θ₂ ∈ bloStationarySet (1 / 2) 3 K_p K_f z_ini u_tilde ∧
        (symmQOfParam θ₂.ofLp, symmROfParam θ₂.ofLp) ∉
          kktIOCSolutionSet K_p K_f z_ini u_tilde ∧
        (symmQOfParam θ₂.ofLp, symmROfParam θ₂.ofLp) ∉
          scalingInvariantSet Q_true R_true := by
  let K_p : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ := Matrix.of fun q _ ↦ if q.2 = 0 then 1 else 0
  let K_f : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℝ :=
    Matrix.of fun q _ ↦ if q.2 = 0 then 1 else 0
  let z_ini : Fin 1 → ℝ := fun _ ↦ 1
  let u_tilde : Fin 1 × Fin 1 → ℝ := fun _ ↦ -1 / 2
  let Q_true : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R_true : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let R₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle 2 ⊕ TauCeti.upperTriangle 1) :=
    WithLp.toLp 2 (weightVech Q₂ R₂)
  have hQ₂_symm : Q₂.IsSymm := Matrix.isSymm_diagonal _
  have hRes_true : simplifiedResidual Q_true R_true K_p K_f z_ini u_tilde = 0 := by
    ext ⟨t, i⟩; fin_cases t; fin_cases i
    rw [simplifiedResidual_of_isSymm Matrix.isSymm_one, predictedOutput_def]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      blockDiagWeight_apply, K_p, K_f, z_ini, u_tilde, R_true]; norm_num
  have hRes₂ : simplifiedResidual Q₂ R₂ K_p K_f z_ini u_tilde = 0 := by
    ext ⟨t, i⟩; fin_cases t; fin_cases i
    rw [simplifiedResidual_of_isSymm hQ₂_symm, predictedOutput_def]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      blockDiagWeight_apply, K_p, K_f, z_ini, u_tilde, Q₂, R₂]; norm_num
  have hFeas_true : IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q_true R_true 1 := by
    rw [isSimplifiedIOCFeasible_iff, one_le_blockDiagPair_iff, blockDiagPair_le_smul_one_iff]
    exact ⟨hRes_true, ⟨le_rfl, le_rfl⟩, ⟨by simp [Q_true], by simp [R_true]⟩⟩
  have hSol_true : (Q_true, R_true) ∈ kktIOCSolutionSet K_p K_f z_ini u_tilde := by
    refine mem_kktIOCSolutionSet_iff.mpr ⟨1, isSimplifiedIOCOptimal_iff.mpr ⟨hFeas_true, ?_⟩⟩
    intro Q' R' κ' hFeas'
    obtain ⟨_, hR'_pd⟩ := posDef_of_isSimplifiedIOCFeasible hFeas'
    have hR'_symm : R'.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR'_pd.1
    obtain ⟨_, hLow', hHigh'⟩ := isSimplifiedIOCFeasible_iff.mp hFeas'
    have h1 := (diag_bounds_of_loewner hR'_symm (a := 1) (b := κ') 0).1
      (by simpa using (one_le_blockDiagPair_iff.mp hLow').2)
    have h2 := (diag_bounds_of_loewner hR'_symm (a := 1) (b := κ') 0).2
      (blockDiagPair_le_smul_one_iff.mp hHigh').2
    nlinarith
  have hQ₂_eq : symmQOfParam θ₂.ofLp = Q₂ := symmQOfParam_weightVech hQ₂_symm R₂
  have hR₂_eq : symmROfParam θ₂.ofLp = R₂ := symmROfParam_weightVech Q₂ Matrix.isSymm_one
  have hθ₂_set : θ₂ ∈ bilevelParamSet 2 1 (1 / 2) 3 := by
    rw [mem_bilevelParamSet_iff, hQ₂_eq, hR₂_eq]
    have hq := loewner_diag_bounds (d := ![1, 2]) (a := 1 / 2) (b := 3)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    have hr := loewner_one_bounds (k := 1) (a := 1 / 2) (b := 3) (by norm_num) (by norm_num)
    exact ⟨hq.1, hq.2, hr.1, hr.2⟩
  have hθ₂_cone := bilevelParamSet_subset_posDefParamCone (by norm_num) hθ₂_set
  have hRes₂' : simplifiedResidual (symmQOfParam θ₂.ofLp) (symmROfParam θ₂.ofLp)
      K_p K_f z_ini u_tilde = 0 := by rwa [hQ₂_eq, hR₂_eq]
  have hzero₂ := innerOptInput_eq_of_simplifiedResidual_eq_zero hθ₂_cone hRes₂'
  have hθ₂_stat : θ₂ ∈ bloStationarySet (1 / 2) 3 K_p K_f z_ini u_tilde := by
    refine ⟨hθ₂_set, bilevelGrad_eq_zero_of_simplifiedResidual_eq_zero hθ₂_cone hRes₂', fun δ ↦ ?_⟩
    rw [(bilevelObjectiveHessian_at_zeroResidual K_p K_f z_ini u_tilde hzero₂ δ).2]; positivity
  have hNotKKT : (symmQOfParam θ₂.ofLp, symmROfParam θ₂.ofLp) ∉
      kktIOCSolutionSet K_p K_f z_ini u_tilde := by
    rw [hQ₂_eq, hR₂_eq]; intro hmem
    obtain ⟨κ, hOpt⟩ := mem_kktIOCSolutionSet_iff.mp hmem
    have hκ_le : κ ^ 2 ≤ 1 ^ 2 := (isSimplifiedIOCOptimal_iff.mp hOpt).2 Q_true R_true 1 hFeas_true
    have h2_le := (diag_bounds_of_loewner hQ₂_symm (a := 0) (b := κ) 1).2
      (blockDiagPair_le_smul_one_iff.mp
        (isSimplifiedIOCFeasible_iff.mp (isSimplifiedIOCOptimal_iff.mp hOpt).1).2.2).1
    simp [Q₂] at h2_le; nlinarith
  have hNotTheta : (symmQOfParam θ₂.ofLp, symmROfParam θ₂.ofLp) ∉
      scalingInvariantSet Q_true R_true := by
    rw [hQ₂_eq, hR₂_eq, mem_scalingInvariantSet_iff]
    rintro ⟨α, _, hpair⟩
    have hQeq : Q₂ = α • Q_true := congrArg Prod.fst hpair
    have h00 := congrFun (congrFun hQeq 0) 0; have h11 := congrFun (congrFun hQeq 1) 1
    simp [Q₂, Q_true] at h00 h11; linarith
  exact ⟨K_p, K_f, z_ini, u_tilde, Q_true, R_true, θ₂, Matrix.PosDef.one, Matrix.PosDef.one,
    (isSimplifiedLQOptimal_iff_simplifiedResidual_eq_zero Matrix.PosDef.one.posSemidef
      Matrix.PosDef.one.posSemidef K_p K_f z_ini u_tilde).mpr hRes_true,
    hSol_true, hθ₂_stat, hNotKKT, hNotTheta⟩

/-! ### 2. Case 2: Noisy Weighted-Residual Identity and Non-Equivalence -/

/-- Exact weighted-residual identity: for every $\theta \in \mathrm{posDefParamCone}$ and every
(possibly noisy) observed input trajectory $u^p$, the bilevel imitation loss equals the squared
Euclidean norm of the simplified KKT residual pre-weighted by
$(K_f^T \mathcal{Q}(\theta) K_f + \mathcal{R}(\theta))^{-1}$. -/
theorem bilevelObjective_eq_norm_invHessian_simplifiedResidual_sq {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    bilevelObjective K_p K_f z_ini u_p θ =
      ‖((bilevelHessianMat K_f θ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp)
          K_p K_f z_ini u_p))‖ ^ 2 := by
  rw [bilevelObjective_apply]; congr 2; ext q
  change u_p q - (innerOptInput K_p K_f z_ini θ).ofLp q =
    ((bilevelHessianMat K_f θ)⁻¹ *ᵥ
      simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini u_p) q
  have hres : simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini u_p =
      bilevelHessianMat K_f θ *ᵥ u_p +
        K_fᵀ *ᵥ (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ (K_p *ᵥ z_ini)) := by
    rw [simplifiedResidual_def, bilevelHessianMat_def,
      (isSymm_blockDiagWeight N (isSymm_symmQOfParam θ.ofLp)).eq, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  rw [hres, Matrix.mulVec_add, Matrix.mulVec_mulVec, inv_mul_bilevelHessianMat K_f hθ,
    Matrix.one_mulVec, innerOptInput_apply, Pi.add_apply, sub_neg_eq_add]

private lemma ltiOutput_zero_one_one_one (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    (ltiOutput (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 x₀ u 0 = x₀ + u 0) ∧
    (∀ k : ℕ, ltiOutput (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 x₀ u (k + 1) = u k + u (k + 1)) := by
  refine ⟨by rw [ltiOutput_def, Matrix.controlTrajectory_zero]; simp,
    fun k ↦ by rw [ltiOutput_def, Matrix.controlTrajectory_succ]; simp⟩

/-- Non-equivalence of noisy KKT-based 3DIOC and noisy BLO-IOC under observation noise: concrete
minimal controllable and observable 1D LTI noisy witness with persistently exciting offline data,
exact forward-LQ-optimal noiseless expert trajectory $(u_o, y_o)$, noisy observation $u_p \neq
\tilde{u}$ whose simplified regressor has trivial kernel (no nonzero PSD $(Q, R)$ has zero
residual), parameter bounds $0 < \underline{\varepsilon} \le \varepsilon$ and
$1 \le \bar{\varepsilon}$ containing the full noisy spectrahedron (and the KKT minimizer's
scaling ray), strictly positive noisy KKT optimal objective, and attainment of both global optima,
yet no global minimizer of the bilevel problem is positively proportional to any global minimizer
of the noisy KKT problem. -/
theorem noisy_kkt_bilevel_nonequivalent :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (u_d : Fin 7 → Fin 1 → ℝ) (y_d : Fin 7 → Fin 1 → ℝ)
      (Q_true : Matrix (Fin 1) (Fin 1) ℝ) (R_true : Matrix (Fin 1) (Fin 1) ℝ)
      (x_bar : Fin 1 → ℝ) (u_o : Fin (1 + 2) → Fin 1 → ℝ) (y_o : Fin (1 + 2) → Fin 1 → ℝ)
      (u_p : Fin 2 × Fin 1 → ℝ) (ε ε_low ε_high : ℝ),
      let hLT : 1 + 2 ≤ 7 := by omega
      let K_p := predictorKp 1 2 7 hLT u_d y_d
      let K_f := predictorKf 1 2 7 hLT u_d y_d
      let z_ini := stackInitIO (prefixSeq (L₁ := 1) (L₂ := 2) u_o)
        (prefixSeq (L₁ := 1) (L₂ := 2) y_o)
      let u_tilde := stackSeq (suffixSeq (L₁ := 1) (L₂ := 2) u_o)
      IsMinimalRealization A B C ∧
        systemLag A C = 1 ∧
        IsLTITrajectory A B C D 7 u_d y_d ∧
        IsPersistentlyExciting 4 7 (by omega) (by omega) u_d ∧
        (offlineDataMatrix 1 2 7 hLT u_d y_d).rank = 1 * (1 + 2) + 1 ∧
        Q_true.PosDef ∧ R_true.PosDef ∧
        IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o ∧
        u_p ≠ u_tilde ∧
        LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_p).mulVecLin = ⊥ ∧
        0 < ε ∧ 0 < ε_low ∧ ε_low ≤ ε ∧ 1 ≤ ε_high ∧ ε_low < ε_high ∧
        (∀ Q R, (Q, R) ∈ noisySpectrahedron 1 1 ε →
          WithLp.toLp 2 (weightVech Q R) ∈ bilevelParamSet 1 1 ε_low ε_high) ∧
        (∃ Q_kkt R_kkt, IsNoisyKKTOptimal K_p K_f z_ini u_p ε Q_kkt R_kkt ∧
          0 < noisyKKTObjective K_p K_f z_ini u_p Q_kkt R_kkt) ∧
        (∃ θ_blo ∈ bilevelParamSet 1 1 ε_low ε_high,
          ∀ η ∈ bilevelParamSet 1 1 ε_low ε_high,
            bilevelObjective K_p K_f z_ini u_p θ_blo ≤
              bilevelObjective K_p K_f z_ini u_p η) ∧
        ∀ Q_kkt R_kkt θ_blo,
          IsNoisyKKTOptimal K_p K_f z_ini u_p ε Q_kkt R_kkt →
          θ_blo ∈ bilevelParamSet 1 1 ε_low ε_high →
          (∀ η ∈ bilevelParamSet 1 1 ε_low ε_high,
            bilevelObjective K_p K_f z_ini u_p θ_blo ≤
              bilevelObjective K_p K_f z_ini u_p η) →
          (symmQOfParam θ_blo.ofLp, symmROfParam θ_blo.ofLp) ∉
            scalingInvariantSet Q_kkt R_kkt := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let u_d : Fin 7 → Fin 1 → ℝ := fun t _ ↦ if (t : ℕ) = 3 then 1 else 0
  let y_d : Fin 7 → Fin 1 → ℝ := fun k ↦ ltiOutput A B C D 0 (extendFinSeq u_d) k
  let Q_true : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R_true : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x_bar : Fin 1 → ℝ := fun _ ↦ -13 / 5
  let u_o : Fin (1 + 2) → Fin 1 → ℝ := fun k _ ↦ ![1, -2 / 5, 1 / 5] k
  let y_o : Fin (1 + 2) → Fin 1 → ℝ := fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u_o) k
  let u_p : Fin 2 × Fin 1 → ℝ := fun q ↦ if q.1 = 1 then 1 else 0
  let hLT : 1 + 2 ≤ 7 := by omega
  let K_p := predictorKp 1 2 7 hLT u_d y_d
  let K_f := predictorKf 1 2 7 hLT u_d y_d
  let u_ini : Fin 1 → Fin 1 → ℝ := prefixSeq (L₁ := 1) (L₂ := 2) u_o
  let y_ini : Fin 1 → Fin 1 → ℝ := prefixSeq (L₁ := 1) (L₂ := 2) y_o
  let z_ini := stackInitIO u_ini y_ini
  let u_tilde := stackSeq (suffixSeq (L₁ := 1) (L₂ := 2) u_o)
  have hCtrl : Matrix.IsControllable A B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank, Matrix.rank_eq_card_iff_vecMul_injective]
    intro v₁ v₂ hv; have hv0 := congrFun hv (0, 0)
    ext i; obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa [A, B, Matrix.vecMul, dotProduct] using hv0
  have hObs : Matrix.IsObservable A C := by
    rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
      Matrix.observabilityRank_eq_rank, Matrix.rank_eq_card_iff_mulVec_injective]
    intro v₁ v₂ hv; have hv0 := congrFun hv (0, 0)
    ext i; obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa [A, C, Matrix.mulVec, dotProduct] using hv0
  have hLag : systemLag A C = 1 :=
    le_antisymm (systemLag_le_dim hObs (by omega)) (one_le_systemLag hObs)
  have hTraj : IsLTITrajectory A B C D 7 u_d y_d := ⟨0, fun _ ↦ rfl⟩
  have hPE4 : IsPersistentlyExciting 4 7 (by omega) (by omega) u_d := by
    rw [isPersistentlyExciting_iff_vecMul_injective]
    intro v₁ v₂ hv
    have hc0 := congrFun hv 0; have hc1 := congrFun hv 1
    have hc2 := congrFun hv 2; have hc3 := congrFun hv 3
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_one, inputHankel_apply, u_d] at hc0 hc1 hc2 hc3
    ext ⟨t, i⟩; obtain rfl : i = 0 := Subsingleton.elim _ _; fin_cases t
    · simpa using hc3
    · simpa using hc2
    · simpa using hc1
    · simpa using hc0
  have hRank_off : (offlineDataMatrix 1 2 7 hLT u_d y_d).rank = 1 * (1 + 2) + 1 := by
    rw [rank_offlineDataMatrix]
    exact (generalized_fundamental_lemma hObs hTraj (by omega) (by omega)).mp
      (willems_fundamental_lemma hCtrl hTraj (L := 3) (by omega) (by omega) hPE4)
  have hQ_pd : Q_true.PosDef := Matrix.PosDef.one
  have hR_pd : R_true.PosDef := Matrix.PosDef.one
  have hFwdOpt : IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o := by
    rw [isForwardLQOptimal_def]; refine ⟨fun _ ↦ rfl, fun u ↦ ?_⟩
    have hcost : ∀ (w : Fin 3 → Fin 1 → ℝ),
        forwardLQCost Q_true R_true w (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq w) k) =
          (-13 / 5 + w 0 0) ^ 2 + (w 0 0) ^ 2 + (w 0 0 + w 1 0) ^ 2 +
            (w 1 0) ^ 2 + (w 1 0 + w 2 0) ^ 2 + (w 2 0) ^ 2 := fun w ↦ by
      have h0 : ltiOutput A B C D x_bar (extendFinSeq w) 0 0 = -13 / 5 + w 0 0 := by
        dsimp [A, B, C, D]; rw [(ltiOutput_zero_one_one_one x_bar _).1, Pi.add_apply,
          extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 3)]; rfl
      have h1 : ltiOutput A B C D x_bar (extendFinSeq w) 1 0 = w 0 0 + w 1 0 := by
        dsimp [A, B, C, D]; rw [(ltiOutput_zero_one_one_one x_bar _).2 0, Pi.add_apply,
          extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 3),
          extendFinSeq_of_lt _ (by omega : (1 : ℕ) < 3)]; rfl
      have h2 : ltiOutput A B C D x_bar (extendFinSeq w) 2 0 = w 1 0 + w 2 0 := by
        dsimp [A, B, C, D]; rw [(ltiOutput_zero_one_one_one x_bar _).2 1, Pi.add_apply,
          extendFinSeq_of_lt _ (by omega : (1 : ℕ) < 3),
          extendFinSeq_of_lt _ (by omega : (2 : ℕ) < 3)]; rfl
      rw [forwardLQCost_def, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, dotProduct, Fin.sum_univ_one, Q_true,
        R_true, Matrix.one_mulVec]
      rw [h0, h1, h2]; ring
    change forwardLQCost Q_true R_true u_o
        (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u_o) k) ≤
      forwardLQCost Q_true R_true u (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u) k)
    rw [hcost u_o, hcost u]
    have huo0 : u_o 0 0 = 1 := rfl
    have huo1 : u_o 1 0 = -2 / 5 := rfl
    have huo2 : u_o 2 0 = 1 / 5 := rfl
    rw [huo0, huo1, huo2]
    nlinarith [sq_nonneg (u 0 0 - 1), sq_nonneg (u 0 0 - 1 + (u 1 0 + 2 / 5)),
      sq_nonneg (u 1 0 + 2 / 5), sq_nonneg (u 1 0 + 2 / 5 + (u 2 0 - 1 / 5)),
      sq_nonneg (u 2 0 - 1 / 5)]
  have hu_ne : u_p ≠ u_tilde := by
    intro h
    have h0 := congrFun h (0, 0)
    have hp : u_p (0, 0) = 0 := by simp [u_p]
    have ht : u_tilde (0, 0) = -2 / 5 := by simp [u_tilde, stackSeq_apply, suffixSeq_def, u_o]
    rw [hp, ht] at h0
    norm_num at h0
  have hIni : IsLTITrajectory A B C D 1 u_ini y_ini := ⟨x_bar, fun k ↦ by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    dsimp [u_ini, y_ini, y_o, A, B, C, D]
    rw [prefixSeq_def, prefixSeq_def]; dsimp only
    simp only [Fin.val_castAdd, Fin.val_zero]
    rw [(ltiOutput_zero_one_one_one x_bar _).1, (ltiOutput_zero_one_one_one x_bar _).1]
    simp [extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 1),
      extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 3)]⟩
  have hIni0 : IsLTITrajectory A B C D 1 (0 : Fin 1 → Fin 1 → ℝ) (0 : Fin 1 → Fin 1 → ℝ) :=
    ⟨0, fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      dsimp [A, B, C, D]; rw [(ltiOutput_zero_one_one_one 0 _).1]
      ext j; obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [extendFinSeq_zero]⟩
  have hpred_steps : ∀ {u_p0 y_p0 : Fin 1 → Fin 1 → ℝ},
      IsLTITrajectory A B C D 1 u_p0 y_p0 → ∀ u : Fin 2 × Fin 1 → ℝ,
      let y_es := predictedOutput K_p K_f (stackInitIO u_p0 y_p0) u
      y_es (0, 0) = u_p0 0 0 + u (0, 0) ∧ y_es (1, 0) = u (0, 0) + u (1, 0) := by
    intro u_p0 y_p0 hP0 u y_es
    obtain ⟨x_init, hx_init⟩ := (predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj (by omega)
      (by omega) hRank_off hP0 u).2.1
    have hx0 := congrFun (hx_init (Fin.natAdd 1 (0 : Fin 2))) 0
    have hx1 := congrFun (hx_init (Fin.natAdd 1 (1 : Fin 2))) 0
    rw [concatSeq_natAdd, unstackSeq_apply] at hx0 hx1
    change y_es (0, 0) = ltiOutput A B C D x_init
      (extendFinSeq (concatSeq u_p0 (unstackSeq u))) (0 + 1) 0 at hx0
    change y_es (1, 0) = ltiOutput A B C D x_init
      (extendFinSeq (concatSeq u_p0 (unstackSeq u))) (1 + 1) 0 at hx1
    have ha0 : extendFinSeq (concatSeq u_p0 (unstackSeq u)) (0 + 1) =
        extendFinSeq (unstackSeq u) 0 := extendFinSeq_concatSeq_add u_p0 (unstackSeq u) 0
    have ha1 : extendFinSeq (concatSeq u_p0 (unstackSeq u)) 1 =
        extendFinSeq (unstackSeq u) 0 := extendFinSeq_concatSeq_add u_p0 (unstackSeq u) 0
    have ha2 : extendFinSeq (concatSeq u_p0 (unstackSeq u)) (1 + 1) =
        extendFinSeq (unstackSeq u) 1 := extendFinSeq_concatSeq_add u_p0 (unstackSeq u) 1
    dsimp [A, B, C, D] at hx0 hx1
    rw [(ltiOutput_zero_one_one_one x_init _).2 0, Pi.add_apply,
      extendFinSeq_concatSeq_of_lt _ _ (by omega : 0 < 1), ha0,
      extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 1),
      extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 2)] at hx0
    rw [(ltiOutput_zero_one_one_one x_init _).2 1, Pi.add_apply, ha1, ha2,
      extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 2),
      extendFinSeq_of_lt _ (by omega : (1 : ℕ) < 2)] at hx1
    exact ⟨by simpa using hx0, by simpa using hx1⟩
  have hKpz_eq : K_p *ᵥ z_ini = fun q ↦ if q.1 = 0 then 1 else 0 := by
    obtain ⟨h0, h1⟩ := hpred_steps hIni (0 : Fin 2 × Fin 1 → ℝ)
    have hp : predictedOutput K_p K_f z_ini (0 : Fin 2 × Fin 1 → ℝ) = K_p *ᵥ z_ini := by
      rw [predictedOutput_def, Matrix.mulVec_zero, add_zero]
    rw [hp] at h0 h1
    have hu0 : u_ini 0 0 = 1 := by simp [u_ini, prefixSeq_def, u_o]
    rw [hu0] at h0
    ext ⟨t, i⟩; obtain rfl : i = 0 := Subsingleton.elim _ _; fin_cases t
    · simpa using h0
    · simpa using h1
  have hKf_eq : K_f = Matrix.of fun r c ↦ if c.1 ≤ r.1 then 1 else 0 := by
    have hz0 : stackInitIO (0 : Fin 1 → Fin 1 → ℝ) (0 : Fin 1 → Fin 1 → ℝ) = 0 := by
      ext (q | q) <;> simp
    have hcol : ∀ c r : Fin 2 × Fin 1,
        predictedOutput K_p K_f
          (stackInitIO (0 : Fin 1 → Fin 1 → ℝ) (0 : Fin 1 → Fin 1 → ℝ))
          (Pi.single c (1 : ℝ)) r = K_f r c := fun c r ↦ by
      rw [predictedOutput_def, hz0, Matrix.mulVec_zero, zero_add, Matrix.mulVec_single_one]; rfl
    have hc0 := hpred_steps hIni0 (Pi.single (0, 0) (1 : ℝ))
    have hc1 := hpred_steps hIni0 (Pi.single (1, 0) (1 : ℝ))
    dsimp only at hc0 hc1
    rw [hcol (0, 0) (0, 0), hcol (0, 0) (1, 0)] at hc0
    rw [hcol (1, 0) (0, 0), hcol (1, 0) (1, 0)] at hc1
    have h00 : K_f (0, 0) (0, 0) = 1 := by simpa using hc0.1
    have h10 : K_f (1, 0) (0, 0) = 1 := by simpa using hc0.2
    have h01 : K_f (0, 0) (1, 0) = 0 := by simpa using hc1.1
    have h11 : K_f (1, 0) (1, 0) = 1 := by simpa using hc1.2
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    obtain rfl : r2 = 0 := Subsingleton.elim _ _; obtain rfl : c2 = 0 := Subsingleton.elim _ _
    fin_cases r1 <;> fin_cases c1
    · simpa using h00
    · simpa using h01
    · simpa using h10
    · simpa using h11
  let Q₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 4]
  let R₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![3 / 4]
  have hQ₀_symm : Q₀.IsSymm := Matrix.isSymm_diagonal _
  have hR₀_symm : R₀.IsSymm := Matrix.isSymm_diagonal _
  have hres_formula : ∀ (Q R : Matrix (Fin 1) (Fin 1) ℝ),
      simplifiedResidual Q R K_p K_f z_ini u_p (0, 0) = 2 * Q 0 0 ∧
      simplifiedResidual Q R K_p K_f z_ini u_p (1, 0) = Q 0 0 + R 0 0 := fun Q R ↦ by
    have hQs : Q.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
    rw [simplifiedResidual_of_isSymm hQs, predictedOutput_def, hKpz_eq, hKf_eq]
    constructor <;>
    · simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        blockDiagWeight_apply, u_p]; ring
  have hKer_u_p : LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_p).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplifiedPhiMatrix_mulVec] at hv
    have h0 := congrFun hv (0, 0)
    have h1 := congrFun hv (1, 0)
    simp only [Pi.zero_apply] at h0 h1
    rw [(hres_formula (symmQOfParam v) (symmROfParam v)).1] at h0
    rw [(hres_formula (symmQOfParam v) (symmROfParam v)).2] at h1
    have hq0 : symmQOfParam v 0 0 = 0 := by linarith
    have hr0 : symmROfParam v 0 0 = 0 := by linarith
    rw [symmQOfParam_apply, symmOfVech_apply] at hq0
    rw [symmROfParam_apply, symmOfVech_apply] at hr0
    ext idx
    rcases idx with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · obtain rfl : a = 0 := Subsingleton.elim _ _; obtain rfl : b = 0 := Subsingleton.elim _ _
      simpa using hq0
    · obtain rfl : a = 0 := Subsingleton.elim _ _; obtain rfl : b = 0 := Subsingleton.elim _ _
      simpa using hr0
  have hobj_formula : ∀ (Q R : Matrix (Fin 1) (Fin 1) ℝ),
      noisyKKTObjective K_p K_f z_ini u_p Q R =
        (2 * Q 0 0) ^ 2 + (Q 0 0 + R 0 0) ^ 2 := fun Q R ↦ by
    rw [noisyKKTObjective_apply, EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Real.norm_eq_abs,
      sq_abs, (hres_formula Q R).1, (hres_formula Q R).2]
  have hSpec₀ : (Q₀, R₀) ∈ noisySpectrahedron 1 1 (1 / 4) := by
    rw [mem_noisySpectrahedron_iff]
    refine ⟨hQ₀_symm, hR₀_symm,
      (loewner_diag_bounds (d := ![1 / 4]) (a := 1 / 4) (b := 1)
        (fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i; norm_num)).1,
      (loewner_diag_bounds (d := ![3 / 4]) (a := 1 / 4) (b := 1)
        (fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i; norm_num)).1, ?_⟩
    simp [Matrix.trace, Matrix.diag, Q₀, R₀]; norm_num
  have hSpec_subset : ∀ Q R, (Q, R) ∈ noisySpectrahedron 1 1 (1 / 4) →
      WithLp.toLp 2 (weightVech Q R) ∈ bilevelParamSet 1 1 (1 / 4) 2 := by
    intro Q R hmem
    obtain ⟨hQs, hRs, hQ_ge, hR_ge, htr⟩ := mem_noisySpectrahedron_iff.mp hmem
    have hq_ge := (diag_bounds_of_loewner hQs (a := 1 / 4) (b := 2) 0).1 hQ_ge
    have hr_ge := (diag_bounds_of_loewner hRs (a := 1 / 4) (b := 2) 0).1 hR_ge
    have hsum : Q 0 0 + R 0 0 = 1 := by simpa [Matrix.trace, Matrix.diag] using htr
    have hq_le : Q 0 0 ≤ 2 := by linarith
    have hr_le : R 0 0 ≤ 2 := by linarith
    have hq_eq : Q = Matrix.diagonal ![Q 0 0] := by ext i j; fin_cases i; fin_cases j; simp
    have hr_eq : R = Matrix.diagonal ![R 0 0] := by ext i j; fin_cases i; fin_cases j; simp
    have hQ_ub : Q ≤ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hq_eq]
      exact (loewner_diag_bounds (d := ![Q 0 0]) (a := 1 / 4) (b := 2)
        (fun i ↦ by fin_cases i; exact hq_ge) (fun i ↦ by fin_cases i; exact hq_le)).2
    have hR_ub : R ≤ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hr_eq]
      exact (loewner_diag_bounds (d := ![R 0 0]) (a := 1 / 4) (b := 2)
        (fun i ↦ by fin_cases i; exact hr_ge) (fun i ↦ by fin_cases i; exact hr_le)).2
    rw [mem_bilevelParamSet_iff, symmQOfParam_weightVech hQs R, symmROfParam_weightVech Q hRs]
    exact ⟨hQ_ge, hQ_ub, hR_ge, hR_ub⟩
  have hKKT_opt₀ : IsNoisyKKTOptimal K_p K_f z_ini u_p (1 / 4) Q₀ R₀ := by
    refine isNoisyKKTOptimal_iff.mpr ⟨hSpec₀, fun Q' R' hP ↦ ?_⟩
    obtain ⟨hP1, _, hQ_ge, _, htr⟩ := mem_noisySpectrahedron_iff.mp hP
    have hq_ge := (diag_bounds_of_loewner hP1 (a := 1 / 4) (b := 1) 0).1 hQ_ge
    have hsum : Q' 0 0 + R' 0 0 = 1 := by simpa [Matrix.trace, Matrix.diag] using htr
    rw [hobj_formula Q₀ R₀, hobj_formula Q' R', hsum]
    simp only [Q₀, R₀, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]; nlinarith
  have hKKT_pos₀ : 0 < noisyKKTObjective K_p K_f z_ini u_p Q₀ R₀ := by
    rw [hobj_formula Q₀ R₀]
    simp only [Q₀, R₀, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    norm_num
  have hKKT_uniq : ∀ Q R, IsNoisyKKTOptimal K_p K_f z_ini u_p (1 / 4) Q R →
      Q = Q₀ ∧ R = R₀ := fun Q R hOpt ↦ by
    obtain ⟨hMem, hMin⟩ := isNoisyKKTOptimal_iff.mp hOpt
    obtain ⟨hQ_symm, _, hQ_ge, _, htr⟩ := mem_noisySpectrahedron_iff.mp hMem
    have hq_ge := (diag_bounds_of_loewner hQ_symm (a := 1 / 4) (b := 1) 0).1 hQ_ge
    have hsum : Q 0 0 + R 0 0 = 1 := by simpa [Matrix.trace, Matrix.diag] using htr
    have hle := hMin Q₀ R₀ hSpec₀
    rw [hobj_formula Q R, hobj_formula Q₀ R₀, hsum] at hle
    simp only [Q₀, R₀, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at hle
    have hq_eq : Q 0 0 = 1 / 4 := by nlinarith
    have hr_eq : R 0 0 = 3 / 4 := by linarith
    exact ⟨by ext i j; fin_cases i; fin_cases j; simpa [Q₀] using hq_eq,
      by ext i j; fin_cases i; fin_cases j; simpa [R₀] using hr_eq⟩
  obtain ⟨θ_star, hθ_star_mem, hθ_star_min⟩ :=
    exists_bilevelGlobalMin (ε_low := 1 / 4) (ε_high := 2) (by norm_num) (by norm_num)
      K_p K_f z_ini u_p
  let θ₁ : EuclideanSpace ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1) :=
    WithLp.toLp 2 (weightVech (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let θ₀ : EuclideanSpace ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1) :=
    WithLp.toLp 2 (weightVech Q₀ R₀)
  have hθ₁_set : θ₁ ∈ bilevelParamSet 1 1 (1 / 4) 2 := by
    rw [mem_bilevelParamSet_iff, symmQOfParam_weightVech Matrix.isSymm_one _,
      symmROfParam_weightVech _ Matrix.isSymm_one]
    have h1 := loewner_one_bounds (k := 1) (a := 1 / 4) (b := 2) (by norm_num) (by norm_num)
    exact ⟨h1.1, h1.2, h1.1, h1.2⟩
  have hθ₀_set : θ₀ ∈ bilevelParamSet 1 1 (1 / 4) 2 := by
    rw [mem_bilevelParamSet_iff, symmQOfParam_weightVech hQ₀_symm R₀,
      symmROfParam_weightVech Q₀ hR₀_symm]
    have hq := loewner_diag_bounds (d := ![1 / 4]) (a := 1 / 4) (b := 2)
      (fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i; norm_num)
    have hr := loewner_diag_bounds (d := ![3 / 4]) (a := 1 / 4) (b := 2)
      (fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i; norm_num)
    exact ⟨hq.1, hq.2, hr.1, hr.2⟩
  have hθ₁_cone := bilevelParamSet_subset_posDefParamCone (by norm_num) hθ₁_set
  have hθ₀_cone := bilevelParamSet_subset_posDefParamCone (by norm_num) hθ₀_set
  have hu₁ : innerOptInput K_p K_f z_ini θ₁ =
      WithLp.toLp 2 (fun q : Fin 2 × Fin 1 ↦ if q.1 = 0 then (-2 / 5 : ℝ) else 1 / 5) := by
    refine innerOptInput_eq_of_simplifiedResidual_eq_zero hθ₁_cone ?_
    rw [symmQOfParam_weightVech Matrix.isSymm_one _, symmROfParam_weightVech _ Matrix.isSymm_one,
      simplifiedResidual_of_isSymm Matrix.isSymm_one, predictedOutput_def, hKpz_eq, hKf_eq]
    ext ⟨t, i⟩; fin_cases t <;> fin_cases i <;>
    · simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        blockDiagWeight_apply]; norm_num
  have hu₀ : innerOptInput K_p K_f z_ini θ₀ =
      WithLp.toLp 2 (fun q : Fin 2 × Fin 1 ↦ if q.1 = 0 then (-4 / 19 : ℝ) else 1 / 19) := by
    refine innerOptInput_eq_of_simplifiedResidual_eq_zero hθ₀_cone ?_
    rw [symmQOfParam_weightVech hQ₀_symm R₀, symmROfParam_weightVech Q₀ hR₀_symm,
      simplifiedResidual_of_isSymm hQ₀_symm, predictedOutput_def, hKpz_eq, hKf_eq]
    ext ⟨t, i⟩; fin_cases t <;> fin_cases i <;>
    · simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        blockDiagWeight_apply, Q₀, R₀]; norm_num
  have hval₁ : bilevelObjective K_p K_f z_ini u_p θ₁ = 4 / 5 := by
    rw [bilevelObjective_apply, hu₁, EuclideanSpace.norm_sq_eq]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, u_p]; norm_num
  have hval₀ : bilevelObjective K_p K_f z_ini u_p θ₀ = 340 / 361 := by
    rw [bilevelObjective_apply, hu₀, EuclideanSpace.norm_sq_eq]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, u_p]; norm_num
  refine ⟨A, B, C, D, u_d, y_d, Q_true, R_true, x_bar, u_o, y_o, u_p, 1 / 4, 1 / 4, 2,
    ⟨hCtrl, hObs⟩, hLag, hTraj, hPE4, hRank_off, hQ_pd, hR_pd, hFwdOpt, hu_ne, hKer_u_p,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hSpec_subset,
    ⟨Q₀, R₀, hKKT_opt₀, hKKT_pos₀⟩, ⟨θ_star, hθ_star_mem, hθ_star_min⟩, ?_⟩
  intro Q_kkt R_kkt θ_blo hKKT _ hMin hScale
  obtain ⟨rfl, rfl⟩ := hKKT_uniq Q_kkt R_kkt hKKT
  obtain ⟨α, hα, hpair⟩ := mem_scalingInvariantSet_iff.mp hScale
  obtain ⟨hQeq, hReq⟩ := Prod.mk.inj hpair
  have hθ_eq : θ_blo = α • θ₀ := by
    ext idx
    have hv : θ_blo.ofLp = α • θ₀.ofLp := by
      calc θ_blo.ofLp = weightVech (symmQOfParam θ_blo.ofLp) (symmROfParam θ_blo.ofLp) :=
            (weightVech_symmQOfParam_symmROfParam _).symm
        _ = weightVech (α • Q₀) (α • R₀) := by rw [hQeq, hReq]
        _ = α • θ₀.ofLp := weightVech_smul α Q₀ R₀
    exact congrFun hv idx
  have hle := hMin θ₁ hθ₁_set
  rw [hθ_eq, bilevelObjective_smul_pos K_p K_f z_ini u_p hθ₀_cone hα, hval₀, hval₁] at hle
  norm_num at hle

/-! ### 3. Multi-Dimensional Identifiable Minimal-LTI Joint Non-Vacuity Witness -/

/-- Concrete multi-dimensional ($n = 2, m = 1, p = 2$) minimal controllable and observable LTI
joint non-vacuity witness certifying simultaneously: minimal realization with lag $1$, persistently
exciting offline trajectory of length $11$ achieving full offline data rank $6$, non-scalar
positive-definite $(Q_{\mathrm{true}}, R_{\mathrm{true}}) = (\mathrm{diag}(2, 1), I_1)$, exact
forward LQ optimality, full identifiability $\dim \ker \tilde{\Phi} = 1$, and membership in
`bilevelParamSet`, `bloStationarySet`, and `kktIOCSolutionSet`. -/
theorem exists_multidim_identifiable_lti_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 1) ℝ)
      (u_d : Fin 11 → Fin 1 → ℝ) (y_d : Fin 11 → Fin 2 → ℝ)
      (Q_true : Matrix (Fin 2) (Fin 2) ℝ) (R_true : Matrix (Fin 1) (Fin 1) ℝ)
      (x_bar : Fin 2 → ℝ) (u_o : Fin (1 + 3) → Fin 1 → ℝ) (y_o : Fin (1 + 3) → Fin 2 → ℝ),
      let K_p := predictorKp 1 3 11 (by omega) u_d y_d
      let K_f := predictorKf 1 3 11 (by omega) u_d y_d
      let z_ini := stackInitIO (prefixSeq u_o) (prefixSeq y_o)
      let u_tilde := stackSeq (suffixSeq u_o)
      let θ_true := WithLp.toLp 2 (weightVech Q_true R_true)
      IsMinimalRealization A B C ∧
        systemLag A C = 1 ∧
        IsLTITrajectory A B C D 11 u_d y_d ∧
        IsPersistentlyExciting 6 11 (by omega) (by omega) u_d ∧
        (offlineDataMatrix 1 3 11 (by omega) u_d y_d).rank = 1 * (1 + 3) + 2 ∧
        Q_true.PosDef ∧ R_true.PosDef ∧
        (¬ ∃ c : ℝ, Q_true = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o ∧
        Module.finrank ℝ
          (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1 ∧
        θ_true ∈ bilevelParamSet 2 1 (1 / 2) 3 ∧
        θ_true ∈ bloStationarySet (1 / 2) 3 K_p K_f z_ini u_tilde ∧
        (Q_true, R_true) ∈ kktIOCSolutionSet K_p K_f z_ini u_tilde := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let u_d : Fin 11 → Fin 1 → ℝ := fun t _ ↦ if (t : ℕ) = 5 then 1 else 0
  let y_d : Fin 11 → Fin 2 → ℝ := fun k ↦ ltiOutput A B C D 0 (extendFinSeq u_d) k
  let Q_true : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let R_true : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x_bar : Fin 2 → ℝ := ![-5 / 2, 1]
  let u_o : Fin (1 + 3) → Fin 1 → ℝ := fun t _ ↦ ![1, -3 / 7, -1 / 2, 2 / 7] t
  let y_o : Fin (1 + 3) → Fin 2 → ℝ := fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u_o) k
  have hCtrl : Matrix.IsControllable A B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank, Matrix.rank_eq_card_iff_vecMul_injective,
      Function.Injective]
    intro v₁ v₂ hv
    have hv0 := congrFun hv (0, 0); have hv1 := congrFun hv (1, 0)
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.controllabilityMatrix_apply,
      Matrix.mul_apply, A, B, Matrix.of_apply] at hv0 hv1
    ext i; fin_cases i <;> [simpa using hv1; simpa using hv0]
  have hObs : Matrix.IsObservable A C := by
    rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
      Matrix.observabilityRank_eq_rank, Matrix.rank_eq_card_iff_mulVec_injective,
      Function.Injective]
    intro v₁ v₂ hv
    have hv0 := congrFun hv (0, 0); have hv1 := congrFun hv (0, 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.observabilityMatrix_apply,
      Matrix.mul_apply, A, C, Matrix.one_apply] at hv0 hv1
    ext i; fin_cases i <;> [simpa using hv0; simpa using hv1]
  have hLag : systemLag A C = 1 := by
    refine le_antisymm (systemLag_le_of_rank_eq (by omega) ?_) (one_le_systemLag hObs)
    change (observabilityHorizonMatrix A C 1).rank = Fintype.card (Fin 2)
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    intro v₁ v₂ hv
    have h0 := congrFun hv (0, 0); have h1 := congrFun hv (0, 1)
    have h0' : v₁ 0 = v₂ 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, observabilityHorizonMatrix_apply, C]
        using h0
    have h1' : v₁ 1 = v₂ 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, observabilityHorizonMatrix_apply, C]
        using h1
    ext i; fin_cases i <;> [exact h0'; exact h1']
  have hTraj : IsLTITrajectory A B C D 11 u_d y_d := ⟨0, fun _ ↦ rfl⟩
  have hPE6 : IsPersistentlyExciting 6 11 (by omega) (by omega) u_d := by
    rw [isPersistentlyExciting_iff_vecMul_injective, Function.Injective]
    intro v₁ v₂ hv
    have hc0 := congrFun hv 0; have hc1 := congrFun hv 1; have hc2 := congrFun hv 2
    have hc3 := congrFun hv 3; have hc4 := congrFun hv 4; have hc5 := congrFun hv 5
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_six,
      Fin.sum_univ_one, inputHankel_apply, u_d] at hc0 hc1 hc2 hc3 hc4 hc5
    ext ⟨t, i⟩; fin_cases i; fin_cases t <;>
      first | simpa using hc5 | simpa using hc4 | simpa using hc3 | simpa using hc2
            | simpa using hc1 | simpa using hc0
  have hRange := willems_fundamental_lemma hCtrl hTraj (L := 4) (by omega) (by omega) hPE6
  have hRank_off : (offlineDataMatrix 1 3 11 (by omega) u_d y_d).rank = 1 * (1 + 3) + 2 := by
    rw [rank_offlineDataMatrix]
    exact (generalized_fundamental_lemma hObs hTraj (by omega) (by omega)).mp hRange
  have hQ_symm : Q_true.IsSymm := Matrix.isSymm_diagonal _
  have hR_symm : R_true.IsSymm := Matrix.isSymm_one
  have hQ_pd : Q_true.PosDef := posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num
  have hNonScalar : ¬ ∃ c : ℝ, Q_true = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0; have h11 := congrFun (congrFun hc 1) 1
    simp [Q_true] at h00 h11; linarith
  have hlti_step : ∀ (x0 : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
      ltiOutput A B C D x0 u 0 = ![x0 0 + u 0 0, x0 1] ∧
      ltiOutput A B C D x0 u 1 = ![x0 1 + u 1 0, u 0 0] ∧
      ltiOutput A B C D x0 u 2 = ![u 0 0 + u 2 0, u 1 0] ∧
      ltiOutput A B C D x0 u 3 = ![u 1 0 + u 3 0, u 2 0] := fun x0 u ↦ by
    have hs1 : ltiState A B x0 u 1 = ![x0 1, u 0 0] := by
      rw [ltiState_succ, ltiState_zero]
      ext i; fin_cases i <;>
        (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          A, B, Matrix.of_apply]; simp)
    have hs2 : ltiState A B x0 u 2 = ![u 0 0, u 1 0] := by
      rw [ltiState_succ, hs1]
      ext i; fin_cases i <;>
        (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          A, B, Matrix.of_apply]; simp)
    have hs3 : ltiState A B x0 u 3 = ![u 1 0, u 2 0] := by
      rw [ltiState_succ, hs2]
      ext i; fin_cases i <;>
        (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          A, B, Matrix.of_apply]; simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ltiOutput_def, ← ltiState_def, ltiState_zero]
      ext i; fin_cases i <;>
        (simp only [Pi.add_apply, C, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, D, Matrix.of_apply]; simp)
    · rw [ltiOutput_def, ← ltiState_def, hs1]
      ext i; fin_cases i <;>
        (simp only [Pi.add_apply, C, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, D, Matrix.of_apply]; simp)
    · rw [ltiOutput_def, ← ltiState_def, hs2]
      ext i; fin_cases i <;>
        (simp only [Pi.add_apply, C, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, D, Matrix.of_apply]; simp)
    · rw [ltiOutput_def, ← ltiState_def, hs3]
      ext i; fin_cases i <;>
        (simp only [Pi.add_apply, C, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, D, Matrix.of_apply]; simp)
  have hFwdOpt : IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o := by
    rw [isForwardLQOptimal_def]
    refine ⟨fun _ ↦ rfl, fun u' ↦ ?_⟩
    have hcost : ∀ (u : Fin 4 → Fin 1 → ℝ),
        forwardLQCost Q_true R_true u (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u) k) =
          2 * (-5 / 2 + u 0 0) ^ 2 + 1 + (u 0 0) ^ 2 +
          2 * (1 + u 1 0) ^ 2 + (u 0 0) ^ 2 + (u 1 0) ^ 2 +
          2 * (u 0 0 + u 2 0) ^ 2 + (u 1 0) ^ 2 + (u 2 0) ^ 2 +
          2 * (u 1 0 + u 3 0) ^ 2 + (u 2 0) ^ 2 + (u 3 0) ^ 2 := fun u ↦ by
      have hs := hlti_step x_bar (extendFinSeq u)
      have he0 : extendFinSeq u 0 0 = u 0 0 := by rw [extendFinSeq_of_lt _ (by omega)]; rfl
      have he1 : extendFinSeq u 1 0 = u 1 0 := by rw [extendFinSeq_of_lt _ (by omega)]; rfl
      have he2 : extendFinSeq u 2 0 = u 2 0 := by rw [extendFinSeq_of_lt _ (by omega)]; rfl
      have he3 : extendFinSeq u 3 0 = u 3 0 := by rw [extendFinSeq_of_lt _ (by omega)]; rfl
      rw [forwardLQCost_def, Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, he0, he1, he2, he3]
      simp [dotProduct, Matrix.mulVec, Q_true, R_true, x_bar]; ring
    change forwardLQCost Q_true R_true u_o
      (fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u_o) k) ≤ _
    rw [hcost u_o, hcost u']; simp [u_o]
    nlinarith [sq_nonneg (u' 0 0 - 1), sq_nonneg (u' 1 0 + 3 / 7), sq_nonneg (u' 2 0 + 1 / 2),
      sq_nonneg (u' 3 0 - 2 / 7), sq_nonneg ((u' 0 0 - 1) + (u' 2 0 + 1 / 2)),
      sq_nonneg ((u' 1 0 + 3 / 7) + (u' 3 0 - 2 / 7))]
  let K_p := predictorKp 1 3 11 (by omega) u_d y_d
  let K_f := predictorKf 1 3 11 (by omega) u_d y_d
  let z_ini := stackInitIO (prefixSeq u_o) (prefixSeq y_o)
  let u_tilde := stackSeq (suffixSeq u_o)
  let θ_true : EuclideanSpace ℝ (TauCeti.upperTriangle 2 ⊕ TauCeti.upperTriangle 1) :=
    WithLp.toLp 2 (weightVech Q_true R_true)
  have hIni_o : IsLTITrajectory A B C D 1 (prefixSeq u_o) (prefixSeq y_o) := ⟨x_bar, fun t ↦ by
    fin_cases t; simp only [prefixSeq_def, y_o]
    exact ltiOutput_congr fun s hs ↦ by
      obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
      rw [extendFinSeq_of_lt _ (by omega), extendFinSeq_of_lt _ (by omega)]; rfl⟩
  have hIni_zero : IsLTITrajectory A B C D 1 (0 : Fin 1 → Fin 1 → ℝ) (0 : Fin 1 → Fin 2 → ℝ) :=
    ⟨0, fun t ↦ by
      fin_cases t
      have hs := (hlti_step 0 (extendFinSeq (0 : Fin 1 → Fin 1 → ℝ))).1
      have he0 : extendFinSeq (0 : Fin 1 → Fin 1 → ℝ) 0 0 = 0 := by
        rw [extendFinSeq_of_lt _ (by omega)]; rfl
      change (0 : Fin 2 → ℝ) = ltiOutput A B C D 0 (extendFinSeq (0 : Fin 1 → Fin 1 → ℝ)) 0
      rw [hs, he0]; ext i; fin_cases i <;> simp⟩
  have hKf_eval : ∀ (u : Fin 3 × Fin 1 → ℝ),
      K_f *ᵥ u = stackSeq (fun k : Fin 3 ↦
        ![![u (0, 0), 0], ![u (1, 0), u (0, 0)], ![u (0, 0) + u (2, 0), u (1, 0)]] k) := fun u ↦ by
    obtain ⟨x0, hx0⟩ := (predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj (by omega) (by omega)
      hRank_off hIni_zero u).2.1
    have h0z : stackInitIO (0 : Fin 1 → Fin 1 → ℝ) (0 : Fin 1 → Fin 2 → ℝ) = 0 := by
      ext r; rcases r with q | q <;> [rw [stackInitIO_inl, stackSeq_apply];
        rw [stackInitIO_inr, stackSeq_apply]] <;> rfl
    have hs := hlti_step x0 (extendFinSeq (concatSeq (0 : Fin 1 → Fin 1 → ℝ) (unstackSeq u)))
    have he0 : extendFinSeq (concatSeq (0 : Fin 1 → Fin 1 → ℝ) (unstackSeq u)) 0 0 = 0 := by
      rw [extendFinSeq_of_lt _ (by omega)]
      exact congrFun (concatSeq_castAdd (0 : Fin 1 → Fin 1 → ℝ) (unstackSeq u) 0) 0
    have he1 : extendFinSeq (concatSeq (0 : Fin 1 → Fin 1 → ℝ) (unstackSeq u)) 1 0 = u (0, 0) := by
      rw [extendFinSeq_of_lt _ (by omega)]
      exact congrFun (concatSeq_natAdd (0 : Fin 1 → Fin 1 → ℝ) (unstackSeq u) 0) 0
    have he2 : extendFinSeq (concatSeq (0 : Fin 1 → Fin 1 → ℝ) (unstackSeq u)) 2 0 = u (1, 0) := by
      rw [extendFinSeq_of_lt _ (by omega)]
      exact congrFun (concatSeq_natAdd (0 : Fin 1 → Fin 1 → ℝ) (unstackSeq u) 1) 0
    have he3 : extendFinSeq (concatSeq (0 : Fin 1 → Fin 1 → ℝ) (unstackSeq u)) 3 0 = u (2, 0) := by
      rw [extendFinSeq_of_lt _ (by omega)]
      exact congrFun (concatSeq_natAdd (0 : Fin 1 → Fin 1 → ℝ) (unstackSeq u) 2) 0
    have hx0_eq : x0 = 0 := by
      have h0 := hx0 (Fin.castAdd 3 0)
      rw [concatSeq_castAdd] at h0
      change (0 : Fin 2 → ℝ) = ltiOutput A B C D x0 _ 0 at h0
      rw [hs.1, he0] at h0
      ext i; fin_cases i <;> [have := congrFun h0 0; have := congrFun h0 1] <;>
        simpa using this.symm
    have hKf_eq : K_f *ᵥ u = predictedOutput K_p K_f (stackInitIO 0 0) u := by
      rw [predictedOutput_def, h0z, Matrix.mulVec_zero, zero_add]
    ext ⟨k, j⟩; rw [hKf_eq]
    have hk := hx0 (Fin.natAdd 1 k); rw [concatSeq_natAdd] at hk
    have hval := congrFun hk j
    change (predictedOutput K_p K_f (stackInitIO 0 0) u) (k, j) = _ at hval
    rw [hval, stackSeq_apply]
    fin_cases k
    · change ltiOutput A B C D x0 _ 1 j = _; rw [hs.2.1, hx0_eq, he0, he1]; fin_cases j <;> simp
    · change ltiOutput A B C D x0 _ 2 j = _; rw [hs.2.2.1, he0, he1, he2]; fin_cases j <;> simp
    · change ltiOutput A B C D x0 _ 3 j = _; rw [hs.2.2.2, he1, he2, he3]; fin_cases j <;> simp
  have hy_pred : predictedOutput K_p K_f z_ini u_tilde = stackSeq (suffixSeq y_o) := by
    have hpred := (predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj (by omega) (by omega)
      hRank_off hIni_o u_tilde).2.1
    obtain ⟨_, _, huniq⟩ := existsUnique_futureOutput_of_prefix hObs (by omega) hIni_o
      (unstackSeq u_tilde)
    have hTraj_o : IsLTITrajectory A B C D (1 + 3)
        (concatSeq (prefixSeq u_o) (unstackSeq u_tilde))
        (concatSeq (prefixSeq y_o) (suffixSeq y_o)) := by
      rw [show unstackSeq u_tilde = suffixSeq u_o from unstackSeq_stackSeq _,
        concatSeq_prefixSeq_suffixSeq, concatSeq_prefixSeq_suffixSeq]
      exact ⟨x_bar, fun _ ↦ rfl⟩
    simpa [stackSeq_unstackSeq] using
      congrArg stackSeq ((huniq _ hpred).trans (huniq _ hTraj_o).symm)
  have hRes_true : simplifiedResidual Q_true R_true K_p K_f z_ini u_tilde = 0 :=
    simplifiedResidual_eq_zero_of_forwardLQOptimal hObs hTraj (by omega) (by omega) hRank_off
      hQ_symm hR_symm hFwdOpt
  have hKer : Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1 := by
    have hθ_ker : θ_true.ofLp ∈
        LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        simplifiedPhiMatrix_mulVec_weightVech hQ_symm hR_symm, hRes_true]
    have hθ_ne : θ_true.ofLp ≠ 0 := by
      intro h0
      have hQ0 : Q_true = 0 := by
        rw [← symmQOfParam_weightVech hQ_symm R_true]
        change symmQOfParam θ_true.ofLp = 0; rw [h0]
        simpa using symmQOfParam_smul (0 : ℝ)
          (0 : TauCeti.upperTriangle 2 ⊕ TauCeti.upperTriangle 1 → ℝ)
      have := congrFun (congrFun hQ0 0) 0; simp [Q_true] at this
    have hker_eq : LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin =
        Submodule.span ℝ ({θ_true.ofLp} : Set _) := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (by simpa using hθ_ker))
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplifiedPhiMatrix_mulVec] at hv
      let Q := symmQOfParam v; let R := symmROfParam v
      have hQ_s : Q.IsSymm := isSymm_symmQOfParam v
      have hQ10 : Q 1 0 = Q 0 1 := by simpa using congrFun (congrFun hQ_s.eq 0) 1
      have hres_eq : ∀ q : Fin 3 × Fin 1,
          dotProduct (K_f *ᵥ Pi.single q (1 : ℝ))
            (blockDiagWeight 3 Q *ᵥ stackSeq (suffixSeq y_o)) +
          (blockDiagWeight 3 R *ᵥ u_tilde) q = 0 := fun q ↦ by
        have hq := congrFun hv q
        rw [simplifiedResidual_of_isSymm hQ_s R K_p K_f z_ini u_tilde, Pi.add_apply, hy_pred,
          add_comm] at hq
        have hdot : (K_fᵀ *ᵥ (blockDiagWeight 3 Q *ᵥ stackSeq (suffixSeq y_o))) q =
            dotProduct (K_f *ᵥ Pi.single q (1 : ℝ))
              (blockDiagWeight 3 Q *ᵥ stackSeq (suffixSeq y_o)) := by
          symm
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            dotProduct_single, mul_one]
        rwa [← hdot]
      have hyo := hlti_step x_bar (extendFinSeq u_o)
      have he0 : extendFinSeq u_o 0 0 = 1 := by rw [extendFinSeq_of_lt _ (by omega)]; simp [u_o]
      have he1 : extendFinSeq u_o 1 0 = -3 / 7 := by
        rw [extendFinSeq_of_lt _ (by omega)]; simp [u_o]
      have he2 : extendFinSeq u_o 2 0 = -1 / 2 := by
        rw [extendFinSeq_of_lt _ (by omega)]; simp [u_o]
      have he3 : extendFinSeq u_o 3 0 = 2 / 7 := by
        rw [extendFinSeq_of_lt _ (by omega)]; simp [u_o]
      have hy1 : suffixSeq y_o 0 = ![4 / 7, 1] := by
        change ltiOutput A B C D x_bar (extendFinSeq u_o) 1 = _
        rw [hyo.2.1, he0, he1]; ext i; fin_cases i <;> simp [x_bar]; norm_num
      have hy2 : suffixSeq y_o 1 = ![1 / 2, -3 / 7] := by
        change ltiOutput A B C D x_bar (extendFinSeq u_o) 2 = _
        rw [hyo.2.2.1, he0, he1, he2]; ext i; fin_cases i <;> simp; norm_num
      have hy3 : suffixSeq y_o 2 = ![-1 / 7, -1 / 2] := by
        change ltiOutput A B C D x_bar (extendFinSeq u_o) 3 = _
        rw [hyo.2.2.2, he1, he2, he3]; ext i; fin_cases i <;> simp; norm_num
      have hu1 : u_tilde (0, 0) = -3 / 7 := by simp [u_tilde, stackSeq_apply, suffixSeq_def, u_o]
      have hu2 : u_tilde (1, 0) = -1 / 2 := by simp [u_tilde, stackSeq_apply, suffixSeq_def, u_o]
      have hu3 : u_tilde (2, 0) = 2 / 7 := by simp [u_tilde, stackSeq_apply, suffixSeq_def, u_o]
      have hr0 := hres_eq (0, 0); have hr1 := hres_eq (1, 0); have hr2 := hres_eq (2, 0)
      rw [hKf_eval] at hr0 hr1 hr2
      have hr0' : (3 / 7 : ℝ) * Q 0 0 + Q 0 1 - 3 / 7 * Q 1 1 - 3 / 7 * R 0 0 = 0 := by
        rw [← hr0]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
          Fin.sum_univ_two, Fin.sum_univ_one, blockDiagWeight_apply, stackSeq_apply,
          hy1, hy2, hy3, hu1, hu2, hu3, hQ10, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
          Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Prod.mk.injEq, Fin.reduceEq,
          false_and, ↓reduceIte]
        ring
      have hr1' : (1 / 2 : ℝ) * Q 0 0 - 4 / 7 * Q 0 1 - 1 / 2 * Q 1 1 - 1 / 2 * R 0 0 = 0 := by
        rw [← hr1]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
          Fin.sum_univ_two, Fin.sum_univ_one, blockDiagWeight_apply, stackSeq_apply,
          hy1, hy2, hy3, hu1, hu2, hu3, hQ10, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
          Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Prod.mk.injEq, Fin.reduceEq,
          false_and, ↓reduceIte]
        ring
      have hr2' : -(1 / 7 : ℝ) * Q 0 0 - 1 / 2 * Q 0 1 + 2 / 7 * R 0 0 = 0 := by
        rw [← hr2]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
          Fin.sum_univ_two, Fin.sum_univ_one, blockDiagWeight_apply, stackSeq_apply,
          hy1, hy2, hy3, hu1, hu2, hu3, hQ10, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
          Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Prod.mk.injEq, Fin.reduceEq,
          false_and, ↓reduceIte]
        ring
      have hq01 : Q 0 1 = 0 := by linarith
      have hq11 : Q 1 1 = R 0 0 := by linarith
      have hq00 : Q 0 0 = 2 * R 0 0 := by linarith
      refine Submodule.mem_span_singleton.mpr ⟨R 0 0, ?_⟩
      have hQeq : Q = R 0 0 • Q_true := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q_true, hQ10, hq00, hq01, hq11]; ring
      have hReq : R = R 0 0 • R_true := by ext i j; fin_cases i; fin_cases j; simp [R_true]
      calc R 0 0 • θ_true.ofLp = weightVech (R 0 0 • Q_true) (R 0 0 • R_true) :=
            (weightVech_smul _ _ _).symm
        _ = weightVech Q R := by rw [← hQeq, ← hReq]
        _ = v := weightVech_symmQOfParam_symmROfParam v
    rw [hker_eq, finrank_span_singleton hθ_ne]
  have hθ_set : θ_true ∈ bilevelParamSet 2 1 (1 / 2) 3 := by
    rw [mem_bilevelParamSet_iff, symmQOfParam_weightVech hQ_symm R_true,
      symmROfParam_weightVech Q_true hR_symm]
    have hq := loewner_diag_bounds (d := ![2, 1]) (a := 1 / 2) (b := 3)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    have hr := loewner_one_bounds (k := 1) (a := 1 / 2) (b := 3) (by norm_num) (by norm_num)
    exact ⟨hq.1, hq.2, hr.1, hr.2⟩
  have hθ_cone := bilevelParamSet_subset_posDefParamCone (by norm_num) hθ_set
  have hRes_true' : simplifiedResidual (symmQOfParam θ_true.ofLp) (symmROfParam θ_true.ofLp)
      K_p K_f z_ini u_tilde = 0 := by
    rwa [symmQOfParam_weightVech hQ_symm R_true, symmROfParam_weightVech Q_true hR_symm]
  have hzero := innerOptInput_eq_of_simplifiedResidual_eq_zero hθ_cone hRes_true'
  have hθ_stat : θ_true ∈ bloStationarySet (1 / 2) 3 K_p K_f z_ini u_tilde := by
    refine ⟨hθ_set, bilevelGrad_eq_zero_of_simplifiedResidual_eq_zero hθ_cone hRes_true',
      fun δ ↦ ?_⟩
    rw [(bilevelObjectiveHessian_at_zeroResidual K_p K_f z_ini u_tilde hzero δ).2]; positivity
  have hFeas_true : IsSimplifiedIOCFeasible K_p K_f z_ini u_tilde Q_true R_true 2 := by
    rw [isSimplifiedIOCFeasible_iff, one_le_blockDiagPair_iff, blockDiagPair_le_smul_one_iff]
    have hq := loewner_diag_bounds (d := ![2, 1]) (a := 1) (b := 2)
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    have hr := loewner_one_bounds (k := 1) (a := 1) (b := 2) (by norm_num) (by norm_num)
    exact ⟨hRes_true, ⟨by simpa using hq.1, le_rfl⟩, ⟨hq.2, hr.2⟩⟩
  have hSol_true : (Q_true, R_true) ∈ kktIOCSolutionSet K_p K_f z_ini u_tilde := by
    refine mem_kktIOCSolutionSet_iff.mpr ⟨2, isSimplifiedIOCOptimal_iff.mpr ⟨hFeas_true, ?_⟩⟩
    intro Q' R' κ' hFeas'
    obtain ⟨hQ'_pd, hR'_pd⟩ := posDef_of_isSimplifiedIOCFeasible hFeas'
    obtain ⟨hRes', hLow', hHigh'⟩ := isSimplifiedIOCFeasible_iff.mp hFeas'
    obtain ⟨α, _, hQ'eq, hR'eq⟩ :=
      simplified_identifiability hQ'_pd hR'_pd hQ_pd Matrix.PosDef.one hRes' hRes_true hKer
    have hα_ge : 1 ≤ α := by
      have h := (diag_bounds_of_loewner (Matrix.isHermitian_iff_isSymm.mp hR'_pd.1)
        (a := 1) (b := κ') 0).1 (by simpa using (one_le_blockDiagPair_iff.mp hLow').2)
      rw [hR'eq] at h; simpa [R_true] using h
    have h2α_le : 2 * α ≤ κ' := by
      have h := (diag_bounds_of_loewner (Matrix.isHermitian_iff_isSymm.mp hQ'_pd.1)
        (a := 1) (b := κ') 0).2 (blockDiagPair_le_smul_one_iff.mp hHigh').1
      rw [hQ'eq] at h; simpa [Q_true, mul_comm] using h
    nlinarith
  exact ⟨A, B, C, D, u_d, y_d, Q_true, R_true, x_bar, u_o, y_o,
    ⟨hCtrl, hObs⟩, hLag, hTraj, hPE6, hRank_off, hQ_pd, Matrix.PosDef.one, hNonScalar, hFwdOpt,
    hKer, hθ_set, hθ_stat, hSol_true⟩

/-- Minimal-LTI counterexample showing necessity of the upper spectral bound $\bar{\varepsilon}$ for
unrescaled inclusion $\mathcal{I}_1 \subseteq \mathcal{I}_2$ in Proposition 4 (`main.tex:824–826`):
on a controllable and observable $n = 2, m = 1, p = 2$ minimal LTI system with persistently exciting
offline data, exact forward-LQ-optimal expert trajectory, and full identifiability
$\dim \ker \tilde{\Phi} = 1$, there exist $0 < \underline{\varepsilon} \le 1 < \bar{\varepsilon}$
such that the KKT-IOC solution $(Q_1, R_1) \in \mathcal{I}_1$ fails to lie in `bilevelParamSet`
(and hence in `bloStationarySet`) because $\bar{\varepsilon} < \lambda_{\max}(Q_1)$. -/
theorem prop4_needs_upper_bound :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 1) ℝ)
      (u_d : Fin 11 → Fin 1 → ℝ) (y_d : Fin 11 → Fin 2 → ℝ)
      (Q₁ : Matrix (Fin 2) (Fin 2) ℝ) (R₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (x_bar : Fin 2 → ℝ) (u_o : Fin (1 + 3) → Fin 1 → ℝ) (y_o : Fin (1 + 3) → Fin 2 → ℝ)
      (ε_low ε_high : ℝ),
      let K_p := predictorKp 1 3 11 (by omega) u_d y_d
      let K_f := predictorKf 1 3 11 (by omega) u_d y_d
      let z_ini := stackInitIO (prefixSeq u_o) (prefixSeq y_o)
      let u_tilde := stackSeq (suffixSeq u_o)
      IsMinimalRealization A B C ∧
        systemLag A C = 1 ∧
        IsLTITrajectory A B C D 11 u_d y_d ∧
        IsPersistentlyExciting 6 11 (by omega) (by omega) u_d ∧
        (offlineDataMatrix 1 3 11 (by omega) u_d y_d).rank = 1 * (1 + 3) + 2 ∧
        Q₁.PosDef ∧ R₁.PosDef ∧
        IsForwardLQOptimal A B C D Q₁ R₁ x_bar u_o y_o ∧
        Module.finrank ℝ
          (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1 ∧
        0 < ε_low ∧ ε_low ≤ 1 ∧ 1 < ε_high ∧
        (Q₁, R₁) ∈ kktIOCSolutionSet K_p K_f z_ini u_tilde ∧
        WithLp.toLp 2 (weightVech Q₁ R₁) ∉ bilevelParamSet 2 1 ε_low ε_high ∧
        WithLp.toLp 2 (weightVech Q₁ R₁) ∉
          bloStationarySet ε_low ε_high K_p K_f z_ini u_tilde := by
  obtain ⟨A, B, C, D, u_d, y_d, Q₁, R₁, x_bar, u_o, y_o,
    hMin, hLag, hTraj, hPE, hRank, hQ_pd, hR_pd, hNonScalar, hFwdOpt, hKer,
    _, _, hSol⟩ := exists_multidim_identifiable_lti_witness
  obtain ⟨κ, hOpt⟩ := mem_kktIOCSolutionSet_iff.mp hSol
  have hQ_symm : Q₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_pd.1
  have hQ_one : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Q₁ :=
    (one_le_blockDiagPair_iff.mp (isSimplifiedIOCFeasible_iff.mp
      (isSimplifiedIOCOptimal_iff.mp hOpt).1).2.1).1
  have hQ_ge : ∀ v : Fin 2 → ℝ, dotProduct v v ≤ dotProduct v (Q₁ *ᵥ v) := fun v ↦ by
    simpa [one_smul] using (loewner_iff_dotProduct hQ_symm 1 1).1.mp (by rwa [one_smul]) v
  have hv_ex : ∃ v : Fin 2 → ℝ, 0 < dotProduct v v ∧ dotProduct v v < dotProduct v (Q₁ *ᵥ v) := by
    by_contra hno
    push Not at hno
    have hq_eq : ∀ v : Fin 2 → ℝ, dotProduct v ((Q₁ - 1) *ᵥ v) = 0 := fun v ↦ by
      have hge : dotProduct v v ≤ dotProduct v (Q₁ *ᵥ v) := hQ_ge v
      have hle : dotProduct v (Q₁ *ᵥ v) ≤ dotProduct v v := by
        by_cases hv : 0 < dotProduct v v
        · exact hno v hv
        · have hv0 : v = 0 := by
            ext i
            have hle0 : dotProduct v v ≤ 0 := le_of_not_gt hv
            have hi : v i * v i ≤ dotProduct v v :=
              Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
            change v i = 0; nlinarith
          simp [hv0]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      linarith
    have hM_symm : (Q₁ - 1).IsSymm := hQ_symm.sub Matrix.isSymm_one
    have hQ1 : Q₁ = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [one_smul]
      ext i j
      let u : Fin 2 → ℝ := Pi.single i 1
      let w : Fin 2 → ℝ := Pi.single j 1
      have hsum := hq_eq (u + w)
      have hsym : dotProduct w ((Q₁ - 1) *ᵥ u) = dotProduct u ((Q₁ - 1) *ᵥ w) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm.eq]
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hq_eq u, hq_eq w, hsym] at hsum
      have hij : dotProduct u ((Q₁ - 1) *ᵥ w) = 0 := by linarith
      have hentry : (Q₁ - 1) i j = 0 := by
        simpa [u, w, dotProduct_single, Matrix.mulVec_single_one] using hij
      simpa [Matrix.sub_apply] using sub_eq_zero.mp hentry
    exact hNonScalar ⟨1, hQ1⟩
  obtain ⟨v, hv_pos, hv_lt⟩ := hv_ex
  let r : ℝ := dotProduct v (Q₁ *ᵥ v) / dotProduct v v
  have hr_gt : 1 < r := (one_lt_div hv_pos).mpr hv_lt
  let ε_high : ℝ := (1 + r) / 2
  have hε_high_gt : 1 < ε_high := by dsimp [ε_high]; linarith
  have hε_high_lt : ε_high < r := by dsimp [ε_high]; linarith
  have hNotMem : WithLp.toLp 2 (weightVech Q₁ R₁) ∉ bilevelParamSet 2 1 (1 / 2) ε_high := by
    intro hmem
    have hQ_ub := (mem_bilevelParamSet_iff.mp hmem).2.1
    rw [symmQOfParam_weightVech hQ_symm R₁] at hQ_ub
    have hle := (loewner_iff_dotProduct hQ_symm (1 / 2) ε_high).2.mp hQ_ub v
    have hmul : ε_high * dotProduct v v < dotProduct v (Q₁ *ᵥ v) := by
      have := mul_lt_mul_of_pos_right hε_high_lt hv_pos
      rwa [div_mul_cancel₀ _ hv_pos.ne'] at this
    linarith
  exact ⟨A, B, C, D, u_d, y_d, Q₁, R₁, x_bar, u_o, y_o, 1 / 2, ε_high,
    hMin, hLag, hTraj, hPE, hRank, hQ_pd, hR_pd, hFwdOpt, hKer,
    by norm_num, by norm_num, hε_high_gt, hSol, hNotMem, fun h ↦ hNotMem h.1⟩

end Papers.arxiv_2409_10884
