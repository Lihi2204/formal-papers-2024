module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yinjun Wang, Haixiang Lan, and Yinyu Ye, "A Tuning-Free Primal-Dual Splitting Algorithm for
Large-Scale Semidefinite Programming", arXiv:2402.00311, https://arxiv.org/abs/2402.00311.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_00311.AdaptiveVariants
public import Papers.arxiv_2402_00311.TuningFree

/-!
# Verified Counterexamples for Compiled Source Discrepancies

Formal counterexamples on genuine `Matrix.SymmFrobenius` and `EuclideanSpace` carriers under all
standing paper assumptions for the mathematical errata documented in
`README.md#formalization-notes`:

1. **Lemma A.1 (`Appendix.tex`, lines 171–199)**:
   - `erratum_lemma1_fails_without_R_bound`: without $0 < R \le 1 / \lambda_{\max}(\mathcal{A}^T
     \mathcal{A})$, taking $n = 1, m = 1, A_0 = E_{00}, R = 2$ makes $R^{-1} I - \mathcal{A}
     \mathcal{A}^T = -\frac{1}{2} I \prec 0$, impossible for $T \circ T^\dagger$.
   - `erratum_lemma1_fails_without_m_le_n_sq`: without $m \le n^2$, taking $n = 1, m = 2,
     A = (E_{00}, 0), R = 1/2$ satisfies $0 < R < 1 / \lambda_{\max}(\mathcal{A}^T\mathcal{A}) = 1$,
     yet $\mathrm{rank}(R^{-1} I_2 - \mathcal{A}\mathcal{A}^T) = 2 > 1$.
2. **Algorithms 2 & 3 (`Algm_Conv.tex`, lines 100, 124), Theorem 2.2 (lines 161–164), and
   `Appendix.tex` (line 226)**:
   - `erratum_alg2_wrong_sign_diverges`: with the printed `- C` proximal sign on a feasible
     $2 \times 2$ SDP ($A_0 = E_{00}, b = (1), C = E_{11}$, KKT pair $(E_{00}, 0)$), the $(1, 1)$
     entry satisfies $X^k_{11} \ge k \alpha_{\min} \to +\infty$ and never converges to a KKT pair.
   - `erratum_alg2_zero_stepsize_not_kkt`: omitting $\alpha_0 > 0, \beta_0 > 0$ allows
     $\alpha_k = \beta_k = 0$, stalling the PDHG updates at $(0, 0)$ (primal infeasible, without
     evaluating singular residual ratios $0/0$).
   - `erratum_alg2_negative_stepsize_not_kkt`: omitting $\alpha_0 > 0, \beta_0 > 0$ also allows
     $\alpha_0 = 1, \beta_0 = -1$ (satisfying $\alpha_0 \beta_0 \lVert \mathcal{A}
     \rVert_{\mathrm{op}}^2 = -1 < 1$), keeping $(X^k)$ stuck at $0$ (primal infeasible) with
     non-zero step sizes $\alpha_k > 0, \beta_k < 0$ at every step.
   - `erratum_appendix_kstar_inequality_reversed`: `Appendix.tex` line 226 writes $k^* > k$
     instead of $k > k^*$ when dividing by $\log \eta < 0$; false at $\epsilon_0 = 3/4, \eta = 1/2,
     k = 1$.
3. **Algorithm 5 (`Algm_Conv.tex`, lines 178–179) and `Appendix.tex` (lines 273–279)**:
   - `erratum_appendix_alpha_upper_bound_fails` and `erratum_appendix_alpha_lower_bound_fails`:
     explicit $2 \times 2$ feasible SDP trajectories where
     $\alpha_2 > \theta_{\max} \alpha_0 = 10^5$ and $\alpha_3 < \theta_{\min} \alpha_0 = 10^{-5}$,
     refuting `Appendix.tex` line 278.
   - `erratum_alg5_undamped_theta_mismatch`: at $k = 1$ (with $C = E_{00}, X^0 = 4 E_{00},
     y^1 = (1)$ and nonzero ratio denominator), using the un-damped $\theta_1$ printed on
     `Algm_Conv.tex` line 179 disagrees with the DRS-coupled update using $\alpha_1 / \alpha_0 =
     1 - \omega_1 + \omega_1 \theta_1$.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `Papers.arxiv_2402_00311`:

- `erratum_lemma1_fails_without_R_bound`, `erratum_lemma1_fails_without_m_le_n_sq`.
- `pdhgWrongSignStep`, `bpdrWrongSignIter`, `bpdrWrongSignSeq`, `erratum_alg2_wrong_sign_diverges`,
  `erratum_alg2_zero_stepsize_not_kkt`, `erratum_alg2_negative_stepsize_not_kkt`,
  `erratum_appendix_kstar_inequality_reversed`.
- `erratum_appendix_alpha_upper_bound_fails`, `erratum_appendix_alpha_lower_bound_fails`,
  `erratum_alg5_undamped_theta_mismatch`.

## Source correspondence

- `Algm_Conv.tex`: lines 98–101, 122–125, 161–164, 178–179.
- `Appendix.tex`: lines 171–199 (Lemma A.1), line 226, and lines 273–279.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_00311

/-! ### 1. Lemma A.1 Missing Hypotheses -/

section Lemma1Errata

/-- Counterexample to Lemma A.1 (`Appendix.tex` line 173) without $R \le 1 / \lambda_{\max}
(\mathcal{A}^T \mathcal{A})$: for $n = 1, m = 1, A_0 = E_{00}, R = 2$, no linear operator
$T : \mathbb{R}^{1\times 1} \to_L \mathbb{R}^1$ satisfies $T \circ T^\dagger = \frac{1}{2} I -
\mathcal{A} \mathcal{A}^\dagger$. -/
theorem erratum_lemma1_fails_without_R_bound :
    let A : Fin 1 → Matrix.SymmFrobenius (Fin 1) :=
      fun _ ↦ Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0
    ¬ ∃ T : EuclideanSpace ℝ (Fin 1 × Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1),
      T.comp T.adjoint =
        (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) -
          (sdpForwardOp A).comp (sdpAdjointOp A) := by
  intro A
  rintro ⟨T, hT⟩
  let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have hy_norm : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [y]
  have hAy : sdpAdjointOp A y = Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0 := by
    simp [y, A, sdpAdjointOp_apply]
  have hAy_norm : ‖sdpAdjointOp A y‖ ^ 2 = 1 := by
    rw [hAy, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    simp
  have h := congrArg (fun f ↦ inner ℝ y (f y)) hT
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply] at h
  rw [real_inner_comm (T (T.adjoint y)) y, ← ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm ((sdpForwardOp A) ((sdpAdjointOp A) y)) y,
    inner_sdpForwardOp_eq_inner_sdpAdjointOp, real_inner_self_eq_norm_sq,
    hy_norm, hAy_norm] at h
  have hnonneg : 0 ≤ ‖T.adjoint y‖ ^ 2 := sq_nonneg _
  linarith

/-- Counterexample to Lemma A.1 (`Appendix.tex` line 173) without $m \le n^2$: for $n = 1, m = 2,
A = (E_{00}, 0), R = 1/2$, we have $0 < R$ and $R \lVert \mathcal{A} \rVert_{\mathrm{op}}^2 < 1$,
yet no $T : \mathbb{R}^{1\times 1} \to_L \mathbb{R}^2$ satisfies
$T \circ T^\dagger = 2 I_2 - \mathcal{A} \mathcal{A}^\dagger$ because
$\mathrm{rank}(2 I_2 - \mathcal{A}\mathcal{A}^\dagger) = 2 > 1$. -/
theorem erratum_lemma1_fails_without_m_le_n_sq :
    let A : Fin 2 → Matrix.SymmFrobenius (Fin 1) :=
      ![Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0, 0]
    let R : ℝ := 1 / 2
    0 < R ∧ R * sdpOpNormSq A < 1 ∧
      ¬ ∃ T : EuclideanSpace ℝ (Fin 1 × Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        T.comp T.adjoint =
          R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
            (sdpForwardOp A).comp (sdpAdjointOp A) := by
  intro A R
  have hR : 0 < R := by norm_num [R]
  have hnorm_le : sdpOpNormSq A ≤ 1 := by
    have hop : ‖sdpForwardOp A‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
      rw [one_mul]
      have hsq : ‖sdpForwardOp A X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
        simp [sdpForwardOp_apply, A, Matrix.SymmFrobenius.inner_symmSingle_self_left]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg X) hsq
    rw [sdpOpNormSq_def]
    simpa only [one_pow] using pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hop 2
  have hRA : R * sdpOpNormSq A < 1 := by
    dsimp only [R]
    linarith
  refine ⟨hR, hRA, ?_⟩
  rintro ⟨T, hT⟩
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
      (sdpForwardOp A).comp (sdpAdjointOp A)
  have hS_surj : Function.Surjective S := by
    intro y
    refine ⟨WithLp.toLp 2 ![y.ofLp 0, (1 / 2 : ℝ) * y.ofLp 1], ?_⟩
    ext i
    fin_cases i
    · simp [S, R, A, sdpForwardOp_apply, sdpAdjointOp_apply,
        Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.toMatrix_symmSingle_self]
      ring
    · simp [S, R, A, sdpForwardOp_apply, sdpAdjointOp_apply]
  have hS_range : LinearMap.range S.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hS_surj
  have hle_range : LinearMap.range S.toLinearMap ≤ LinearMap.range T.toLinearMap := by
    rintro _ ⟨y, rfl⟩
    have hy := DFunLike.congr_fun hT y
    exact ⟨T.adjoint y, hy⟩
  have hfin_S : Module.finrank ℝ (LinearMap.range S.toLinearMap) = 2 := by
    rw [hS_range, finrank_top, finrank_euclideanSpace_fin]
  have hfin_T : Module.finrank ℝ (LinearMap.range T.toLinearMap) ≤ 1 := by
    calc Module.finrank ℝ (LinearMap.range T.toLinearMap)
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1 × Fin 1)) :=
          LinearMap.finrank_range_le T.toLinearMap
      _ = 1 := by simp [finrank_euclideanSpace]
  have hmono := Submodule.finrank_mono hle_range
  omega

end Lemma1Errata

/-! ### 2. Algorithms 2 & 3 (`- C` Sign, Negative Stepsizes) and Appendix `k^*` Inequality -/

section BalancingErrata

/-- PDHG step using the erroneous `- C` proximal sign printed in `Algm_Conv.tex` lines 100 and 124:
`XNext = Proj_{S_+^n}(X - α (A^T(y) - C))`. -/
noncomputable def pdhgWrongSignStep {n m : ℕ} (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (α β θ : ℝ) (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let XNext := (ProperCone.psdCone (Fin n)).proj (X - α • (sdpAdjointOp A y - C))
  let yNext := y + β • (sdpForwardOp A (XNext + θ • (XNext - X)) - b)
  (XNext, yNext)

private noncomputable def bpdrWrongSignOneStep {n m : ℕ}
    (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε : ℝ)
    (cur : (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ × ℝ) :
    (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ × ℝ :=
  let xy := cur.1
  let αk := cur.2.1
  let βk := cur.2.2.1
  let θk := cur.2.2.2
  let nxt := pdhgWrongSignStep A b C αk βk θk xy.1 xy.2
  let pk := ‖pdhgPrimalResidual A αk xy.1 nxt.1 xy.2 nxt.2‖
  let dk := ‖pdhgDualResidual A βk xy.1 nxt.1 xy.2 nxt.2‖
  (nxt, bpdrNextParams Δ ε pk dk αk βk)

/-- Full trajectory of Algorithm 2 (B-PDR) with the printed `- C` proximal sign. -/
noncomputable def bpdrWrongSignIter {n m : ℕ} (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ × ℝ × ℝ
  | 0 => ((X₀, y₀), α₀, β₀, θ₀)
  | k + 1 =>
    bpdrWrongSignOneStep A b C Δ (ε₀ * η ^ k)
      (bpdrWrongSignIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k)

/-- Iterate sequence `(X k, y k)` of Algorithm 2 (B-PDR) with the printed `- C` proximal sign. -/
noncomputable def bpdrWrongSignSeq {n m : ℕ} (A : Fin m → Matrix.SymmFrobenius (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (C : Matrix.SymmFrobenius (Fin n))
    (Δ ε₀ η α₀ β₀ θ₀ : ℝ) (X₀ : Matrix.SymmFrobenius (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (bpdrWrongSignIter A b C Δ ε₀ η α₀ β₀ θ₀ X₀ y₀ k).1

private lemma proj_psdCone_diag_ge {n : ℕ} (Z : Matrix.SymmFrobenius (Fin n)) (i : Fin n) :
    Z.toMatrix i i ≤ ((ProperCone.psdCone (Fin n)).proj Z).toMatrix i i := by
  have hpol : Z - (ProperCone.psdCone (Fin n)).proj Z ∈ (ProperCone.psdCone (Fin n)).polar :=
    (ProperCone.psdCone (Fin n)).sub_proj_mem_polar Z
  rw [ProperCone.mem_polar_psdCone_iff, ProperCone.mem_psdCone_iff] at hpol
  have hquad := hpol.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [Matrix.mulVec_single, dotProduct_single] using hquad

/-- Counterexample to Algorithm 2 / Theorem 2.2 (`Algm_Conv.tex` lines 100 and 161–164) with
the printed `- C` proximal sign: on the feasible $2 \times 2$ SDP with $A_0 = E_{00}, b = (1),
C = E_{11}$ (which admits the KKT pair $(E_{00}, 0)$ and satisfies $\alpha_0 \beta_0 \|A
\|_{\mathrm{op}}^2 < 1$ and $(\epsilon_0, \eta) \in (0, 1)^2$), the $(1, 1)$ entry satisfies
$X^k_{11} \ge k \alpha_{\min} \to +\infty$ and never converges to a KKT pair. -/
theorem erratum_alg2_wrong_sign_diverges :
    let A : Fin 1 → Matrix.SymmFrobenius (Fin 2) := ![Matrix.SymmFrobenius.symmSingle 0 0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    let α₀ : ℝ := 1 / 2
    let β₀ : ℝ := 1
    let ε₀ : ℝ := 1 / 2
    let η : ℝ := 1 / 2
    IsSdpKktPair A b C (Matrix.SymmFrobenius.symmSingle 0 0) 0 ∧
      (α₀ * β₀) * sdpOpNormSq A < 1 ∧
      ¬ ∃ XStar yStar, IsSdpKktPair A b C XStar yStar ∧
        Tendsto (fun k ↦ (bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).1) atTop (𝓝 XStar) := by
  intro A b C α₀ β₀ ε₀ η
  have hkkt : IsSdpKktPair A b C (Matrix.SymmFrobenius.symmSingle 0 0) 0 := by
    rw [isSdpKktPair_iff]
    refine ⟨ProperCone.symmSingle_self_mem_psdCone 0, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      simp [A, b, sdpForwardOp_apply, Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
        Matrix.SymmFrobenius.toMatrix_symmSingle_self]
    · simpa [C] using ProperCone.symmSingle_self_mem_psdCone (1 : Fin 2)
    · simp [C, Matrix.SymmFrobenius.toMatrix_symmSingle_self]
  have hnorm_le : sdpOpNormSq A ≤ 1 := by
    have hop : ‖sdpForwardOp A‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
      rw [one_mul]
      have hsq : ‖sdpForwardOp A X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
        simp only [sdpForwardOp_apply, A, Matrix.cons_val_zero,
          Matrix.SymmFrobenius.inner_symmSingle_self_left, Real.norm_eq_abs, sq_abs]
        have h0 : (X.toMatrix 0 0) ^ 2 ≤ ∑ j : Fin 2, (X.toMatrix 0 j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (X.toMatrix 0 j)) (Finset.mem_univ (0 : Fin 2))
        exact h0.trans (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          sq_nonneg (X.toMatrix i j)) (Finset.mem_univ (0 : Fin 2)))
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg X) hsq
    rw [sdpOpNormSq_def]
    simpa only [one_pow] using pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hop 2
  have hRA : (α₀ * β₀) * sdpOpNormSq A < 1 := by
    dsimp only [α₀, β₀]
    linarith
  refine ⟨hkkt, hRA, ?_⟩
  let α : ℕ → ℝ := fun k ↦ (bpdrWrongSignIter A b C 1 ε₀ η α₀ β₀ 1 0 0 k).2.1
  have hα₀_pos : 0 < α 0 := by
    change 0 < α₀
    norm_num [α₀]
  have hstep_α : ∀ k : ℕ,
      let ε := ε₀ * η ^ k
      α (k + 1) = α k / (1 - ε) ∨ α (k + 1) = α k ∨ α (k + 1) = α k * (1 - ε) := fun k ↦ by
    dsimp only [α, bpdrWrongSignIter, bpdrWrongSignOneStep]
    rw [bpdrNextParams_def]
    split_ifs <;> simp
  obtain ⟨αMin, αMax, hαMin, hα_Icc, -⟩ :=
    adaptive_damping_stepsize_bounds (α := α) hα₀_pos
      (by norm_num [ε₀]) (by norm_num [η]) hstep_α
  have hgrow : ∀ k : ℕ,
      (k : ℝ) * αMin ≤ ((bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).1).toMatrix 1 1 := by
    intro k
    induction k with
    | zero => simp [bpdrWrongSignSeq, bpdrWrongSignIter]
    | succ k ih =>
      have hαk : αMin ≤ α k := (hα_Icc k).1
      have hαk_pos : 0 < α k := hαMin.trans_le hαk
      have hstep :
          (bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 (k + 1)).1 =
            (ProperCone.psdCone (Fin 2)).proj
              ((bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).1 -
                α k • (sdpAdjointOp A (bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).2 - C)) :=
        rfl
      rw [hstep]
      have hdiag := proj_psdCone_diag_ge
        ((bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).1 -
          α k • (sdpAdjointOp A (bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).2 - C)) 1
      have hval : ((bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).1 -
          α k • (sdpAdjointOp A (bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).2 - C)).toMatrix 1 1 =
          ((bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).1).toMatrix 1 1 + α k := by
        simp [A, C, sdpAdjointOp_apply, Matrix.SymmFrobenius.toMatrix_symmSingle_self]
      rw [hval] at hdiag
      push_cast
      nlinarith
  rintro ⟨XStar, -, -, hX⟩
  have hentry_tendsto : Tendsto
      (fun k ↦ ((bpdrWrongSignSeq A b C 1 ε₀ η α₀ β₀ 1 0 0 k).1).toMatrix 1 1)
      atTop (𝓝 (XStar.toMatrix 1 1)) := by
    have hcont : Continuous (fun X : Matrix.SymmFrobenius (Fin 2) ↦ X.toMatrix 1 1) :=
      ((continuous_apply 1).comp (continuous_apply 1)).comp
        Matrix.SymmFrobenius.continuous_toMatrix
    exact (hcont.continuousAt.tendsto).comp hX
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hentry_tendsto).2
    (XStar.toMatrix 1 1 + 1) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt ((XStar.toMatrix 1 1 + 1) / αMin)
  let k := max K N
  have hk1 := hK k (le_max_left K N)
  have hk2 := hgrow k
  have hk3 : (XStar.toMatrix 1 1 + 1) / αMin < (k : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_max_right K N))
  have hk4 : XStar.toMatrix 1 1 + 1 < (k : ℝ) * αMin := (div_lt_iff₀ hαMin).mp hk3
  linarith

private lemma proj_psdCone_nonpos_symmSingle {c : ℝ} (hc : c ≤ 0) :
    (ProperCone.psdCone (Fin 1)).proj
      (c • Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0) = 0 := by
  symm
  rw [ProperCone.eq_proj_iff, ProperCone.mem_polar_psdCone_iff]
  refine ⟨(ProperCone.psdCone (Fin 1)).zero_mem, by simp, ?_⟩
  rw [sub_zero, ← neg_smul]
  exact (ProperCone.psdCone (Fin 1)).smul_mem
    (ProperCone.symmSingle_self_mem_psdCone 0) (neg_nonneg.mpr hc)

/-- Counterexample showing that omitting $\alpha_0 > 0, \beta_0 > 0$ in Algorithms 2 and 3
(`Algm_Conv.tex` lines 98 and 122, which write only $\alpha_0 \beta_0 < 1/\lambda_{\max}
(\mathcal{A}^T \mathcal{A})$) allows zero step sizes $\alpha_k = \beta_k = 0$: without evaluating
singular residual ratios $0/0$, the PDHG updates (under either $+ C$ or the printed $- C$ sign)
stall at $(0, 0)$, which is primal infeasible even though $(E_{00}, 0)$ is a KKT pair. -/
theorem erratum_alg2_zero_stepsize_not_kkt :
    let A : Fin 1 → Matrix.SymmFrobenius (Fin 2) := ![Matrix.SymmFrobenius.symmSingle 0 0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
    IsSdpKktPair A b C (Matrix.SymmFrobenius.symmSingle 0 0) 0 ∧
      ((0 : ℝ) * 0) * sdpOpNormSq A < 1 ∧
      (∀ k : ℕ, pdhgSeq A b C (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) 0 0 k = (0, 0)) ∧
      pdhgWrongSignStep A b C 0 0 1 0 0 = (0, 0) ∧
      ¬ ∃ yStar, IsSdpKktPair A b C 0 yStar := by
  intro A b C
  have hkkt : IsSdpKktPair A b C (Matrix.SymmFrobenius.symmSingle 0 0) 0 := by
    rw [isSdpKktPair_iff]
    refine ⟨ProperCone.symmSingle_self_mem_psdCone 0, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      simp [A, b, sdpForwardOp_apply, Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
        Matrix.SymmFrobenius.toMatrix_symmSingle_self]
    · simpa [C] using ProperCone.symmSingle_self_mem_psdCone (1 : Fin 2)
    · simp [C, Matrix.SymmFrobenius.toMatrix_symmSingle_self]
  refine ⟨hkkt, by norm_num, ?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero => exact pdhgSeq_zero A b C (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) 0 0
    | succ k ih =>
      rw [pdhgSeq_succ, ih]
      exact Prod.ext (by simp) (by simp)
  · simp [pdhgWrongSignStep]
  · rintro ⟨yStar, hkkt'⟩
    have hb := (isSdpKktPair_iff.mp hkkt').2.1
    rw [map_zero] at hb
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hb
    simp [b] at h0

/-- Counterexample showing that omitting $\alpha_0 > 0, \beta_0 > 0$ in Algorithms 2 and 3
(`Algm_Conv.tex` lines 98 and 122, which write only $\alpha_0 \beta_0 < 1/\lambda_{\max}
(\mathcal{A}^T \mathcal{A})$) allows $\alpha_0 = 1, \beta_0 = -1$ (satisfying
$\alpha_0 \beta_0 \lVert \mathcal{A} \rVert_{\mathrm{op}}^2 = -1 < 1$, with non-zero step sizes
$\alpha_k > 0, \beta_k < 0$ at every iteration), under which the primal iterates stay stuck at
$X^k = 0$ (primal infeasible) and never converge to a KKT pair. -/
theorem erratum_alg2_negative_stepsize_not_kkt :
    let A : Fin 1 → Matrix.SymmFrobenius (Fin 1) := ![Matrix.SymmFrobenius.symmSingle 0 0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 1) := 0
    let α₀ : ℝ := 1
    let β₀ : ℝ := -1
    IsSdpKktPair A b C (Matrix.SymmFrobenius.symmSingle 0 0) 0 ∧
      (α₀ * β₀) * sdpOpNormSq A < 1 ∧
      (∀ k : ℕ,
        0 < bpdrAlpha A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k ∧
        bpdrBeta A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k < 0 ∧
        (bpdrSeq A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k).1 = 0) ∧
      ¬ ∃ XStar yStar, IsSdpKktPair A b C XStar yStar ∧
        Tendsto (fun k ↦ (bpdrSeq A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k).1) atTop (𝓝 XStar) := by
  intro A b C α₀ β₀
  have hkkt : IsSdpKktPair A b C (Matrix.SymmFrobenius.symmSingle 0 0) 0 := by
    rw [isSdpKktPair_iff]
    refine ⟨ProperCone.symmSingle_self_mem_psdCone 0, ?_, by simp [C], by simp [C]⟩
    ext i
    fin_cases i
    simp [A, b, sdpForwardOp_apply, Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
      Matrix.SymmFrobenius.toMatrix_symmSingle_self]
  have hRA : (α₀ * β₀) * sdpOpNormSq A < 1 := by
    rw [sdpOpNormSq_def]
    dsimp only [α₀, β₀]
    nlinarith [sq_nonneg ‖sdpForwardOp A‖]
  have hstate : ∀ k : ℕ,
      0 < bpdrAlpha A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k ∧
      bpdrBeta A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k < 0 ∧
      (bpdrSeq A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k).1 = 0 ∧
      0 ≤ ((bpdrSeq A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k).2).ofLp 0 := by
    intro k
    induction k with
    | zero =>
      rw [bpdrAlpha_zero, bpdrBeta_zero, bpdrSeq_zero]
      refine ⟨by norm_num [α₀], by norm_num [β₀], rfl, by simp⟩
    | succ k ih =>
      rcases ih with ⟨hα, hβ, hX, hy⟩
      set xy := bpdrSeq A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k
      set αk := bpdrAlpha A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k
      set βk := bpdrBeta A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k
      set θk := bpdrTheta A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k
      have hadj : sdpAdjointOp A xy.2 =
          (xy.2.ofLp 0) • Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0 := by
        ext i j
        fin_cases i
        fin_cases j
        simp [A, sdpAdjointOp_apply]
      have hXnext : (pdhgStep A b C αk βk θk xy.1 xy.2).1 = 0 := by
        rw [pdhgStep_fst, hX, add_zero, hadj, zero_sub, smul_smul, ← neg_smul]
        exact proj_psdCone_nonpos_symmSingle (by nlinarith)
      have hynext : 0 ≤ ((pdhgStep A b C αk βk θk xy.1 xy.2).2).ofLp 0 := by
        rw [pdhgStep_snd, hXnext, hX]
        simp [A, b]
        linarith
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1mε : 0 < 1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [bpdrAlpha_succ]
        dsimp only
        rw [bpdrNextParams_def]
        split_ifs
        · exact div_pos hα h1mε
        · exact hα
        · exact mul_pos hα h1mε
      · rw [bpdrBeta_succ]
        dsimp only
        rw [bpdrNextParams_def]
        split_ifs
        · exact mul_neg_of_neg_of_pos hβ h1mε
        · exact hβ
        · exact div_neg_of_neg_of_pos hβ h1mε
      · rw [bpdrSeq_eq_pdhgSeq, pdhgSeq_succ, ← bpdrSeq_eq_pdhgSeq]
        exact hXnext
      · rw [bpdrSeq_eq_pdhgSeq, pdhgSeq_succ, ← bpdrSeq_eq_pdhgSeq]
        exact hynext
  refine ⟨hkkt, hRA, fun k ↦ ⟨(hstate k).1, (hstate k).2.1, (hstate k).2.2.1⟩, ?_⟩
  rintro ⟨XStar, yStar, hkkt', hX⟩
  have hb := (isSdpKktPair_iff.mp hkkt').2.1
  have hconst : (fun k ↦ (bpdrSeq A b C 1 (1 / 2) (1 / 2) α₀ β₀ 1 0 0 k).1) = fun _ ↦ 0 :=
    funext fun k ↦ (hstate k).2.2.1
  rw [hconst] at hX
  have hX0 : XStar = 0 := tendsto_nhds_unique hX tendsto_const_nhds
  rw [hX0, map_zero] at hb
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hb
  simp [b] at h0

/-- Counterexample to `Appendix.tex` line 226, which asserts
$1 - \epsilon_0 \eta^k > \frac{1}{2} \iff \log(\frac{1}{2\epsilon_0}) > k \log \eta \iff k^* > k$
with $k^* = \log(\frac{1}{2\epsilon_0}) / \log \eta$: dividing by $\log \eta < 0$ reverses the
inequality to $k > k^*$. At $\epsilon_0 = 3/4, \eta = 1/2, k = 1$,
$1 - \epsilon_0 \eta^k = 5/8 > 1/2$ holds while $k^* > k$ is false. -/
theorem erratum_appendix_kstar_inequality_reversed :
    let ε₀ : ℝ := 3 / 4
    let η : ℝ := 1 / 2
    let k : ℕ := 1
    ε₀ ∈ Set.Ioo 0 1 ∧ η ∈ Set.Ioo 0 1 ∧
      1 - ε₀ * η ^ k > 1 / 2 ∧
      ¬ (Real.log (1 / (2 * ε₀)) / Real.log η > (k : ℝ)) := by
  intro ε₀ η k
  refine ⟨by norm_num [ε₀], by norm_num [η], by norm_num [ε₀, η, k], ?_⟩
  have hlog_neg : Real.log η < 0 := Real.log_neg (by norm_num [η]) (by norm_num [η])
  have hlog_gt : Real.log η < Real.log (1 / (2 * ε₀)) :=
    Real.log_lt_log (by norm_num [η]) (by norm_num [ε₀, η])
  intro hgt
  rw [gt_iff_lt] at hgt
  have h1 := (lt_div_iff_of_neg hlog_neg).mp hgt
  simp only [k, Nat.cast_one, one_mul] at h1
  linarith

end BalancingErrata

/-! ### 3. Algorithm 5 (`Algm_Conv.tex` L178–179) and Appendix A.3 (`Appendix.tex` L273–279) -/

section TuningFreeErrata

private noncomputable def err3A : Fin 2 → Matrix.SymmFrobenius (Fin 2) :=
  ![Matrix.SymmFrobenius.symmSingle 0 0, Matrix.SymmFrobenius.symmSingle 1 1]

private noncomputable def err3B : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private noncomputable def err3X₀ : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.symmSingle 0 0

private lemma isSdpKktPair_err3 : IsSdpKktPair err3A err3B 0 err3X₀ 0 := by
  rw [isSdpKktPair_iff]
  refine ⟨ProperCone.symmSingle_self_mem_psdCone 0, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [err3A, err3B, err3X₀, sdpForwardOp_apply,
      Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.toMatrix_symmSingle_self]
  · simp
  · simp

private lemma sdpOpNormSq_err3_le_one : sdpOpNormSq err3A ≤ 1 := by
  have hop : ‖sdpForwardOp err3A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
    rw [one_mul]
    have hsq : ‖sdpForwardOp err3A X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
        Fin.sum_univ_two]
      simp only [sdpForwardOp_apply, err3A, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.SymmFrobenius.inner_symmSingle_self_left, Real.norm_eq_abs, sq_abs]
      have h0 : (X.toMatrix 0 0) ^ 2 ≤ ∑ j : Fin 2, (X.toMatrix 0 j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (X.toMatrix 0 j)) (Finset.mem_univ (0 : Fin 2))
      have h1 : (X.toMatrix 1 1) ^ 2 ≤ ∑ j : Fin 2, (X.toMatrix 1 j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (X.toMatrix 1 j)) (Finset.mem_univ (1 : Fin 2))
      simp only [Fin.sum_univ_two] at h0 h1 ⊢
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg X) hsq
  rw [sdpOpNormSq_def]
  simpa only [one_pow] using pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hop 2

private lemma proj_diag_pos_neg {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 0) :
    (ProperCone.psdCone (Fin 2)).proj
      (a • Matrix.SymmFrobenius.symmSingle 0 0 + c • Matrix.SymmFrobenius.symmSingle 1 1) =
    a • Matrix.SymmFrobenius.symmSingle 0 0 := by
  symm
  rw [ProperCone.eq_proj_iff, ProperCone.mem_polar_psdCone_iff]
  have hsub : a • Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 +
      c • Matrix.SymmFrobenius.symmSingle 1 1 -
      a • Matrix.SymmFrobenius.symmSingle 0 0 =
      c • Matrix.SymmFrobenius.symmSingle 1 1 := by abel
  refine ⟨(ProperCone.psdCone (Fin 2)).smul_mem (ProperCone.symmSingle_self_mem_psdCone 0) ha,
    ?_, ?_⟩
  · rw [hsub, inner_smul_left, inner_smul_right,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_self]
    simp
  · rw [hsub, ← neg_smul]
    exact (ProperCone.psdCone (Fin 2)).smul_mem
      (ProperCone.symmSingle_self_mem_psdCone 1) (neg_nonneg.mpr hc)

private lemma err3_invariant_step {α yval : ℝ} (hα : 0 < α) (hyval : 0 ≤ yval) :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, yval]
    (ProperCone.psdCone (Fin 2)).proj (err3X₀ - α • (sdpAdjointOp err3A y + 0)) = err3X₀ ∧
      sdpForwardOp err3A err3X₀ = err3B ∧
      ‖err3X₀‖ = 1 ∧
      ‖err3X₀ - err3X₀ + α • sdpAdjointOp err3A y‖ = α * yval := by
  intro y
  have hadj : sdpAdjointOp err3A y = yval • Matrix.SymmFrobenius.symmSingle 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [y, err3A, sdpAdjointOp_apply]
  have harg : err3X₀ - α • (sdpAdjointOp err3A y + 0) =
      (1 : ℝ) • Matrix.SymmFrobenius.symmSingle 0 0 +
        (-(α * yval)) • Matrix.SymmFrobenius.symmSingle 1 1 := by
    rw [add_zero, hadj, err3X₀, one_smul, smul_smul, neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [harg, proj_diag_pos_neg zero_le_one (neg_nonpos.mpr (mul_nonneg hα.le hyval)),
      one_smul, err3X₀]
  · ext i
    fin_cases i <;> simp [err3A, err3B, err3X₀, sdpForwardOp_apply,
      Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.toMatrix_symmSingle_self]
  · have hsq : ‖err3X₀‖ ^ 2 = 1 := by
      rw [err3X₀, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      simp [Matrix.SymmFrobenius.toMatrix_symmSingle_self]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg err3X₀])
  · rw [sub_self, zero_add, hadj, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hα.le hyval)]
    have h1 : ‖Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1‖ = 1 := by
      have hsq : ‖Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1‖ ^ 2 = 1 := by
        rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
        simp [Matrix.SymmFrobenius.toMatrix_symmSingle_self]
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [norm_nonneg (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1)])
    rw [h1, mul_one]

/-- Counterexample to `Appendix.tex` line 278 ($\alpha_k \le \theta_{\max} \alpha_0$): on the
feasible $2 \times 2$ SDP `(diag(1, 0), (1, 0), 0)` with $\epsilon = 1 \ge \lambda_{\max}
(\mathcal{A}^T \mathcal{A})$, $X^0 = E_{00}$, and $y^1 = (0, 10^{-11})$, Algorithm 5 produces
$\alpha_2 > 10^5 = \theta_{\max} \alpha_0$. -/
theorem erratum_appendix_alpha_upper_bound_fails :
    let A : Fin 2 → Matrix.SymmFrobenius (Fin 2) :=
      ![Matrix.SymmFrobenius.symmSingle 0 0, Matrix.SymmFrobenius.symmSingle 1 1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let X₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    IsSdpKktPair A b 0 X₀ 0 ∧
      sdpOpNormSq A ≤ 1 ∧
      tuningFreeThetaMax * 1 <
        tuningFreeAlpha A b 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
          omegaSeq X₀ (WithLp.toLp 2 ![0, (1e-11 : ℝ)]) 2 := by
  change IsSdpKktPair err3A err3B 0 err3X₀ 0 ∧
    sdpOpNormSq err3A ≤ 1 ∧
    tuningFreeThetaMax * 1 <
      tuningFreeAlpha err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
        omegaSeq err3X₀ (WithLp.toLp 2 ![0, (1e-11 : ℝ)]) 2
  refine ⟨isSdpKktPair_err3, sdpOpNormSq_err3_le_one, ?_⟩
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (1e-11 : ℝ)]
  have hω1_gt : (1 / 2 : ℝ) < omegaSeq 1 := by
    rw [omegaSeq_def]
    have h1 : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-(1 : ℕ) / 100 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    simpa [Real.rpow_neg_one] using h1
  have hω2_gt : (1 / 2 : ℝ) < omegaSeq 2 := by
    rw [omegaSeq_def]
    have h1 : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-(2 : ℕ) / 100 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    simpa [Real.rpow_neg_one] using h1
  obtain ⟨hX1, hAX1, hnX1, hden1⟩ := err3_invariant_step (yval := 1e-11) zero_lt_one (by norm_num)
  have hθ1 : tuningFreeTheta err3A tuningFreeThetaMin tuningFreeThetaMax 1 err3X₀ err3X₀ y₁ =
      tuningFreeThetaMax := by
    rw [tuningFreeTheta_def, tuningFreeRatio_def, hnX1, hden1, one_mul, tuningFreeThetaMin_def,
      tuningFreeThetaMax_def]
    norm_num
  have hraw1 : tuningFreeRawTheta err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 1 = tuningFreeThetaMax := by
    rw [tuningFreeRawTheta_succ]
    dsimp only
    rw [tuningFreeSeq_zero, tuningFreeAlpha_zero, hX1, hθ1]
  have hα1_eq : tuningFreeAlpha err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 1 = tuningFreeFactor (omegaSeq 1) tuningFreeThetaMax := by
    rw [tuningFreeAlpha_succ, hraw1, tuningFreeAlpha_zero, mul_one]
  set α₁ := tuningFreeFactor (omegaSeq 1) tuningFreeThetaMax
  have hα₁_gt : (49999 : ℝ) < α₁ := by
    dsimp only [α₁]
    rw [tuningFreeFactor_def, tuningFreeThetaMax_def]
    nlinarith [omegaSeq_le_one 1]
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₁_le : α₁ ≤ 1e5 := by
    dsimp only [α₁]
    rw [tuningFreeFactor_def, tuningFreeThetaMax_def]
    nlinarith [omegaSeq_pos 1, omegaSeq_le_one 1]
  have hseq1 : tuningFreeSeq err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 1 = (err3X₀, y₁) := by
    rw [tuningFreeSeq_succ]
    dsimp only
    rw [tuningFreeSeq_zero, tuningFreeAlpha_zero, hX1]
    simp only [sub_self, smul_zero, add_zero, hAX1]
  obtain ⟨hX2, -, hnX2, hden2⟩ := err3_invariant_step (yval := 1e-11) hα₁_pos (by norm_num)
  have hθ2 : tuningFreeTheta err3A tuningFreeThetaMin tuningFreeThetaMax α₁ err3X₀ err3X₀ y₁ =
      tuningFreeThetaMax := by
    rw [tuningFreeTheta_def, tuningFreeRatio_def, hnX2, hden2, tuningFreeThetaMin_def,
      tuningFreeThetaMax_def]
    have hdiv : (1e5 : ℝ) ≤ 1 / (α₁ * 1e-11) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [min_eq_left hdiv, max_eq_right (by norm_num)]
  have hraw2 : tuningFreeRawTheta err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 2 = tuningFreeThetaMax := by
    rw [tuningFreeRawTheta_succ]
    dsimp only
    rw [hseq1, hα1_eq]
    change tuningFreeTheta err3A tuningFreeThetaMin tuningFreeThetaMax α₁ err3X₀
      ((ProperCone.psdCone (Fin 2)).proj (err3X₀ - α₁ • (sdpAdjointOp err3A y₁ + 0))) y₁ = _
    rw [hX2, hθ2]
  have hα2_eq :
      tuningFreeAlpha err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1 omegaSeq
        err3X₀ y₁ 2 = tuningFreeFactor (omegaSeq 2) tuningFreeThetaMax * α₁ := by
    rw [tuningFreeAlpha_succ, hraw2, hα1_eq]
  have hf2_gt : (49999 : ℝ) < tuningFreeFactor (omegaSeq 2) 1e5 := by
    rw [tuningFreeFactor_def]
    nlinarith [omegaSeq_le_one 2]
  rw [hα2_eq, tuningFreeThetaMax_def]
  nlinarith

private noncomputable def err3BigY : ℝ := (10 : ℝ) ^ (16 : ℕ)

private lemma err3BigY_eq : err3BigY = (10 : ℝ) ^ (16 : ℕ) := by
  unfold err3BigY
  rfl

/-- Counterexample to `Appendix.tex` line 278 ($\theta_{\min} \alpha_0 \le \alpha_k$): on the same
feasible $2 \times 2$ SDP with $\epsilon = 1$, $X^0 = E_{00}$, and $y^1 = (0, 10^{16})$, Algorithm 5
produces $\alpha_3 < 10^{-5} = \theta_{\min} \alpha_0$. -/
theorem erratum_appendix_alpha_lower_bound_fails :
    let A : Fin 2 → Matrix.SymmFrobenius (Fin 2) :=
      ![Matrix.SymmFrobenius.symmSingle 0 0, Matrix.SymmFrobenius.symmSingle 1 1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let X₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    IsSdpKktPair A b 0 X₀ 0 ∧
      sdpOpNormSq A ≤ 1 ∧
      tuningFreeAlpha A b 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
        omegaSeq X₀ (WithLp.toLp 2 ![0, (10 : ℝ) ^ (16 : ℕ)]) 3 <
        tuningFreeThetaMin * 1 := by
  change IsSdpKktPair err3A err3B 0 err3X₀ 0 ∧
    sdpOpNormSq err3A ≤ 1 ∧
    tuningFreeAlpha err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ (WithLp.toLp 2 ![0, err3BigY]) 3 <
      tuningFreeThetaMin * 1
  refine ⟨isSdpKktPair_err3, sdpOpNormSq_err3_le_one, ?_⟩
  have hbigY : (10 : ℝ) ^ (16 : ℕ) ≤ err3BigY := le_of_eq err3BigY_eq.symm
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, err3BigY]
  have hbase : (2 : ℝ) ^ (-1 / 100 : ℝ) = omegaSeq 1 := by
    rw [omegaSeq_def]
    norm_num
  have hω1_gt : (99 / 100 : ℝ) < omegaSeq 1 := by
    have hber : (2 : ℝ) ≤ (101 / 100 : ℝ) ^ (100 : ℕ) := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 100) 100
      linarith
    have hprod_lt : ((99 / 100 : ℝ) ^ (100 : ℕ)) * ((101 / 100 : ℝ) ^ (100 : ℕ)) < 1 := by
      rw [← mul_pow]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by decide)
    have hpow : ((99 / 100 : ℝ) ^ (100 : ℕ)) < (2 : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      have hpos : (0 : ℝ) ≤ (99 / 100 : ℝ) ^ (100 : ℕ) := by positivity
      nlinarith
    rw [omegaSeq_def]
    have hlt : (99 / 100 : ℝ) < ((2 : ℝ) ^ (-1 : ℝ)) ^ ((100 : ℕ)⁻¹ : ℝ) := by
      rw [Real.lt_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num)]
      rwa [Real.rpow_natCast]
    rwa [← Real.rpow_mul zero_le_two, show (-1 : ℝ) * ((100 : ℕ) : ℝ)⁻¹ = -(1 : ℕ) / 100 by
      norm_num] at hlt
  have hω2_gt : (98 / 100 : ℝ) < omegaSeq 2 := by
    rw [omegaSeq_eq_pow, hbase, sq]
    nlinarith [omegaSeq_pos 1]
  have hω3_gt : (97 / 100 : ℝ) < omegaSeq 3 := by
    rw [omegaSeq_eq_pow, hbase, pow_succ]
    nlinarith [omegaSeq_pos 1, omegaSeq_pos 2]
  obtain ⟨hX1, hAX1, hnX1, hden1⟩ :=
    err3_invariant_step (yval := err3BigY) zero_lt_one (by positivity)
  have hθ1 : tuningFreeTheta err3A tuningFreeThetaMin tuningFreeThetaMax 1 err3X₀ err3X₀ y₁ =
      tuningFreeThetaMin := by
    rw [tuningFreeTheta_def, tuningFreeRatio_def, hnX1, hden1, one_mul, tuningFreeThetaMin_def,
      tuningFreeThetaMax_def]
    have hdiv : 1 / err3BigY ≤ (1e-5 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [min_eq_right (by linarith), max_eq_left hdiv]
  have hraw1 : tuningFreeRawTheta err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 1 = tuningFreeThetaMin := by
    rw [tuningFreeRawTheta_succ]
    dsimp only
    rw [tuningFreeSeq_zero, tuningFreeAlpha_zero, hX1, hθ1]
  have hα1_eq : tuningFreeAlpha err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 1 = tuningFreeFactor (omegaSeq 1) tuningFreeThetaMin := by
    rw [tuningFreeAlpha_succ, hraw1, tuningFreeAlpha_zero, mul_one]
  set α₁ := tuningFreeFactor (omegaSeq 1) tuningFreeThetaMin
  have hα₁_ge : (1e-5 : ℝ) ≤ α₁ := by
    dsimp only [α₁]
    rw [tuningFreeFactor_def, tuningFreeThetaMin_def]
    nlinarith [omegaSeq_le_one 1]
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₁_lt : α₁ < 1 / 90 := by
    dsimp only [α₁]
    rw [tuningFreeFactor_def, tuningFreeThetaMin_def]
    nlinarith [omegaSeq_pos 1]
  have hseq1 : tuningFreeSeq err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 1 = (err3X₀, y₁) := by
    rw [tuningFreeSeq_succ]
    dsimp only
    rw [tuningFreeSeq_zero, tuningFreeAlpha_zero, hX1]
    simp only [sub_self, smul_zero, add_zero, hAX1]
  obtain ⟨hX2, hAX2, hnX2, hden2⟩ :=
    err3_invariant_step (yval := err3BigY) hα₁_pos (by positivity)
  have hθ2 : tuningFreeTheta err3A tuningFreeThetaMin tuningFreeThetaMax α₁ err3X₀ err3X₀ y₁ =
      tuningFreeThetaMin := by
    rw [tuningFreeTheta_def, tuningFreeRatio_def, hnX2, hden2, tuningFreeThetaMin_def,
      tuningFreeThetaMax_def]
    have hdiv : 1 / (α₁ * err3BigY) ≤ (1e-5 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [min_eq_right (by linarith), max_eq_left hdiv]
  have hraw2 : tuningFreeRawTheta err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 2 = tuningFreeThetaMin := by
    rw [tuningFreeRawTheta_succ]
    dsimp only
    rw [hseq1, hα1_eq]
    change tuningFreeTheta err3A tuningFreeThetaMin tuningFreeThetaMax α₁ err3X₀
      ((ProperCone.psdCone (Fin 2)).proj (err3X₀ - α₁ • (sdpAdjointOp err3A y₁ + 0))) y₁ = _
    rw [hX2, hθ2]
  have hα2_eq : tuningFreeAlpha err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 2 = tuningFreeFactor (omegaSeq 2) tuningFreeThetaMin * α₁ := by
    rw [tuningFreeAlpha_succ, hraw2, hα1_eq]
  set α₂ := tuningFreeFactor (omegaSeq 2) tuningFreeThetaMin * α₁
  have hf2_ge : (1e-5 : ℝ) ≤ tuningFreeFactor (omegaSeq 2) tuningFreeThetaMin := by
    rw [tuningFreeFactor_def, tuningFreeThetaMin_def]
    nlinarith [omegaSeq_le_one 2]
  have hf2_lt : tuningFreeFactor (omegaSeq 2) tuningFreeThetaMin < 1 / 45 := by
    rw [tuningFreeFactor_def, tuningFreeThetaMin_def]
    nlinarith [omegaSeq_pos 2]
  have hα₂_ge : (1e-10 : ℝ) ≤ α₂ := by
    dsimp only [α₂]
    nlinarith
  have hα₂_pos : 0 < α₂ := by linarith
  have hα₂_lt : α₂ < 1 / 4000 := by
    dsimp only [α₂]
    nlinarith
  have hseq2 : tuningFreeSeq err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 2 = (err3X₀, y₁) := by
    rw [tuningFreeSeq_succ]
    dsimp only
    rw [hseq1, hα1_eq]
    change (((ProperCone.psdCone (Fin 2)).proj (err3X₀ - α₁ • (sdpAdjointOp err3A y₁ + 0))), _) = _
    rw [hX2]
    simp only [sub_self, smul_zero, add_zero, hAX2]
  obtain ⟨hX3, -, hnX3, hden3⟩ :=
    err3_invariant_step (yval := err3BigY) hα₂_pos (by positivity)
  have hθ3 : tuningFreeTheta err3A tuningFreeThetaMin tuningFreeThetaMax α₂ err3X₀ err3X₀ y₁ =
      tuningFreeThetaMin := by
    rw [tuningFreeTheta_def, tuningFreeRatio_def, hnX3, hden3, tuningFreeThetaMin_def,
      tuningFreeThetaMax_def]
    have hdiv : 1 / (α₂ * err3BigY) ≤ (1e-5 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [min_eq_right (by linarith), max_eq_left hdiv]
  have hraw3 : tuningFreeRawTheta err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1
      omegaSeq err3X₀ y₁ 3 = tuningFreeThetaMin := by
    rw [tuningFreeRawTheta_succ]
    dsimp only
    rw [hseq2, hα2_eq]
    change tuningFreeTheta err3A tuningFreeThetaMin tuningFreeThetaMax α₂ err3X₀
      ((ProperCone.psdCone (Fin 2)).proj (err3X₀ - α₂ • (sdpAdjointOp err3A y₁ + 0))) y₁ = _
    rw [hX3, hθ3]
  have hf3_lt : tuningFreeFactor (omegaSeq 3) tuningFreeThetaMin < 1 / 30 := by
    rw [tuningFreeFactor_def, tuningFreeThetaMin_def]
    nlinarith [omegaSeq_pos 3]
  have hα3_eq :
      tuningFreeAlpha err3A err3B 0 1 tuningFreeThetaMin tuningFreeThetaMax 1 omegaSeq
        err3X₀ y₁ 3 = tuningFreeFactor (omegaSeq 3) tuningFreeThetaMin * α₂ := by
    rw [tuningFreeAlpha_succ, hraw3, hα2_eq]
  have hf3_nonneg : 0 ≤ tuningFreeFactor (omegaSeq 3) (1e-5 : ℝ) := by
    rw [tuningFreeFactor_def]
    nlinarith only [omegaSeq_pos 3, omegaSeq_le_one 3]
  refine hα3_eq.trans_lt ?_
  rw [tuningFreeThetaMin_def] at hf3_lt ⊢
  clear_value α₂
  generalize tuningFreeFactor (omegaSeq 3) (1e-5 : ℝ) = f₃ at hf3_lt hf3_nonneg ⊢
  nlinarith only [hα₂_pos, hα₂_lt, hf3_lt, hf3_nonneg]

/-- Discrepancy at $k = 1$ between the literal un-damped extrapolation $\theta_1$ printed on
`Algm_Conv.tex` line 179 and the DRS-coupled extrapolation $\alpha_1 / \alpha_0 = 1 - \omega_1 +
\omega_1 \theta_1$ required by `Appendix.tex` line 154: on $n = 1, m = 1, A_0 = E_{00}, b = (1),
C = E_{00}, \epsilon = 1, X^0 = 4 E_{00}, y^1 = (1)$ (where the ratio denominator equals $1 \ne 0$
and $(E_{00}, (-1))$ is a KKT pair), the two $y^2$ updates differ strictly. -/
theorem erratum_alg5_undamped_theta_mismatch :
    let A : Fin 1 → Matrix.SymmFrobenius (Fin 1) :=
      ![Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let C : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0
    let X₀ : Matrix.SymmFrobenius (Fin 1) :=
      (4 : ℝ) • Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0
    let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let X₁ := (ProperCone.psdCone (Fin 1)).proj (X₀ - (1 : ℝ) • (sdpAdjointOp A y₁ + C))
    let θ₁ := tuningFreeTheta A tuningFreeThetaMin tuningFreeThetaMax 1 X₀ X₁ y₁
    let α₁ := tuningFreeFactor (omegaSeq 1) θ₁ * 1
    let β₁ := (1 * α₁)⁻¹
    let y₂_literal := y₁ + β₁ • (sdpForwardOp A (X₁ + θ₁ • (X₁ - X₀)) - b)
    let y₂_drs := (pdhgDrsOrderStep A b C 1⁻¹ 1 α₁ X₀ y₁).2
    IsSdpKktPair A b C (Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0) (WithLp.toLp 2 ![-1]) ∧
      ‖X₁ - X₀ + (1 : ℝ) • sdpAdjointOp A y₁‖ ≠ 0 ∧
      y₂_literal ≠ y₂_drs := by
  intro A b C X₀ y₁ X₁ θ₁ α₁ β₁ y₂_literal y₂_drs
  have hkkt :
      IsSdpKktPair A b C (Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0)
        (WithLp.toLp 2 ![-1]) := by
    rw [isSdpKktPair_iff]
    refine ⟨ProperCone.symmSingle_self_mem_psdCone 0, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      simp [A, b, sdpForwardOp_apply, Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
        Matrix.SymmFrobenius.toMatrix_symmSingle_self]
    · have hzero : C + sdpAdjointOp A (WithLp.toLp 2 ![-1]) = 0 := by
        ext i j
        fin_cases i
        fin_cases j
        simp [C, A, sdpAdjointOp_apply]
      rw [hzero]
      exact (ProperCone.psdCone (Fin 1)).zero_mem
    · have hzero : C + sdpAdjointOp A (WithLp.toLp 2 ![-1]) = 0 := by
        ext i j
        fin_cases i
        fin_cases j
        simp [C, A, sdpAdjointOp_apply]
      rw [hzero, inner_zero_left]
  have hX₁ : X₁ = (2 : ℝ) • Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0 := by
    have harg : X₀ - (1 : ℝ) • (sdpAdjointOp A y₁ + C) =
        (2 : ℝ) • Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [X₀, A, y₁, C, sdpAdjointOp_apply]
      norm_num
    dsimp only [X₁]
    rw [harg]
    exact ProperCone.proj_of_mem
      ((ProperCone.psdCone (Fin 1)).smul_mem (ProperCone.symmSingle_self_mem_psdCone 0)
        (by norm_num))
  have hproj : (ProperCone.psdCone (Fin 1)).proj (X₀ - (1 : ℝ) • (sdpAdjointOp A y₁ + C)) =
      (2 : ℝ) • Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0 := hX₁
  have he00_norm : ‖Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0‖ = 1 := by
    have hsq : ‖Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0‖ ^ 2 = 1 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      simp [Matrix.SymmFrobenius.toMatrix_symmSingle_self]
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0)])
  have hden_vec : X₁ - X₀ + (1 : ℝ) • sdpAdjointOp A y₁ =
      -(Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [hX₁, X₀, A, y₁, sdpAdjointOp_apply]
    ring
  have hden_norm : ‖X₁ - X₀ + (1 : ℝ) • sdpAdjointOp A y₁‖ = 1 := by
    rw [hden_vec, norm_neg, he00_norm]
  have hnum_norm : ‖X₁‖ = 2 := by
    rw [hX₁, norm_smul, Real.norm_of_nonneg (by norm_num), he00_norm, mul_one]
  have hθ₁ : θ₁ = 2 := by
    dsimp only [θ₁]
    rw [tuningFreeTheta_def, tuningFreeRatio_def, hnum_norm, hden_norm,
      tuningFreeThetaMin_def, tuningFreeThetaMax_def]
    norm_num
  have hα₁_lt : α₁ < θ₁ := by
    dsimp only [α₁]
    rw [hθ₁, tuningFreeFactor_def]
    have hω : omegaSeq 1 < 1 := by
      rw [omegaSeq_def]
      exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    nlinarith [omegaSeq_pos 1]
  have hα₁_pos : 0 < α₁ := by
    dsimp only [α₁]
    rw [hθ₁, tuningFreeFactor_def]
    nlinarith [omegaSeq_pos 1]
  have hβ₁_pos : 0 < β₁ := by
    dsimp only [β₁]
    exact inv_pos.mpr (mul_pos zero_lt_one hα₁_pos)
  have hβ_eq : β₁ = 1⁻¹ / α₁ := by
    dsimp only [β₁]
    ring
  refine ⟨hkkt, by rw [hden_norm]; norm_num, ?_⟩
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
  dsimp only [y₂_literal, y₂_drs] at h0
  rw [pdhgDrsOrderStep_def] at h0
  dsimp only at h0
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sdpForwardOp_apply,
    hX₁, hproj, A, b, X₀, Matrix.cons_val_zero, map_add, map_smul, map_sub,
    Matrix.SymmFrobenius.inner_symmSingle_self_left,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left, div_one] at h0
  rw [hβ_eq, hθ₁] at h0
  have hmul : α₁ * (1⁻¹ / α₁) = 1 := by
    field_simp [hα₁_pos.ne']
  nlinarith [hα₁_lt, hmul]

end TuningFreeErrata

end Papers.arxiv_2402_00311
