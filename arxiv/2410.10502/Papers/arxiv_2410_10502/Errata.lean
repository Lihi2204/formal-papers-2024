module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Equivalence
public import Papers.arxiv_2410_10502.Equilibration
public import Papers.arxiv_2410_10502.InterventionalStability
public import Papers.arxiv_2410_10502.Forecasting

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies (`arXiv:2410.10502v1`)

Formalizes concrete, non-degenerate counterexamples satisfying every standing hypothesis of
`arXiv:2410.10502v1`, paired with the sharp repaired statements proved in the main development:

1. **Lag-matrix graph index orientation (`Sections/02-preliminaries.tex`, line 167)**:
   `erratumIndexVAR` shows that the SDE Jacobian criterion yields edge `0 → 1` whenever
   `A_k[1, 0] ≠ 0` (`V.lag k 1 0 ≠ 0`), rather than `A_k[0, 1] ≠ 0`.
2. **VAR-to-SCM causal graph inclusion under lag cancellation (`Sections/04-interventions.tex`,
   line 27, `\label{thm:var_to_scm}` Item 1)**:
   `erratumCancelVAR` is a stable `VAR(2)` model whose induced SCM graph strictly misses the edge
   `0 → 1` present in `erratumCancelVAR.causalGraph` due to `A_1 + A_2 = 0`.
3. **Scalar linear RDE convergence condition (`appendices/A-difference-equations.tex`, line 78)**:
   `erratumNegCoeffRDE` (`a = -2 < 1`) satisfies `∀ ω, a ω < 1` yet diverges almost surely under
   `Measure.dirac ()`, showing that `|a ω| < 1` is required.
4. **Forcing stability for lower-triangular `VAR(p)` with self-loops
   (`appendices/B-svar-properties.tex`, line 212)**:
   `erratumCubicVAR` is a stable `VAR(3)` model on `Fin 1` (`det A(z) = (1 - 9/10 z)^3`) that
   loses stability under forcing `F = 1 / 8`, pinpointing `p ≤ 2` as the sharp threshold.
5. **Forecast error covariance summand definiteness (`appendices/C-counterfactuals.tex`, line 27)**:
   `erratumForecastSummand_not_posDef` shows that for `janzingVAR` with positive-definite noise
   covariance `1`, the summand `Φ₁ * 1 * Φ₁ᵀ` is singular (not `PosDef`) and `Φ_i * 1 * Φ_iᵀ = 0`
   for all `i ≥ 2`, showing that positive semidefiniteness (`PosSemidef`) is required.

## Source correspondence

- `Sections/02-preliminaries.tex`: line 167.
- `Sections/04-interventions.tex`: Theorem `\label{thm:var_to_scm}`
  item 1 (line 27).
- `appendices/A-difference-equations.tex`: Example 2 (line 78).
- `appendices/B-svar-properties.tex`: Section B.2 (line 212).
- `appendices/C-counterfactuals.tex`: Section C.1 (line 27).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_10502

/-! ### 1. Graph Index Orientation (`02-preliminaries.tex`, line 167) -/

section IndexOrientationErratum

/-- Stable 2-variable `VAR(1)` model `X_t^{(0)} = u_t^{(0)}`,
`X_t^{(1)} = X_{t-1}^{(0)} + u_t^{(1)}` witnessing the transposed lag-matrix index convention in
`02-preliminaries.tex` (line 167). -/
def erratumIndexVAR : VectorAR (Fin 2) 1 where
  intercept := 0
  lag _ := !![0, 0; 1, 0]

/-- `erratumIndexVAR` is stable and induces the edge `0 → 1` under the SDE dependency graph,
even though `lag 0 0 1 = 0` (`A_1[0, 1] = 0`) and `lag 0 1 0 = 1 ≠ 0`. -/
theorem erratumIndexVAR_counterexample :
    erratumIndexVAR.IsStable ∧
      erratumIndexVAR.toFinSDE.causalGraph.Adj 0 1 ∧
      ¬ (∃ k : Fin 1, erratumIndexVAR.lag k 0 1 ≠ 0) ∧
      ¬ erratumIndexVAR.toFinSDE.causalGraph.Adj 1 0 ∧
      (∃ k : Fin 1, erratumIndexVAR.lag k 1 0 ≠ 0) := by
  have hstrict : ∀ k : Fin 1, ∀ i j : Fin 2, i ≤ j → erratumIndexVAR.lag k i j = 0 := by
    intro _ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [erratumIndexVAR]
  refine ⟨erratumIndexVAR.isStable_of_strictLowerTriangular hstrict, ?_, ?_, ?_, ?_⟩
  · rw [erratumIndexVAR.toFinSDE_causalGraph_eq, VectorAR.causalGraph_adj]
    exact ⟨0, by simp [erratumIndexVAR]⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    simp [erratumIndexVAR] at hk
  · rw [erratumIndexVAR.toFinSDE_causalGraph_eq, VectorAR.causalGraph_adj]
    rintro ⟨k, hk⟩
    fin_cases k
    simp [erratumIndexVAR] at hk
  · exact ⟨0, by simp [erratumIndexVAR]⟩

end IndexOrientationErratum

/-! ### 2. VAR-to-SCM Graph Cancellation (`04-interventions.tex`, line 27) -/

section GraphCancellationErratum

/-- Stable `VAR(2)` model on `Fin 2` with `A_1 = !![0, 0; 1, 0]` and `A_2 = !![0, 0; -1, 0]`, so
`A_1 + A_2 = 0`. -/
def erratumCancelVAR : VectorAR (Fin 2) 2 where
  intercept := 0
  lag k := if k = 0 then !![0, 0; 1, 0] else !![0, 0; -1, 0]

/-- `erratumCancelVAR` is stable yet `G_{varSCM} ≠ G_V`: `0 → 1` is an edge of
`erratumCancelVAR.causalGraph` but is absent from `erratumCancelVAR.varSCM.causalGraph`. -/
theorem erratumCancelVAR_counterexample :
    erratumCancelVAR.IsStable ∧
      erratumCancelVAR.causalGraph.Adj 0 1 ∧
      ¬ erratumCancelVAR.varSCM.toCausalEquations.causalGraph.Adj 0 1 ∧
      erratumCancelVAR.varSCM.toCausalEquations.causalGraph ≠ erratumCancelVAR.causalGraph := by
  have hstrict : ∀ k : Fin 2, ∀ i j : Fin 2, i ≤ j → erratumCancelVAR.lag k i j = 0 := by
    intro k i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [erratumCancelVAR]
  have hVadj : erratumCancelVAR.causalGraph.Adj 0 1 :=
    ⟨0, by simp [erratumCancelVAR]⟩
  have hSCMnot : ¬ erratumCancelVAR.varSCM.toCausalEquations.causalGraph.Adj 0 1 := by
    rw [LinearSCM.causalGraph_adj_iff, VectorAR.varSCM_coef, VectorAR.lagSum_apply,
      Fin.sum_univ_two]
    simp [erratumCancelVAR]
  refine ⟨erratumCancelVAR.isStable_of_strictLowerTriangular hstrict, hVadj, hSCMnot, fun heq ↦ ?_⟩
  exact hSCMnot (heq ▸ hVadj)

end GraphCancellationErratum

/-! ### 3. Scalar Linear RDE Coefficient Bound (`A-difference-equations.tex`, line 78) -/

section ScalarLinearRDEErratum

/-- Alternating geometric sequence `X_t = (-2) ^ t` solving `X_{t+1} = -2 X_t` with `X_0 = 1`. -/
def erratumNegCoeffRDE : ℕ → Unit → ℝ :=
  scalarLinearRDE (fun _ ↦ (-2 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 1)

lemma erratumNegCoeffRDE_eq (t : ℕ) (ω : Unit) :
    erratumNegCoeffRDE t ω = (-2 : ℝ) ^ t := by
  simp [erratumNegCoeffRDE, scalarLinearRDE_eq]

/-- For `a(ω) = -2 < 1`, `erratumNegCoeffRDE` violates the conclusion of Example 2
(`appendices/A-difference-equations.tex`, line 78): it has no almost-sure limit under
`Measure.dirac ()`. -/
theorem erratumNegCoeffRDE_diverges :
    (∀ _ω : Unit, (-2 : ℝ) < 1) ∧
      ¬ ∃ L : Unit → ℝ, ∀ᵐ ω ∂Measure.dirac (),
        Tendsto (fun t ↦ erratumNegCoeffRDE t ω) atTop (𝓝 (L ω)) := by
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  rintro ⟨L, hL⟩
  have hlim : Tendsto (fun t ↦ erratumNegCoeffRDE t ()) atTop (𝓝 (L ())) := by
    by_contra hne
    have hnull : ({()} : Set Unit) ≤
        {ω | ¬ Tendsto (fun t ↦ erratumNegCoeffRDE t ω) atTop (𝓝 (L ω))} := fun _ _ ↦ hne
    have h0 : Measure.dirac () ({()} : Set Unit) = 0 := measure_mono_null hnull hL
    simp at h0
  have hnorm_lim : Tendsto (fun t ↦ ‖(-2 : ℝ) ^ t‖) atTop (𝓝 ‖L ()‖) := by
    simpa only [erratumNegCoeffRDE_eq] using hlim.norm
  have h2pow : ∀ t : ℕ, ‖(-2 : ℝ) ^ t‖ = (2 : ℝ) ^ t := fun t ↦ by
    rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (by norm_num)]
  simp_rw [h2pow] at hnorm_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hnorm_lim) 1 (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (‖L ()‖ + 1)
  let t : ℕ := max N (M + 1)
  have hlt1 : |(2 : ℝ) ^ t - ‖L ()‖| < 1 := by
    simpa [Real.dist_eq] using hN t (le_max_left N (M + 1))
  have ht_ge : (t : ℝ) ≥ (M : ℝ) + 1 := by exact_mod_cast le_max_right N (M + 1)
  have hpow_ge : (2 : ℝ) ^ t ≥ (t : ℝ) + 1 := by
    have h1 : (1 + (1 : ℝ)) ^ t ≥ 1 + (t : ℝ) * 1 := one_add_mul_le_pow (by norm_num) t
    have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
    rw [h2, mul_one] at h1
    linarith
  linarith [(abs_lt.1 hlt1).2]

end ScalarLinearRDEErratum

/-! ### 4. Lower-Triangular Forcing Stability (`B-svar-properties.tex`, line 212) -/

section CubicForcingErratum

/-- Lower-triangular (1-dimensional) stable `VAR(3)` model with characteristic polynomial
`det A(z) = (1 - 9/10 z)^3 = 1 - 27/10 z + 243/100 z^2 - 729/1000 z^3`. -/
def erratumCubicVAR : VectorAR (Fin 1) 3 where
  intercept := 0
  lag k := match k with
    | ⟨0, _⟩ => !![(27 / 10 : ℝ)]
    | ⟨1, _⟩ => !![-(243 / 100 : ℝ)]
    | ⟨2, _⟩ => !![(729 / 1000 : ℝ)]

/-- Forcing intervention with intensity `F = 1 / 8` and target `0` on `erratumCubicVAR`. -/
def erratumCubicForcing : ForcingIntervention (Fin 1) where
  startTime := 0
  force := WithLp.toLp 2 (fun _ ↦ (1 / 8 : ℝ))
  target := 0
  force_nonneg _ := by norm_num

private lemma erratumCubicVAR_evalLagMatrix (z : ℂ) :
    (erratumCubicVAR.evalLagMatrix z).det = (1 - (9 / 10 : ℂ) * z) ^ 3 := by
  rw [Matrix.det_unique]
  simp only [Fin.default_eq_zero, VectorAR.evalLagMatrix_apply, ↓reduceIte, Fin.sum_univ_three,
    Fin.val_zero, zero_add, pow_one, Fin.val_one, Nat.reduceAdd, Fin.val_two, erratumCubicVAR,
    Matrix.of_apply, Matrix.cons_val_zero]
  push_cast
  ring

/-- `erratumCubicVAR` is stable and lower-triangular, yet `erratumCubicForcing.toIntervenedVAR`
has the root `z₀ = 5 / 6 + (5 √3 / 18) i` inside the open unit disk (`‖z₀‖² = 25 / 27 < 1`),
refuting forcing stability preservation for `p = 3` (`B-svar-properties.tex`, line 212). -/
theorem erratumCubicVAR_counterexample :
    (∀ k : Fin 3, ∀ i j : Fin 1, i < j → erratumCubicVAR.lag k i j = 0) ∧
      erratumCubicVAR.IsStable ∧
      ¬ (erratumCubicForcing.toIntervenedVAR erratumCubicVAR).IsStable := by
  have hlow : ∀ k : Fin 3, ∀ i j : Fin 1, i < j → erratumCubicVAR.lag k i j = 0 := by
    intro _ i j hij; fin_cases i; fin_cases j; exact absurd hij (lt_irrefl 0)
  have hstab : erratumCubicVAR.IsStable := by
    intro z hz
    rw [erratumCubicVAR_evalLagMatrix]
    refine pow_ne_zero 3 fun h0 ↦ ?_
    have hmul : (9 / 10 : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
    have hn := congrArg norm hmul
    rw [norm_mul, norm_one, show (9 / 10 : ℂ) = ((9 / 10 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hn
    linarith [mul_le_of_le_one_right (show (0 : ℝ) ≤ 9 / 10 by norm_num) hz]
  refine ⟨hlow, hstab, fun hI ↦ ?_⟩
  let z₀ : ℂ := ⟨5 / 6, 5 * Real.sqrt 3 / 18⟩
  have hz₀_sq : Complex.normSq z₀ = 25 / 27 := by
    rw [Complex.normSq_apply]
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    dsimp [z₀]
    calc (5 / 6) * (5 / 6) + (5 * Real.sqrt 3 / 18) * (5 * Real.sqrt 3 / 18)
        = 25 / 36 + 25 / 324 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 25 / 36 + 25 / 324 * 3 := by rw [hs]
      _ = 25 / 27 := by norm_num
  have hz₀_le : ‖z₀‖ ≤ 1 := by
    rw [Complex.norm_def, hz₀_sq]
    exact (Real.sqrt_le_one).2 (by norm_num)
  have hne := hI z₀ hz₀_le
  have hlagI (k : Fin 3) :
      (erratumCubicForcing.toIntervenedVAR erratumCubicVAR).lag k 0 0 =
        (8 / 9 : ℝ) * erratumCubicVAR.lag k 0 0 := by
    have hlag : (erratumCubicForcing.toIntervenedVAR erratumCubicVAR).lag k =
        erratumCubicForcing.diagScale⁻¹ * erratumCubicVAR.lag k := rfl
    rw [hlag, erratumCubicForcing.diagScale_inv_eq, Matrix.diagonal_mul]
    norm_num [erratumCubicForcing]
  have hdetI : ((erratumCubicForcing.toIntervenedVAR erratumCubicVAR).evalLagMatrix z₀).det =
      (8 / 9 : ℂ) * ((1 - (9 / 10 : ℂ) * z₀) ^ 3 + (1 / 8 : ℂ)) := by
    rw [Matrix.det_unique]
    simp only [Fin.default_eq_zero, VectorAR.evalLagMatrix_apply, ↓reduceIte, Fin.sum_univ_three,
      Fin.val_zero, zero_add, pow_one, Fin.val_one, Nat.reduceAdd, Fin.val_two, hlagI]
    simp only [erratumCubicVAR, Matrix.of_apply, Matrix.cons_val_zero]
    push_cast
    ring
  have hroot : (1 - (9 / 10 : ℂ) * z₀) ^ 3 + (1 / 8 : ℂ) = 0 := by
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
      rw [pow_succ, hs]
    have hi3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]; ring
    have hw : 1 - (9 / 10 : ℂ) * z₀ = (1 / 4 : ℂ) - ((Real.sqrt 3 : ℂ) / 4) * Complex.I := by
      apply Complex.ext <;> simp [z₀] <;> ring
    rw [hw]
    ring_nf
    simp only [hs, hs3, Complex.I_sq, hi3]
    ring
  exact hne (by rw [hdetI, hroot, mul_zero])

end CubicForcingErratum

/-! ### 5. Forecast Error Covariance Summand Definiteness (`C-counterfactuals.tex`, line 27) -/

section ForecastCovariancePosDefErratum

/-- For the stable `janzingVAR` model with positive-definite unit innovation covariance `1`,
the lag-1 forecast error covariance summand `Φ₁ * 1 * Φ₁ᵀ = !![0, 0; 0, 1 / 4]` is singular
(not positive definite), and all summands for `i ≥ 2` vanish identically, showing that
`C-counterfactuals.tex` (line 27) requires positive semidefiniteness (`PosSemidef`) rather than
positive definiteness (`PosDef`). -/
theorem erratumForecastSummand_not_posDef :
    janzingVAR.IsStable ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      ¬ (janzingVAR.irf 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (janzingVAR.irf 1)ᵀ).PosDef ∧
      ∀ i : ℕ, 2 ≤ i →
        janzingVAR.irf i * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (janzingVAR.irf i)ᵀ = 0 ∧
        ¬ (janzingVAR.irf i * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (janzingVAR.irf i)ᵀ).PosDef := by
  have hstrict : ∀ k : Fin 1, ∀ i j : Fin 2, i ≤ j → janzingVAR.lag k i j = 0 := by
    intro _ i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have h1pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    simpa using Matrix.PosDef.natCast (n := Fin 2) (R := ℝ) 1 one_ne_zero
  have hirf1 : janzingVAR.irf 1 = !![0, 0; (1 / 2 : ℝ), 0] := by
    rw [VectorAR.irf_succ]; simp
  have hv0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h; simpa using congrArg (fun v : Fin 2 → ℝ ↦ v 0) h
  have hnot1 :
      ¬ (janzingVAR.irf 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (janzingVAR.irf 1)ᵀ).PosDef := by
    intro hpd
    have hpos := hpd.re_dotProduct_pos hv0
    rw [hirf1] at hpos
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hpos
  refine ⟨janzingVAR_isStable, h1pd, hnot1, fun i hi ↦ ?_⟩
  have hirfi : janzingVAR.irf i = 0 :=
    janzingVAR.irf_eq_zero_of_strictLowerTriangular hstrict (by simpa using by omega)
  have h0 : janzingVAR.irf i * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (janzingVAR.irf i)ᵀ = 0 := by
    simp [hirfi]
  refine ⟨h0, fun hpd ↦ ?_⟩
  have hpos := hpd.re_dotProduct_pos hv0
  rw [h0] at hpos
  simp at hpos

end ForecastCovariancePosDefErratum

end Papers.arxiv_2410_10502
