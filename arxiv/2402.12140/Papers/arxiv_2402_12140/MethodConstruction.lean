module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Gregor J. Gassner, Manuel
   Torrilhon, "Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
   Differential Equations", arXiv:2402.12140 (v1), https://arxiv.org/abs/2402.12140, DOI:
   https://doi.org/10.1007/s10915-024-02478-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12140.OrderTwoConvergence

/-!
# Many-Stage Factorized Runge–Kutta Construction and Internal Stability

Formalization of Section 9 (`\label{sec:Construction}` and `\label{subsec:InternalStabiliy}`) of
*Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial Differential Equations*
(`arXiv:2402.12140v1`, `manuscript.tex`).

## Main declarations

- `Papers.«arxiv-2402.12140».ModifiedShuOsherTableau`: `step_complexMul_eq_stabilityFunction`,
  `internalStabilityVec_zero_eq_stabilityFunction`, `internalAmpSum`, `internalAmpSum_def`,
  `one_le_internalAmpSum`, `internalAmpSum_nonneg`, `continuous_internalAmpSum`,
  `norm_perturbedStep_sub_step_le_internalAmpSum`, `maxInternalAmpFactor`,
  `maxInternalAmpFactor_def`, `bddAbove_image_internalAmpSum`, `le_maxInternalAmpFactor_of_mem`,
  `exists_maxInternalAmpFactor_eq`, `exists_maxInternalAmpFactor_eq_of_hasExpAccuracyOrder_zero`.
- `Papers.«arxiv-2402.12140».NumericalAnalysis`:
  - Low-storage two-stage submethods: `twoStageBetaNorm1`, `twoStageBetaNorm1_def`,
    `twoStageBetaNorm1_nonneg`, `twoStageBetaNorm1_eq_zero_iff`,
    `SatisfiesTwoStageOrderConstraints`, `satisfiesTwoStageOrderConstraints_def`,
    `satisfiesTwoStageOrderConstraints_iff`, `satisfiesTwoStageOrderConstraints_zero_junk`,
    `realStage_linear_multiplier`, `twoStage_linear_multiplier`.
  - Canonical factorized modified Shu–Osher realization: `pseudoExtremaFromLists`,
    `pseudoExtremaFromLists_def`, `pseudoExtremaFromLists_nil`, `map_star_pseudoExtremaFromLists`,
    `card_pseudoExtremaFromLists`, `mem_pseudoExtremaFromLists_ne_zero`,
    `canonicalTwoStageParams`, `canonicalTwoStageParams_def`,
    `satisfiesTwoStageOrderConstraints_canonicalTwoStageParams`, `factorizedModifiedTableauOf`,
    `factorizedModifiedTableau`, `factorizedModifiedTableau_def`,
    `factorizedModifiedTableauOf_isExplicit`, `factorizedModifiedTableau_isExplicit`,
    `factorizedModifiedTableauOf_hasRowSumOne`, `factorizedModifiedTableau_hasRowSumOne`,
    `factorizedModifiedTableauOf_not_hasSSPCoeff`, `factorizedModifiedTableau_not_hasSSPCoeff`,
    `factorizedModifiedTableauOf_stabilityFunction`, `factorizedModifiedTableau_stabilityFunction`,
    `factorizedModifiedTableauOf_stabilityPoly`, `factorizedModifiedTableau_stabilityPoly`,
    `factorizedModifiedTableauOf_isOrderTwo`, `factorizedModifiedTableau_isOrderTwo`.
  - Errata & Witnesses: `erratum_outBeta_z_vs_one`,
    `erratum_intermediateTwoSubstage_missing_dt`, `witnessFiveTwo_factorizedMethod`,
    `witnessFourTwo_mixedNegativeBetaMethod`.

## Source correspondence & errata

- `\label{sec:Construction}` (`\label{eq:FactorizedRKMConstruction}`,
  `\label{eq:ModifiedShuOsherForm}`, `\label{eq:ShuOsherUpdateEq}`, `\label{eq:alpha_beta_Splus}`,
  `\label{eq:IntermediateTwoSubstage}`, `\label{eq:ConstraintsOrder}`, `\label{eq:Accbeta}`),
  `\label{subsec:InternalStabiliy}` (`\label{eq:ShuOsherFormPerturbed}`,
  `\label{eq:RoundOffErrorIneq}`, `\label{eq:MaxAmpFactorAlternative}`), and Sec. 9.2–9.4.
- Errata in `manuscript.tex`:
  1. `\label{eq:alpha_beta_Splus}` (line 1192): writes `\boldsymbol{\beta}_{S+1} = (0 \dots 0\, z)`
     instead of `(0 \dots 0\, 1)` (cf. line 1338); placing `z` in `\beta_{S+1}` yields
     `1 + z^2 \widetilde{P}_{S-1}(z)`, failing order-1 Taylor accuracy at `z = 0`
     (`erratum_outBeta_z_vs_one`).
  2. `\label{eq:IntermediateTwoSubstage}` (lines 1203–1204): line 1203 omits `\Delta t` before
     `\beta_{k,k-1}^{(j)} F(Y_{k-1})` (`erratum_intermediateTwoSubstage_missing_dt`), and line
     1204 writes `F(U_{k-1})` instead of `F(Y_{k-1})`.
  3. `\label{eq:ShuOsherFormPerturbed}` (line 1238) and `\label{eq:RoundOffErrorIneq}` (line 1246):
     line 1238 writes `\alpha_{j,l}` instead of `\alpha_{k,l}`, and line 1246 writes
     `\|Q_j(z)\| \|e_k\|` instead of `|Q_k(z)| \|e_k\|`.
-/

@[expose] public section

namespace Papers.arxiv_2402_12140

open scoped Matrix Topology
open Papers.arxiv_2402_12140.Polynomial Papers.arxiv_2402_12140.ButcherTableau

/-! ### Internal Stability Amplification Sum and Maximum Amplification Factor -/

namespace ModifiedShuOsherTableau

section InternalAmpSum

variable {s : ℕ}

/-- Linear complex step evaluation `M.step (fun y : ℂ ↦ z * y) 1 1` equals
`M.toButcherTableau.stabilityFunction z` for every explicit, row-sum-one `M`. -/
theorem step_complexMul_eq_stabilityFunction {M : ModifiedShuOsherTableau s}
    (hM : M.IsExplicit) (hRow : M.HasRowSumOne) (z : ℂ) :
    M.step (fun y : ℂ ↦ z * y) 1 1 = M.toButcherTableau.stabilityFunction z := by
  let Y : Fin s → ℂ := M.stages (fun y : ℂ ↦ z * y) 1 1
  let P : Matrix (Fin s) (Fin s) ℂ :=
    1 - M.alpha.map Complex.ofReal - z • M.beta.map Complex.ofReal
  have hPY : P *ᵥ Y = fun i ↦ (M.v i : ℂ) := by
    ext i
    have hYi := M.stages_apply (fun y : ℂ ↦ z * y) 1 1 i
    have hsum_eq : (∑ j : Fin s, if j.1 < i.1 then
        M.alpha i j • Y j + (1 * M.beta i j) • (z * Y j) else 0) =
        (∑ j : Fin s, (M.alpha i j : ℂ) * Y j) + ∑ j : Fin s, z * (M.beta i j : ℂ) * Y j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < i.1
      · rw [ite_eq_left hj]; simp only [Complex.real_smul, one_mul]; ring
      · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
        rw [ite_eq_right hj, hM.1 i j hij, hM.2 i j hij]; simp
    simp only [Matrix.mulVec, dotProduct, P, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change Y i = M.v i • (1 : ℂ) + _ at hYi; rw [hYi, hsum_eq, Complex.real_smul, mul_one]; ring
  have hY_eq : Y = M.internalStabilityMatrix z *ᵥ fun i ↦ (M.v i : ℂ) := by
    calc Y = (M.internalStabilityMatrix z * P) *ᵥ Y := by
          rw [M.internalStabilityMatrix_mul hM z, Matrix.one_mulVec]
      _ = M.internalStabilityMatrix z *ᵥ (P *ᵥ Y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M.internalStabilityMatrix z *ᵥ fun i ↦ (M.v i : ℂ) := by rw [hPY]
  have hstep_eq : M.step (fun y : ℂ ↦ z * y) 1 1 =
      (M.outV : ℂ) + ∑ j : Fin s, ((M.outAlpha j : ℂ) + z * (M.outBeta j : ℂ)) * Y j := by
    rw [M.step_apply]; simp only [Complex.real_smul, mul_one, one_mul]
    exact congrArg ((M.outV : ℂ) + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hdot : (∑ j : Fin s, ((M.outAlpha j : ℂ) + z * (M.outBeta j : ℂ)) *
        (M.internalStabilityMatrix z *ᵥ fun i ↦ (M.v i : ℂ)) j) =
      M.internalStabilityVec z ⬝ᵥ fun i ↦ (M.v i : ℂ) := by
    rw [M.internalStabilityVec_def, ← M.internalStabilityMatrix_def, ← Matrix.dotProduct_mulVec]
    rfl
  rw [hstep_eq, hY_eq, hdot, add_comm,
    M.internalStabilityVec_dotProduct_v_add_outV_eq_stabilityFunction hM hRow z]

/-- Whenever `M.IsExplicit`, `M.HasRowSumOne`, `M.v = Pi.single 0 1`, and `M.outV = 0` (`s ≥ 1`),
the zero-th internal stability function equals `M.toButcherTableau.stabilityFunction z`. -/
theorem internalStabilityVec_zero_eq_stabilityFunction [NeZero s]
    {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit) (hRow : M.HasRowSumOne)
    (hv : M.v = Pi.single 0 1) (houtV : M.outV = 0) (z : ℂ) :
    M.internalStabilityVec z 0 = M.toButcherTableau.stabilityFunction z := by
  have hdot := M.internalStabilityVec_dotProduct_v_add_outV_eq_stabilityFunction hM hRow z
  have hv_c : (fun i : Fin s ↦ (M.v i : ℂ)) = Pi.single 0 1 := by
    ext i; rw [hv]; by_cases hi : i = 0 <;> simp [hi]
  rw [hv_c, houtV, Complex.ofReal_zero, add_zero, dotProduct_single, mul_one] at hdot; exact hdot

/-- Internal stability amplification sum `1 + ∑_{j > 0} |p_j(z)|` (`\widetilde{\mathcal{M}}`,
`\label{eq:RoundOffErrorIneq}`). -/
noncomputable def internalAmpSum (M : ModifiedShuOsherTableau s) (z : ℂ) : ℝ :=
  1 + ∑ j : Fin s, if 0 < j.1 then ‖M.internalStabilityVec z j‖ else 0

/-- Definitional unfolding of `ModifiedShuOsherTableau.internalAmpSum`. -/
lemma internalAmpSum_def (M : ModifiedShuOsherTableau s) (z : ℂ) :
    internalAmpSum M z = 1 + ∑ j : Fin s, if 0 < j.1 then ‖M.internalStabilityVec z j‖ else 0 :=
  rfl

/-- Lower bound `1 ≤ M.internalAmpSum z`. -/
theorem one_le_internalAmpSum (M : ModifiedShuOsherTableau s) (z : ℂ) : 1 ≤ internalAmpSum M z := by
  rw [internalAmpSum_def]
  have hsum : 0 ≤ ∑ j : Fin s, if 0 < j.1 then ‖M.internalStabilityVec z j‖ else 0 :=
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp [norm_nonneg]
  linarith

/-- Non-negativity `0 ≤ M.internalAmpSum z`. -/
theorem internalAmpSum_nonneg (M : ModifiedShuOsherTableau s) (z : ℂ) :
    0 ≤ internalAmpSum M z :=
  zero_le_one.trans (one_le_internalAmpSum M z)

private lemma continuous_matrix_add_smul_pow_apply (A B : Matrix (Fin s) (Fin s) ℂ) :
    ∀ k : ℕ, ∀ i j : Fin s, Continuous fun z : ℂ ↦ ((A + z • B) ^ k) i j
  | 0, i, j => by simpa using continuous_const
  | k + 1, i, j => by
    simp only [pow_succ, Matrix.mul_apply]
    exact continuous_finsetSum _ fun m _ ↦ (continuous_matrix_add_smul_pow_apply A B k i m).mul
      (continuous_const.add (continuous_id.mul continuous_const))

/-- Continuity of `M.internalAmpSum` on `ℂ` for every explicit modified Shu–Osher tableau `M`. -/
theorem continuous_internalAmpSum {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit) :
    Continuous (internalAmpSum M) := by
  have hmat_cont : ∀ i j : Fin s, Continuous fun z : ℂ ↦ M.internalStabilityMatrix z i j := by
    intro i j; simp_rw [M.internalStabilityMatrix_eq_sum_pow hM, Matrix.sum_apply]
    exact continuous_finsetSum _ fun k _ ↦ continuous_matrix_add_smul_pow_apply _ _ k i j
  have hvec_cont : ∀ j : Fin s, Continuous fun z : ℂ ↦ M.internalStabilityVec z j := fun j ↦ by
    simp_rw [M.internalStabilityVec_apply]
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_const.add (continuous_id.mul continuous_const)).mul (hmat_cont i j)
  rw [show internalAmpSum M = fun z ↦ 1 + ∑ j : Fin s,
      if 0 < j.1 then ‖M.internalStabilityVec z j‖ else 0 from funext (internalAmpSum_def M)]
  refine continuous_const.add (continuous_finsetSum _ fun j _ ↦ ?_)
  by_cases hj : 0 < j.1
  · simp only [hj, ↓reduceIte]; exact (hvec_cont j).norm
  · simp only [hj, ↓reduceIte]; exact continuous_const

/-- **Uniform Internal Round-Off Error Bound** (`\label{eq:RoundOffErrorIneq}`):
when `e 0 = 0`, `∀ j, ‖e j‖ ≤ ε`, and `‖eOut‖ ≤ ε`,
`‖M.perturbedStep (fun y ↦ μ • y) h u e eOut - M.step (fun y ↦ μ • y) h u‖` is bounded by
`ε * M.internalAmpSum (h * μ)`. -/
theorem norm_perturbedStep_sub_step_le_internalAmpSum [NeZero s] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    (μ : ℂ) (h : ℝ) (u : E) {e : Fin s → E} {eOut : E} {ε : ℝ}
    (he0 : e 0 = 0) (he : ∀ j : Fin s, ‖e j‖ ≤ ε) (heOut : ‖eOut‖ ≤ ε) :
    ‖M.perturbedStep (fun y ↦ μ • y) h u e eOut - M.step (fun y ↦ μ • y) h u‖ ≤
      ε * internalAmpSum M (h * μ) := by
  have hbase := M.norm_perturbedStep_sub_step_le hM μ h u e eOut
  have hsum : (∑ j : Fin s, ‖M.internalStabilityVec (h * μ) j‖ * ‖e j‖) ≤
      ε * ∑ j : Fin s, if 0 < j.1 then ‖M.internalStabilityVec (h * μ) j‖ else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · have hj : j = 0 := Fin.ext hj0; simp [hj, he0]
    · rw [ite_eq_left hj_pos, mul_comm ε]; exact mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)
  rw [internalAmpSum_def, mul_add, mul_one]; linarith

/-- Maximum internal amplification factor `sup_{z ∈ S(P)} internalAmpSum M z` over the stability
region `stabilityRegionPoly P` (`\label{eq:MaxAmpFactorAlternative}`). -/
noncomputable def maxInternalAmpFactor (M : ModifiedShuOsherTableau s) (P : Polynomial ℝ) : ℝ :=
  sSup (internalAmpSum M '' NumericalAnalysis.stabilityRegionPoly P)

/-- Definitional unfolding of `ModifiedShuOsherTableau.maxInternalAmpFactor`. -/
lemma maxInternalAmpFactor_def (M : ModifiedShuOsherTableau s) (P : Polynomial ℝ) :
    maxInternalAmpFactor M P = sSup (internalAmpSum M '' NumericalAnalysis.stabilityRegionPoly P) :=
  rfl

private lemma isCompact_stabilityRegionPoly {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree) :
    IsCompact (NumericalAnalysis.stabilityRegionPoly P) := by
  have hcont : Continuous fun z : ℂ ↦ ‖(P.map Complex.ofRealHom).eval z‖ := by
    simp_rw [Polynomial.eval_eq_sum_range]
    exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow j)).norm
  have hset : NumericalAnalysis.stabilityRegionPoly P =
      (fun z : ℂ ↦ ‖(P.map Complex.ofRealHom).eval z‖) ⁻¹' Set.Iic 1 := by
    ext z; rw [NumericalAnalysis.mem_stabilityRegionPoly_iff, Set.mem_preimage, Set.mem_Iic]
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hset ▸ isClosed_Iic.preimage hcont, NumericalAnalysis.isBounded_stabilityRegionPoly hdeg⟩

/-- Boundedness of `M.internalAmpSum '' stabilityRegionPoly P` when `M.IsExplicit` and
`1 ≤ P.natDegree`. -/
theorem bddAbove_image_internalAmpSum {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree) :
    BddAbove (internalAmpSum M '' NumericalAnalysis.stabilityRegionPoly P) :=
  ((isCompact_stabilityRegionPoly hdeg).image (continuous_internalAmpSum hM)).bddAbove

/-- Any `z ∈ stabilityRegionPoly P` bounds `M.maxInternalAmpFactor P` from below. -/
theorem le_maxInternalAmpFactor_of_mem {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree) {z : ℂ}
    (hz : z ∈ NumericalAnalysis.stabilityRegionPoly P) :
    internalAmpSum M z ≤ maxInternalAmpFactor M P := by
  rw [maxInternalAmpFactor_def]
  exact le_csSup (bddAbove_image_internalAmpSum hM hdeg) ⟨z, hz, rfl⟩

/-- Attainment of `M.maxInternalAmpFactor P` at some `z ∈ stabilityRegionPoly P` whenever
`M.IsExplicit`, `1 ≤ P.natDegree`, and `(stabilityRegionPoly P).Nonempty`. -/
theorem exists_maxInternalAmpFactor_eq {M : ModifiedShuOsherTableau s} (hM : M.IsExplicit)
    {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree)
    (hne : (NumericalAnalysis.stabilityRegionPoly P).Nonempty) :
    ∃ z ∈ NumericalAnalysis.stabilityRegionPoly P,
      maxInternalAmpFactor M P = internalAmpSum M z := by
  obtain ⟨z, hz_mem, hz_max⟩ := (isCompact_stabilityRegionPoly hdeg).exists_isMaxOn hne
    (continuous_internalAmpSum hM).continuousOn
  refine ⟨z, hz_mem, le_antisymm ?_ (le_maxInternalAmpFactor_of_mem hM hdeg hz_mem)⟩
  rw [maxInternalAmpFactor_def]
  exact csSup_le (hne.image (internalAmpSum M)) fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ hz_max hw

/-- Corollary: `P.HasExpAccuracyOrder 0` guarantees `0 ∈ stabilityRegionPoly P` and hence
attainment of `M.maxInternalAmpFactor P`. -/
theorem exists_maxInternalAmpFactor_eq_of_hasExpAccuracyOrder_zero {M : ModifiedShuOsherTableau s}
    (hM : M.IsExplicit) {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree)
    (h0 : HasExpAccuracyOrder P 0) :
    ∃ z ∈ NumericalAnalysis.stabilityRegionPoly P,
      maxInternalAmpFactor M P = internalAmpSum M z := by
  have hz0 : (0 : ℂ) ∈ NumericalAnalysis.stabilityRegionPoly P := by
    rw [NumericalAnalysis.mem_stabilityRegionPoly_iff, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map, h0.coeff_eq le_rfl]; norm_num
  exact exists_maxInternalAmpFactor_eq hM hdeg ⟨0, hz0⟩

end InternalAmpSum

end ModifiedShuOsherTableau

/-! ### Low-Storage Two-Stage Submethods and Canonical Factorized Realization -/

namespace NumericalAnalysis

open Papers.arxiv_2402_12140.ModifiedShuOsherTableau

section TwoStageSubmethods

/-- `ℓ₁`-norm `‖(b10, b20, b21)‖₁ = |b10| + |b20| + |b21|` used to order two-stage blocks
(`eq:Accbeta`). -/
def twoStageBetaNorm1 (b10 b20 b21 : ℝ) : ℝ := |b10| + |b20| + |b21|

/-- Definitional unfolding of `twoStageBetaNorm1`. -/
lemma twoStageBetaNorm1_def (b10 b20 b21 : ℝ) :
    twoStageBetaNorm1 b10 b20 b21 = |b10| + |b20| + |b21| := rfl

/-- Non-negativity of `twoStageBetaNorm1`. -/
theorem twoStageBetaNorm1_nonneg (b10 b20 b21 : ℝ) : 0 ≤ twoStageBetaNorm1 b10 b20 b21 := by
  rw [twoStageBetaNorm1_def]; positivity

/-- `twoStageBetaNorm1` vanishes iff all three derivative weights vanish. -/
theorem twoStageBetaNorm1_eq_zero_iff (b10 b20 b21 : ℝ) :
    twoStageBetaNorm1 b10 b20 b21 = 0 ↔ b10 = 0 ∧ b20 = 0 ∧ b21 = 0 := by
  rw [twoStageBetaNorm1_def]
  exact ⟨fun h ↦ ⟨abs_eq_zero.mp (by linarith [abs_nonneg b10, abs_nonneg b20, abs_nonneg b21]),
    abs_eq_zero.mp (by linarith [abs_nonneg b10, abs_nonneg b20, abs_nonneg b21]),
    abs_eq_zero.mp (by linarith [abs_nonneg b10, abs_nonneg b20, abs_nonneg b21])⟩,
    fun ⟨ha, hb, hc⟩ ↦ by simp [ha, hb, hc]⟩

/-- Two-stage complex-conjugate submethod order constraints (`eq:ConstraintsOrder`) for a
pseudo-extremum `w : ℂ`: `-2 w.re / |w|^2 = a21 * b10 + b20 + b21` and `|w|⁻² = b10 * b21`. -/
def SatisfiesTwoStageOrderConstraints (w : ℂ) (a21 b10 b20 b21 : ℝ) : Prop :=
  (-2 * w.re / Complex.normSq w = a21 * b10 + b20 + b21) ∧ ((Complex.normSq w)⁻¹ = b10 * b21)

/-- Definitional unfolding of `SatisfiesTwoStageOrderConstraints`. -/
lemma satisfiesTwoStageOrderConstraints_def (w : ℂ) (a21 b10 b20 b21 : ℝ) :
    SatisfiesTwoStageOrderConstraints w a21 b10 b20 b21 =
      ((-2 * w.re / Complex.normSq w = a21 * b10 + b20 + b21) ∧
        ((Complex.normSq w)⁻¹ = b10 * b21)) := rfl

/-- Characterization of `SatisfiesTwoStageOrderConstraints`. -/
@[simp, grind =] lemma satisfiesTwoStageOrderConstraints_iff {w : ℂ} {a21 b10 b20 b21 : ℝ} :
    SatisfiesTwoStageOrderConstraints w a21 b10 b20 b21 ↔
      (-2 * w.re / Complex.normSq w = a21 * b10 + b20 + b21) ∧
        ((Complex.normSq w)⁻¹ = b10 * b21) := Iff.rfl

/-- Junk-value guard witness: at `w = 0`, `SatisfiesTwoStageOrderConstraints 0 0 0 0 0` holds
vacuously because `Complex.normSq 0 = 0` and `0⁻¹ = 0`, confirming why `w ≠ 0` is required. -/
theorem satisfiesTwoStageOrderConstraints_zero_junk :
    SatisfiesTwoStageOrderConstraints 0 0 0 0 0 := by simp [satisfiesTwoStageOrderConstraints_iff]

/-- Real Forward-Euler linear step multiplier: for `r ≠ 0`,
`(1 + z * (-r⁻¹ : ℂ)) * y0 = (1 - z / (r : ℂ)) * y0`. -/
theorem realStage_linear_multiplier {r : ℝ} (hr : r ≠ 0) (z y0 : ℂ) :
    (1 + z * ((-r⁻¹ : ℝ) : ℂ)) * y0 = (1 - z / (r : ℂ)) * y0 := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr; push_cast; field_simp [hrc]; ring

/-- Two-stage linear multiplier theorem (`eq:IntermediateTwoSubstage`, `eq:ConstraintsOrder`):
for any `w ≠ 0` and any `(a21, b10, b20, b21)` satisfying `SatisfiesTwoStageOrderConstraints`,
eliminating `y1 = (1 + z b10) y0` in `y2 = (1 - a21) y0 + a21 y1 + z (b20 y0 + b21 y1)`
produces the exact quadratic factor `(1 - z / w) * (1 - z / star w) * y0`. -/
theorem twoStage_linear_multiplier {w : ℂ} (hw : w ≠ 0) {a21 b10 b20 b21 : ℝ}
    (hc : SatisfiesTwoStageOrderConstraints w a21 b10 b20 b21) (z y0 y1 y2 : ℂ)
    (hy1 : y1 = (1 + z * (b10 : ℂ)) * y0)
    (hy2 : y2 = (1 - (a21 : ℂ)) * y0 + (a21 : ℂ) * y1 + z * ((b20 : ℂ) * y0 + (b21 : ℂ) * y1)) :
    y2 = (1 - z / w) * (1 - z / star w) * y0 := by
  have hsw : star w ≠ 0 := star_ne_zero.mpr hw
  have hns : (Complex.normSq w : ℂ) = w * star w := by
    simpa [RCLike.star_def] using (Complex.mul_conj w).symm
  have hre : (w + star w : ℂ) = (2 * w.re : ℝ) := by
    simpa [RCLike.star_def, two_mul] using Complex.add_conj w
  have hquad : (1 - z / w) * (1 - z / star w) =
      1 + ((-2 * w.re / Complex.normSq w : ℝ) : ℂ) * z + ((Complex.normSq w)⁻¹ : ℝ) * z ^ 2 := by
    have hmul_eq : (1 - z / w) * (1 - z / star w) =
        1 - ((w + star w) / (w * star w)) * z + (w * star w)⁻¹ * z ^ 2 := by
      field_simp [hw, hsw]; ring
    rw [hmul_eq, ← hns, hre]; push_cast; ring
  rw [hquad, hc.1, hc.2, hy2, hy1]; push_cast; ring

end TwoStageSubmethods

section CanonicalFactorizedTableau

/-- Pseudo-extrema multiset assembled from a real list `rReal` and complex upper/pair list `rPairs`
by adjoining conjugate partners `rPairs.map star`. -/
def pseudoExtremaFromLists (rReal : List ℝ) (rPairs : List ℂ) : Multiset ℂ :=
  (rReal.map Complex.ofReal : Multiset ℂ) + (rPairs : Multiset ℂ) +
    (rPairs.map star : Multiset ℂ)

/-- Definitional unfolding of `pseudoExtremaFromLists`. -/
lemma pseudoExtremaFromLists_def (rReal : List ℝ) (rPairs : List ℂ) :
    pseudoExtremaFromLists rReal rPairs =
      (rReal.map Complex.ofReal : Multiset ℂ) + (rPairs : Multiset ℂ) +
        (rPairs.map star : Multiset ℂ) := rfl

/-- Empty lists produce `pseudoExtremaFromLists [] [] = 0`. -/
@[simp, grind =] lemma pseudoExtremaFromLists_nil : pseudoExtremaFromLists [] [] = 0 := rfl

/-- `pseudoExtremaFromLists rReal rPairs` is conjugation-invariant. -/
theorem map_star_pseudoExtremaFromLists (rReal : List ℝ) (rPairs : List ℂ) :
    (pseudoExtremaFromLists rReal rPairs).map star = pseudoExtremaFromLists rReal rPairs := by
  rw [pseudoExtremaFromLists_def, Multiset.map_add, Multiset.map_add, Multiset.map_coe,
    Multiset.map_coe, Multiset.map_coe, List.map_map, List.map_map]
  have hreal : (rReal.map Complex.ofReal).map star = rReal.map Complex.ofReal := by
    rw [List.map_map]; exact List.map_congr_left fun r _ ↦ by simp
  have hpair : (rPairs.map star).map star = rPairs := by
    rw [List.map_map]; simp [Function.comp_def]
  rw [show star ∘ Complex.ofReal = (star ∘ Complex.ofReal) from rfl, ← List.map_map, hreal,
    ← List.map_map, hpair, add_assoc, add_comm (rPairs.map star : Multiset ℂ), ← add_assoc]

/-- Cardinality of `pseudoExtremaFromLists rReal rPairs` is `rReal.length + 2 * rPairs.length`. -/
@[simp, grind =] theorem card_pseudoExtremaFromLists (rReal : List ℝ) (rPairs : List ℂ) :
    (pseudoExtremaFromLists rReal rPairs).card = rReal.length + 2 * rPairs.length := by
  simp [pseudoExtremaFromLists_def]; ring

/-- Nonzero elements in `rReal` and `rPairs` yield nonzero elements in `pseudoExtremaFromLists`. -/
theorem mem_pseudoExtremaFromLists_ne_zero {rReal : List ℝ} {rPairs : List ℂ}
    (hR : ∀ r ∈ rReal, r ≠ 0) (hP : ∀ w ∈ rPairs, w ≠ 0) :
    ∀ z ∈ pseudoExtremaFromLists rReal rPairs, z ≠ 0 := by
  intro z hz; rw [pseudoExtremaFromLists_def, Multiset.mem_add, Multiset.mem_add] at hz
  rcases hz with (hz | hz) | hz
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz)
    exact Complex.ofReal_ne_zero.mpr (hR r hr)
  · exact hP z (Multiset.mem_coe.mp hz)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz)
    exact star_ne_zero.mpr (hP w hw)

/-- Canonical rational two-stage coefficients `(a21, b10, b20, b21)` for a complex pair `(w, w^*)`:
`a21 = 1, b10 = 1, b20 = -2 Re(w) / |w|^2 - |w|⁻² - 1, b21 = |w|⁻²`. -/
noncomputable def canonicalTwoStageParams (w : ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (1, 1, -2 * w.re / Complex.normSq w - (Complex.normSq w)⁻¹ - 1, (Complex.normSq w)⁻¹)

/-- Definitional unfolding of `canonicalTwoStageParams`. -/
lemma canonicalTwoStageParams_def (w : ℂ) :
    canonicalTwoStageParams w =
      (1, 1, -2 * w.re / Complex.normSq w - (Complex.normSq w)⁻¹ - 1, (Complex.normSq w)⁻¹) :=
  rfl

/-- `canonicalTwoStageParams w` satisfies `SatisfiesTwoStageOrderConstraints` for every `w : ℂ`. -/
theorem satisfiesTwoStageOrderConstraints_canonicalTwoStageParams (w : ℂ) :
    SatisfiesTwoStageOrderConstraints w
      (canonicalTwoStageParams w).1 (canonicalTwoStageParams w).2.1
      (canonicalTwoStageParams w).2.2.1 (canonicalTwoStageParams w).2.2.2 := by
  rw [satisfiesTwoStageOrderConstraints_iff]; dsimp only [canonicalTwoStageParams_def]
  constructor <;> ring

/-- General sequential modified Shu–Osher realization of factorized stability polynomials with
arbitrary two-stage block parameters `params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ` (`(a21, b10,
b20, b21)`). -/
noncomputable def factorizedModifiedTableauOf (rReal : List ℝ) (rPairs : List ℂ)
    (params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ) :
    ModifiedShuOsherTableau (1 + rReal.length + 2 * rPairs.length) where
  alpha := Matrix.of fun i j ↦
    if _ : i.1 = 0 then 0
    else if _ : i.1 ≤ rReal.length then if j.1 = i.1 - 1 then 1 else 0
    else
      let off := i.1 - (rReal.length + 1)
      let p := params ⟨off / 2, by omega⟩
      if off % 2 = 0 then if j.1 = i.1 - 1 then 1 else 0
      else if j.1 = i.1 - 2 then 1 - p.1 else if j.1 = i.1 - 1 then p.1 else 0
  beta := Matrix.of fun i j ↦
    if _ : i.1 = 0 then 0
    else if _ : i.1 ≤ rReal.length then
      if j.1 = i.1 - 1 then -(rReal[i.1 - 1]'(by omega))⁻¹ else 0
    else
      let off := i.1 - (rReal.length + 1)
      let p := params ⟨off / 2, by omega⟩
      if off % 2 = 0 then if j.1 = i.1 - 1 then p.2.1 else 0
      else if j.1 = i.1 - 2 then p.2.2.1 else if j.1 = i.1 - 1 then p.2.2.2 else 0
  v := Pi.single 0 1
  outAlpha := Pi.single 0 1
  outBeta := Pi.single ⟨rReal.length + 2 * rPairs.length, by omega⟩ 1
  outV := 0

/-- Canonical rational sequential modified Shu–Osher realization of `factorizedStabilityPoly`
using `canonicalTwoStageParams`. -/
noncomputable def factorizedModifiedTableau (rReal : List ℝ) (rPairs : List ℂ) :
    ModifiedShuOsherTableau (1 + rReal.length + 2 * rPairs.length) :=
  factorizedModifiedTableauOf rReal rPairs fun k ↦ canonicalTwoStageParams rPairs[k]

/-- Definitional unfolding of `factorizedModifiedTableau`. -/
lemma factorizedModifiedTableau_def (rReal : List ℝ) (rPairs : List ℂ) :
    factorizedModifiedTableau rReal rPairs =
      factorizedModifiedTableauOf rReal rPairs fun k ↦ canonicalTwoStageParams rPairs[k] := rfl

private lemma sum_ite_val_eq {n : ℕ} (k : ℕ) (hk : k < n) (c : ℝ) :
    (∑ j : Fin n, if j.1 = k then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨k, hk⟩] <;> [simp; exact fun j _ hne ↦ ite_eq_right fun h ↦
    hne (Fin.ext h); exact fun hmem ↦ absurd (Finset.mem_univ _) hmem]

private lemma fmtd_v_eq_zero {rReal : List ℝ} {rPairs : List ℂ}
    {params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ}
    {m : Fin (1 + rReal.length + 2 * rPairs.length)} (hm : m.1 ≠ 0) :
    (factorizedModifiedTableauOf rReal rPairs params).v m = 0 := by
  dsimp only [factorizedModifiedTableauOf]; simp [show m ≠ 0 from fun h ↦ hm (congrArg Fin.val h)]

private lemma fmtd_entries_real {rReal : List ℝ} {rPairs : List ℂ}
    (params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ) {m : ℕ} (hm : m < rReal.length)
    (j : Fin (1 + rReal.length + 2 * rPairs.length)) :
    (factorizedModifiedTableauOf rReal rPairs params).alpha ⟨m + 1, by omega⟩ j =
        (if j.1 = m then 1 else 0) ∧
      (factorizedModifiedTableauOf rReal rPairs params).beta ⟨m + 1, by omega⟩ j =
        (if j.1 = m then -(rReal[m])⁻¹ else 0) := by
  dsimp only [factorizedModifiedTableauOf, Matrix.of_apply]
  rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]; simp

private lemma fmtd_entries_pair_fst {rReal : List ℝ} {rPairs : List ℂ}
    (params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ) {k : ℕ} (hk : k < rPairs.length)
    (j : Fin (1 + rReal.length + 2 * rPairs.length)) :
    let i1 : Fin (1 + rReal.length + 2 * rPairs.length) := ⟨rReal.length + 2 * k + 1, by omega⟩
    (factorizedModifiedTableauOf rReal rPairs params).alpha i1 j =
        (if j.1 = i1.1 - 1 then 1 else 0) ∧
      (factorizedModifiedTableauOf rReal rPairs params).beta i1 j =
        (if j.1 = i1.1 - 1 then (params ⟨k, hk⟩).2.1 else 0) := by
  intro i1
  dsimp only [factorizedModifiedTableauOf, Matrix.of_apply]
  rw [dite_eq_right (by dsimp [i1]; omega), dite_eq_right (by dsimp [i1]; omega),
    dite_eq_right (by dsimp [i1]; omega), dite_eq_right (by dsimp [i1]; omega)]
  simp [show (i1.1 - (rReal.length + 1)) % 2 = 0 by dsimp [i1]; omega,
    show (i1.1 - (rReal.length + 1)) / 2 = k by dsimp [i1]; omega]

private lemma fmtd_entries_pair_snd {rReal : List ℝ} {rPairs : List ℂ}
    (params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ) {k : ℕ} (hk : k < rPairs.length)
    (j : Fin (1 + rReal.length + 2 * rPairs.length)) :
    let i2 : Fin (1 + rReal.length + 2 * rPairs.length) := ⟨rReal.length + 2 * k + 2, by omega⟩
    let p := params ⟨k, hk⟩
    (factorizedModifiedTableauOf rReal rPairs params).alpha i2 j =
        (if j.1 = i2.1 - 2 then 1 - p.1 else if j.1 = i2.1 - 1 then p.1 else 0) ∧
      (factorizedModifiedTableauOf rReal rPairs params).beta i2 j =
        (if j.1 = i2.1 - 2 then p.2.2.1 else if j.1 = i2.1 - 1 then p.2.2.2 else 0) := by
  intro i2 p
  dsimp only [factorizedModifiedTableauOf, Matrix.of_apply]
  rw [dite_eq_right (by dsimp [i2]; omega), dite_eq_right (by dsimp [i2]; omega),
    dite_eq_right (by dsimp [i2]; omega), dite_eq_right (by dsimp [i2]; omega)]
  simp [show (i2.1 - (rReal.length + 1)) % 2 = 1 by dsimp [i2]; omega,
    show (i2.1 - (rReal.length + 1)) / 2 = k by dsimp [i2]; omega, p]

/-- `factorizedModifiedTableauOf` is explicit for every `rReal`, `rPairs`, and `params`. -/
theorem factorizedModifiedTableauOf_isExplicit (rReal : List ℝ) (rPairs : List ℂ)
    (params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ) :
    (factorizedModifiedTableauOf rReal rPairs params).IsExplicit := by
  rw [_root_.ModifiedShuOsherTableau.isExplicit_iff]
  constructor <;>
  · intro i j hij; have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
    dsimp only [factorizedModifiedTableauOf, Matrix.of_apply]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- `factorizedModifiedTableau` is explicit for every `rReal` and `rPairs`. -/
theorem factorizedModifiedTableau_isExplicit (rReal : List ℝ) (rPairs : List ℂ) :
    (factorizedModifiedTableau rReal rPairs).IsExplicit :=
  factorizedModifiedTableauOf_isExplicit rReal rPairs _

/-- `factorizedModifiedTableauOf` has stage and output row sums equal to `1`. -/
theorem factorizedModifiedTableauOf_hasRowSumOne (rReal : List ℝ) (rPairs : List ℂ)
    (params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ) :
    (factorizedModifiedTableauOf rReal rPairs params).HasRowSumOne := by
  rw [_root_.ModifiedShuOsherTableau.hasRowSumOne_iff]
  refine ⟨fun i ↦ ?_, by dsimp only [factorizedModifiedTableauOf]; simp⟩
  have hi2 := i.2
  by_cases h0 : i.1 = 0
  · have hi0 : i = 0 := Fin.ext h0; subst hi0; simp [factorizedModifiedTableauOf]
  rw [fmtd_v_eq_zero h0, zero_add]
  by_cases hR : i.1 ≤ rReal.length
  · have hlt : i.1 - 1 < rReal.length := by omega
    have hi : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hrow : ∀ j, (factorizedModifiedTableauOf rReal rPairs params).alpha i j =
        if j.1 = i.1 - 1 then 1 else 0 := fun j ↦ by
      conv_lhs => rw [hi]
      exact (fmtd_entries_real params hlt j).1
    simp_rw [hrow]; exact sum_ite_val_eq (i.1 - 1) (by omega) 1
  set off := i.1 - (rReal.length + 1)
  have hlt : off / 2 < rPairs.length := by omega
  rcases Nat.mod_two_eq_zero_or_one off with hoff | hoff
  · have hi : i = ⟨rReal.length + 2 * (off / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hrow : ∀ j, (factorizedModifiedTableauOf rReal rPairs params).alpha i j =
        if j.1 = i.1 - 1 then 1 else 0 := fun j ↦ by
      conv_lhs => rw [hi]
      simpa [show rReal.length + 2 * (off / 2) + 1 = i.1 by omega] using
        (fmtd_entries_pair_fst params hlt j).1
    simp_rw [hrow]; exact sum_ite_val_eq (i.1 - 1) (by omega) 1
  have hi : i = ⟨rReal.length + 2 * (off / 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have hs2 : rReal.length + 2 * (off / 2) + 2 - 2 = i.1 - 2 := by omega
  have hs1 : rReal.length + 2 * (off / 2) + 2 - 1 = i.1 - 1 := by omega
  have htwo : ∀ j : Fin (1 + rReal.length + 2 * rPairs.length),
      (factorizedModifiedTableauOf rReal rPairs params).alpha i j =
      (if j.1 = i.1 - 2 then 1 - (params ⟨off / 2, hlt⟩).1 else 0) +
      (if j.1 = i.1 - 1 then (params ⟨off / 2, hlt⟩).1 else 0) := fun j ↦ by
    have h := (fmtd_entries_pair_snd params hlt j).1; dsimp only at h
    conv_lhs => rw [hi]
    rw [h, hs2, hs1]
    by_cases h2 : j.1 = i.1 - 2
    · have hne : i.1 - 2 ≠ i.1 - 1 := by omega
      simp [h2, hne]
    · simp only [h2, ↓reduceIte, zero_add]
  simp_rw [htwo, Finset.sum_add_distrib]
  rw [sum_ite_val_eq (i.1 - 2) (by omega), sum_ite_val_eq (i.1 - 1) (by omega)]; ring

/-- `factorizedModifiedTableau` has stage and output row sums equal to `1`. -/
theorem factorizedModifiedTableau_hasRowSumOne (rReal : List ℝ) (rPairs : List ℂ) :
    (factorizedModifiedTableau rReal rPairs).HasRowSumOne :=
  factorizedModifiedTableauOf_hasRowSumOne rReal rPairs _

/-- Whenever `rReal ≠ [] ∨ rPairs ≠ []`, `factorizedModifiedTableauOf` violates `HasSSPCoeff c`
for every positive CFL coefficient `c > 0` (`eq:alpha_beta_Splus`, Sec. 9.4). -/
theorem factorizedModifiedTableauOf_not_hasSSPCoeff {rReal : List ℝ} {rPairs : List ℂ}
    (hne : rReal ≠ [] ∨ rPairs ≠ []) (params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ) :
    ∀ c > 0, ¬ (factorizedModifiedTableauOf rReal rPairs params).HasSSPCoeff c := by
  intro c hc hssp
  have hlen : 0 < rReal.length + 2 * rPairs.length := by
    rcases hne with h | h <;> [have := List.length_pos_of_ne_nil h;
      have := List.length_pos_of_ne_nil h] <;> omega
  let lastIdx : Fin (1 + rReal.length + 2 * rPairs.length) :=
    ⟨rReal.length + 2 * rPairs.length, by omega⟩
  have hne0 : lastIdx ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
  have hle := (hssp.2.2.2.2 lastIdx).2.2
  rw [(by dsimp only [factorizedModifiedTableauOf]; simp [hne0] :
      (factorizedModifiedTableauOf rReal rPairs params).outAlpha lastIdx = 0),
    (by dsimp only [factorizedModifiedTableauOf]; simp [lastIdx] :
      (factorizedModifiedTableauOf rReal rPairs params).outBeta lastIdx = 1), mul_one] at hle
  linarith

/-- Whenever `rReal ≠ [] ∨ rPairs ≠ []`, `factorizedModifiedTableau rReal rPairs` violates
`HasSSPCoeff c` for every `c > 0`. -/
theorem factorizedModifiedTableau_not_hasSSPCoeff {rReal : List ℝ} {rPairs : List ℂ}
    (hne : rReal ≠ [] ∨ rPairs ≠ []) :
    ∀ c > 0, ¬ (factorizedModifiedTableau rReal rPairs).HasSSPCoeff c :=
  factorizedModifiedTableauOf_not_hasSSPCoeff hne _

private lemma stages_single_prev {s : ℕ} {M : ModifiedShuOsherTableau s} {m k : Fin s}
    (hk_lt : k.1 < m.1) (hv : M.v m = 0)
    (hother : ∀ j : Fin s, j.1 < m.1 → j ≠ k → M.alpha m j = 0 ∧ M.beta m j = 0) (z : ℂ) :
    M.stages (fun y : ℂ ↦ z * y) 1 1 m =
      ((M.alpha m k : ℂ) + z * (M.beta m k : ℂ)) * M.stages (fun y : ℂ ↦ z * y) 1 1 k := by
  rw [M.stages_apply, hv, zero_smul, zero_add, Finset.sum_eq_single k]
  · rw [ite_eq_left hk_lt]; simp only [Complex.real_smul, one_mul]; ring
  · intro j _ hj_ne; by_cases hj : j.1 < m.1
    · rw [ite_eq_left hj, (hother j hj hj_ne).1, (hother j hj hj_ne).2]; simp
    · exact ite_eq_right hj
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma stages_two_prev {s : ℕ} {M : ModifiedShuOsherTableau s} {m k0 k1 : Fin s}
    (hk0 : k0.1 < m.1) (hk1 : k1.1 < m.1) (hk01 : k0 ≠ k1) (hv : M.v m = 0)
    (hother : ∀ j : Fin s, j.1 < m.1 → j ≠ k0 → j ≠ k1 → M.alpha m j = 0 ∧ M.beta m j = 0)
    (z : ℂ) :
    M.stages (fun y : ℂ ↦ z * y) 1 1 m =
      (M.alpha m k0 : ℂ) * M.stages (fun y : ℂ ↦ z * y) 1 1 k0 +
        (M.alpha m k1 : ℂ) * M.stages (fun y : ℂ ↦ z * y) 1 1 k1 +
        z * ((M.beta m k0 : ℂ) * M.stages (fun y : ℂ ↦ z * y) 1 1 k0 +
          (M.beta m k1 : ℂ) * M.stages (fun y : ℂ ↦ z * y) 1 1 k1) := by
  rw [M.stages_apply, hv, zero_smul, zero_add,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
  have hzero : (∑ j ∈ (Finset.univ.erase k0).erase k1,
      if j.1 < m.1 then M.alpha m j • M.stages (fun y : ℂ ↦ z * y) 1 1 j +
        (1 * M.beta m j) • (z * M.stages (fun y : ℂ ↦ z * y) 1 1 j) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      by_cases hjm : j.1 < m.1
      · have hne0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        have hne1 := Finset.ne_of_mem_erase hj
        rw [ite_eq_left hjm, (hother j hjm hne0 hne1).1, (hother j hjm hne0 hne1).2]; simp
      · exact ite_eq_right hjm
  rw [hzero, add_zero, ite_eq_left hk0, ite_eq_left hk1]
  simp only [Complex.real_smul, one_mul]; ring

private lemma factorizedModifiedTableauOf_stages_real (rReal : List ℝ) (rPairs : List ℂ)
    (params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ) (z : ℂ) :
    ∀ m (hm : m ≤ rReal.length),
      (factorizedModifiedTableauOf rReal rPairs params).stages (fun y : ℂ ↦ z * y) 1 1
        ⟨m, by omega⟩ =
      (lowerDegreePoly ((rReal.take m).map Complex.ofReal : Multiset ℂ)).eval z := by
  let M := factorizedModifiedTableauOf rReal rPairs params; intro m hm
  induction m with
  | zero =>
    have h0 : (⟨0, by omega⟩ : Fin (1 + rReal.length + 2 * rPairs.length)) = 0 := rfl
    rw [h0, M.stages_zero_apply]
    have hv0 : M.v 0 = 1 := by dsimp [M, factorizedModifiedTableauOf]; simp
    simp [hv0]
  | succ m ih =>
    have hm_lt : m < rReal.length := by omega
    have hst := stages_single_prev (M := M) (m := ⟨m + 1, by omega⟩) (k := ⟨m, by omega⟩)
      (Nat.lt_succ_self m) (fmtd_v_eq_zero (by simp))
      (fun j _ hj_ne ↦ by
        have h := fmtd_entries_real params hm_lt j
        have hne : j.1 ≠ m := fun h0 ↦ hj_ne (Fin.ext h0)
        exact ⟨by simpa [hne] using h.1, by simpa [hne] using h.2⟩) z
    have hmk := fmtd_entries_real params hm_lt ⟨m, by omega⟩; simp only [↓reduceIte] at hmk
    have htake : ((rReal.take (m + 1)).map Complex.ofReal : Multiset ℂ) =
        (rReal[m] : ℂ) ::ₘ ((rReal.take m).map Complex.ofReal : Multiset ℂ) := by
      rw [List.take_succ_eq_append_getElem hm_lt, List.map_append, List.map_singleton,
        ← Multiset.coe_add, Multiset.coe_singleton, add_comm, Multiset.singleton_add]
    rw [hst, hmk.1, hmk.2, ih (by omega), htake, lowerDegreePoly_cons,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; push_cast; ring

private lemma factorizedModifiedTableauOf_stages_pair (rReal : List ℝ) (rPairs : List ℂ)
    (params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ) (hP : ∀ w ∈ rPairs, w ≠ 0)
    (hC : ∀ k : Fin rPairs.length, SatisfiesTwoStageOrderConstraints rPairs[k]
      (params k).1 (params k).2.1 (params k).2.2.1 (params k).2.2.2) (z : ℂ) :
    ∀ k (hk : k ≤ rPairs.length),
      (factorizedModifiedTableauOf rReal rPairs params).stages (fun y : ℂ ↦ z * y) 1 1
        ⟨rReal.length + 2 * k, by omega⟩ =
      (lowerDegreePoly (pseudoExtremaFromLists rReal (rPairs.take k))).eval z := by
  let M := factorizedModifiedTableauOf rReal rPairs params; intro k hk
  induction k with
  | zero =>
    simpa [pseudoExtremaFromLists_def] using
      factorizedModifiedTableauOf_stages_real rReal rPairs params z rReal.length le_rfl
  | succ k ih =>
    have hk_lt : k < rPairs.length := by omega
    let i0 : Fin (1 + rReal.length + 2 * rPairs.length) := ⟨rReal.length + 2 * k, by omega⟩
    let i1 : Fin (1 + rReal.length + 2 * rPairs.length) := ⟨rReal.length + 2 * k + 1, by omega⟩
    let i2 : Fin (1 + rReal.length + 2 * rPairs.length) := ⟨rReal.length + 2 * k + 2, by omega⟩
    let p := params ⟨k, hk_lt⟩
    have hy1_st := stages_single_prev (M := M) (m := i1) (k := i0) (by simp [i0, i1])
      (fmtd_v_eq_zero (by simp [i1])) (fun j _ hj_ne ↦ by
        have h := fmtd_entries_pair_fst params hk_lt j; dsimp only at h
        have hne : j.1 ≠ rReal.length + 2 * k := fun h0 ↦ hj_ne (Fin.ext (by dsimp [i0]; omega))
        exact ⟨by simpa [i0, hne] using h.1, by simpa [i0, hne] using h.2⟩) z
    have h10 := fmtd_entries_pair_fst params hk_lt i0
    have hy1 : M.stages (fun y : ℂ ↦ z * y) 1 1 i1 =
        (1 + z * (p.2.1 : ℂ)) * M.stages (fun y : ℂ ↦ z * y) 1 1 i0 := by
      rw [hy1_st, h10.1, h10.2]; simp [i0, p]
    have hy2_st := stages_two_prev (M := M) (m := i2) (k0 := i0) (k1 := i1)
      (by simp [i0, i2]) (by simp [i1, i2]) (by simp [Fin.ext_iff, i0, i1])
      (fmtd_v_eq_zero (by simp [i2])) (fun j _ hj0 hj1 ↦ by
        have h := fmtd_entries_pair_snd params hk_lt j; dsimp only at h
        have hn2 : j.1 ≠ rReal.length + 2 * k := fun h0 ↦ hj0 (Fin.ext (by dsimp [i0]; omega))
        have hn1 : j.1 ≠ rReal.length + 2 * k + 1 := fun h0 ↦ hj1 (Fin.ext (by dsimp [i1]; omega))
        exact ⟨by simpa [i2, hn2, hn1] using h.1, by simpa [i2, hn2, hn1] using h.2⟩) z
    have h20 := fmtd_entries_pair_snd params hk_lt i0
    have h21 := fmtd_entries_pair_snd params hk_lt i1
    have hy2 : M.stages (fun y : ℂ ↦ z * y) 1 1 i2 =
        (1 - (p.1 : ℂ)) * M.stages (fun y : ℂ ↦ z * y) 1 1 i0 +
          (p.1 : ℂ) * M.stages (fun y : ℂ ↦ z * y) 1 1 i1 +
          z * ((p.2.2.1 : ℂ) * M.stages (fun y : ℂ ↦ z * y) 1 1 i0 +
            (p.2.2.2 : ℂ) * M.stages (fun y : ℂ ↦ z * y) 1 1 i1) := by
      rw [hy2_st, h20.1, h20.2, h21.1, h21.2]; simp [i0, i1, p]
    have hmul := twoStage_linear_multiplier (hP rPairs[k] (List.getElem_mem hk_lt))
      (hC ⟨k, hk_lt⟩) z _ _ _ hy1 hy2
    have htake : pseudoExtremaFromLists rReal (rPairs.take (k + 1)) =
        rPairs[k] ::ₘ star rPairs[k] ::ₘ pseudoExtremaFromLists rReal (rPairs.take k) := by
      rw [pseudoExtremaFromLists_def, pseudoExtremaFromLists_def,
        List.take_succ_eq_append_getElem hk_lt, List.map_append, List.map_singleton]
      simp only [← Multiset.coe_add, ← Multiset.coe_singleton, ← Multiset.singleton_add]; ac_rfl
    have hsucc_eq : i2 = ⟨rReal.length + 2 * (k + 1), by omega⟩ := Fin.ext (by dsimp [i2]; omega)
    change M.stages (fun y : ℂ ↦ z * y) 1 1 ⟨rReal.length + 2 * (k + 1), by omega⟩ = _
    rw [← hsucc_eq, hmul]
    change (1 - z / rPairs[k]) * (1 - z / star rPairs[k]) *
        M.stages (fun y : ℂ ↦ z * y) 1 1 ⟨rReal.length + 2 * k, by omega⟩ = _
    rw [ih (by omega), htake, lowerDegreePoly_cons, lowerDegreePoly_cons,
      Polynomial.eval_mul, Polynomial.eval_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, div_eq_mul_inv, mul_comm z]; ring

/-- **Linear Stability Realization Theorem** (`eq:FactorizedRKMConstruction`): for any `rReal`,
`rPairs` (`∀ w ∈ rPairs, w ≠ 0`), and any `params` satisfying `SatisfiesTwoStageOrderConstraints`,
the Butcher linear stability function of `factorizedModifiedTableauOf rReal rPairs params` equals
`(factorizedStabilityPoly (pseudoExtremaFromLists rReal rPairs)).eval z` for `z : ℂ`. -/
theorem factorizedModifiedTableauOf_stabilityFunction {rReal : List ℝ} {rPairs : List ℂ}
    (hP : ∀ w ∈ rPairs, w ≠ 0) {params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ}
    (hC : ∀ k : Fin rPairs.length, SatisfiesTwoStageOrderConstraints rPairs[k]
      (params k).1 (params k).2.1 (params k).2.2.1 (params k).2.2.2) (z : ℂ) :
    (factorizedModifiedTableauOf rReal rPairs params).toButcherTableau.stabilityFunction z =
      (factorizedStabilityPoly (pseudoExtremaFromLists rReal rPairs)).eval z := by
  let M := factorizedModifiedTableauOf rReal rPairs params
  have hM := factorizedModifiedTableauOf_isExplicit rReal rPairs params
  have hRow := factorizedModifiedTableauOf_hasRowSumOne rReal rPairs params
  rw [← step_complexMul_eq_stabilityFunction hM hRow z, _root_.ModifiedShuOsherTableau.step_apply]
  let lastIdx : Fin (1 + rReal.length + 2 * rPairs.length) :=
    ⟨rReal.length + 2 * rPairs.length, by omega⟩
  have hY0 : M.stages (fun y : ℂ ↦ z * y) 1 1 0 = 1 := by rw [M.stages_zero hM hRow]
  have hYlast : M.stages (fun y : ℂ ↦ z * y) 1 1 lastIdx =
      (lowerDegreePoly (pseudoExtremaFromLists rReal rPairs)).eval z := by
    simpa [lastIdx] using
      factorizedModifiedTableauOf_stages_pair rReal rPairs params hP hC z rPairs.length le_rfl
  have hsum_A : (∑ j : Fin (1 + rReal.length + 2 * rPairs.length),
      M.outAlpha j • M.stages (fun y : ℂ ↦ z * y) 1 1 j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · rw [(by dsimp [M, factorizedModifiedTableauOf]; simp : M.outAlpha 0 = 1), one_smul, hY0]
    · intro j _ hj; simp [M, factorizedModifiedTableauOf, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum_B : (∑ j : Fin (1 + rReal.length + 2 * rPairs.length),
      (1 * M.outBeta j) • (z * M.stages (fun y : ℂ ↦ z * y) 1 1 j)) =
      z * (lowerDegreePoly (pseudoExtremaFromLists rReal rPairs)).eval z := by
    rw [Finset.sum_eq_single lastIdx]
    · rw [(by dsimp [M, factorizedModifiedTableauOf, lastIdx]; simp : M.outBeta lastIdx = 1),
        mul_one, one_smul, hYlast]
    · intro j _ hj; simp [M, factorizedModifiedTableauOf, lastIdx, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have houtV : M.outV = 0 := rfl
  rw [houtV, zero_smul, zero_add, Finset.sum_add_distrib, hsum_A, hsum_B,
    factorizedStabilityPoly_def, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_X]

/-- Exact linear stability function of `factorizedModifiedTableau rReal rPairs`. -/
theorem factorizedModifiedTableau_stabilityFunction {rReal : List ℝ} {rPairs : List ℂ}
    (hP : ∀ w ∈ rPairs, w ≠ 0) (z : ℂ) :
    (factorizedModifiedTableau rReal rPairs).toButcherTableau.stabilityFunction z =
      (factorizedStabilityPoly (pseudoExtremaFromLists rReal rPairs)).eval z :=
  factorizedModifiedTableauOf_stabilityFunction hP
    (fun _ ↦ satisfiesTwoStageOrderConstraints_canonicalTwoStageParams _) z

/-- Real stability polynomial identity for `factorizedModifiedTableauOf`:
`stabilityPoly M.toButcherTableau = realFactorizedStabilityPoly ...`. -/
theorem factorizedModifiedTableauOf_stabilityPoly {rReal : List ℝ} {rPairs : List ℂ}
    (hP : ∀ w ∈ rPairs, w ≠ 0) {params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ}
    (hC : ∀ k : Fin rPairs.length, SatisfiesTwoStageOrderConstraints rPairs[k]
      (params k).1 (params k).2.1 (params k).2.2.1 (params k).2.2.2) :
    stabilityPoly (factorizedModifiedTableauOf rReal rPairs params).toButcherTableau =
      realFactorizedStabilityPoly (pseudoExtremaFromLists rReal rPairs) := by
  have hT_exp := (factorizedModifiedTableauOf rReal rPairs params).toButcherTableau_isExplicit
    (factorizedModifiedTableauOf_isExplicit rReal rPairs params)
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
  rw [map_ofReal_realFactorizedStabilityPoly (map_star_pseudoExtremaFromLists rReal rPairs)]
  exact Polynomial.funext fun z ↦ by
    rw [eval_map_stabilityPoly hT_exp z, factorizedModifiedTableauOf_stabilityFunction hP hC z]

/-- Real stability polynomial identity for `factorizedModifiedTableau rReal rPairs`. -/
theorem factorizedModifiedTableau_stabilityPoly {rReal : List ℝ} {rPairs : List ℂ}
    (hP : ∀ w ∈ rPairs, w ≠ 0) :
    stabilityPoly (factorizedModifiedTableau rReal rPairs).toButcherTableau =
      realFactorizedStabilityPoly (pseudoExtremaFromLists rReal rPairs) :=
  factorizedModifiedTableauOf_stabilityPoly hP
    (fun _ ↦ satisfiesTwoStageOrderConstraints_canonicalTwoStageParams _)

/-- Second-order Butcher accuracy of `factorizedModifiedTableauOf` whenever the pseudo-extrema
satisfy the second-order consistency constraint `-∑ w ∈ r, w⁻¹ = 1 / 2`. -/
theorem factorizedModifiedTableauOf_isOrderTwo {rReal : List ℝ} {rPairs : List ℂ}
    (hP : ∀ w ∈ rPairs, w ≠ 0) {params : Fin rPairs.length → ℝ × ℝ × ℝ × ℝ}
    (hC : ∀ k : Fin rPairs.length, SatisfiesTwoStageOrderConstraints rPairs[k]
      (params k).1 (params k).2.1 (params k).2.2.1 (params k).2.2.2)
    (hord : -((pseudoExtremaFromLists rReal rPairs).map Inv.inv).sum = 1 / 2) :
    (factorizedModifiedTableauOf rReal rPairs params).toButcherTableau.IsOrderTwo := by
  let M := factorizedModifiedTableauOf rReal rPairs params
  rw [← hasExpAccuracyOrder_two_stabilityPoly_iff
      (M.toButcherTableau_isExplicit (factorizedModifiedTableauOf_isExplicit rReal rPairs params))
      M.toButcherTableau_isNodeConsistent, factorizedModifiedTableauOf_stabilityPoly hP hC,
    hasExpAccuracyOrder_two_realFactorized_iff (map_star_pseudoExtremaFromLists rReal rPairs)]
  exact hord

/-- Second-order Butcher accuracy of `factorizedModifiedTableau rReal rPairs` under
`-∑ w ∈ pseudoExtremaFromLists rReal rPairs, w⁻¹ = 1 / 2`. -/
theorem factorizedModifiedTableau_isOrderTwo {rReal : List ℝ} {rPairs : List ℂ}
    (hP : ∀ w ∈ rPairs, w ≠ 0)
    (hord : -((pseudoExtremaFromLists rReal rPairs).map Inv.inv).sum = 1 / 2) :
    (factorizedModifiedTableau rReal rPairs).toButcherTableau.IsOrderTwo :=
  factorizedModifiedTableauOf_isOrderTwo hP
    (fun _ ↦ satisfiesTwoStageOrderConstraints_canonicalTwoStageParams _) hord

end CanonicalFactorizedTableau

/-! ### Source Discrepancy Disproofs and Joint Intended-Domain Witnesses -/

section ErrataAndWitnesses

/-- **Source Erratum 1 (`\label{eq:alpha_beta_Splus}`, line 1192)**: placing `z` instead of `1`
in the final entry of `\beta_{S+1}` yields `1 + z^2 (1 + z / 2)` (with derivative `0 ≠ 1` at
`z = 0`), and at any fixed `r ≠ 1` (e.g. `r = 2`) the resulting tableau fails
`HasExpAccuracyOrder 1`, whereas replacing `z` by `1` (`factorizedModifiedTableau [-2] []`) gives
order 2. -/
theorem erratum_outBeta_z_vs_one :
    let M_err : ℝ → ModifiedShuOsherTableau 2 := fun r ↦
      { alpha := (factorizedModifiedTableau [-2] []).alpha
        beta := (factorizedModifiedTableau [-2] []).beta
        v := (factorizedModifiedTableau [-2] []).v
        outAlpha := (factorizedModifiedTableau [-2] []).outAlpha
        outBeta := r • Pi.single (Fin.last 1) 1, outV := 0 }
    let R_err : ℂ → ℂ := fun z ↦ 1 + z ^ 2 * (1 + z / 2)
    (∀ r : ℝ, (M_err r).toButcherTableau.stabilityFunction (r : ℂ) = R_err (r : ℂ)) ∧
      deriv R_err 0 = 0 ∧ deriv R_err 0 ≠ 1 ∧
      ¬ HasExpAccuracyOrder (stabilityPoly (M_err 2).toButcherTableau) 1 ∧
      HasExpAccuracyOrder
        (stabilityPoly (factorizedModifiedTableau [-2] []).toButcherTableau) 2 := by
  intro M_err R_err
  have hM_exp : ∀ r : ℝ, (M_err r).IsExplicit := fun _ ↦
    ⟨(factorizedModifiedTableau_isExplicit [-2] []).1,
      (factorizedModifiedTableau_isExplicit [-2] []).2⟩
  have hM_row : ∀ r : ℝ, (M_err r).HasRowSumOne := fun _ ↦
    ⟨(factorizedModifiedTableau_hasRowSumOne [-2] []).1,
      (factorizedModifiedTableau_hasRowSumOne [-2] []).2⟩
  have hstab : ∀ r : ℝ, ∀ z : ℂ,
      (M_err r).toButcherTableau.stabilityFunction z = 1 + (r : ℂ) * z * (1 + z / 2) := fun r z ↦ by
    have h0 := (M_err r).stages_zero (hM_exp r) (hM_row r) (fun y : ℂ ↦ z * y) 1 1
    have h1 : (M_err r).stages (fun y : ℂ ↦ z * y) 1 1 1 = 1 + z / 2 := by
      rw [(M_err r).stages_apply, Fin.sum_univ_two,
        (by simp [M_err, factorizedModifiedTableau_def, factorizedModifiedTableauOf] :
          (M_err r).v 1 = 0),
        (by simp [M_err, factorizedModifiedTableau_def, factorizedModifiedTableauOf] :
          (M_err r).alpha 1 0 = 1),
        (by simp [M_err, factorizedModifiedTableau_def, factorizedModifiedTableauOf] :
          (M_err r).beta 1 0 = 1 / 2), h0]
      simp [Complex.real_smul]; ring
    have houtV : (M_err r).outV = 0 := rfl
    rw [← step_complexMul_eq_stabilityFunction (hM_exp r) (hM_row r) z,
      _root_.ModifiedShuOsherTableau.step_apply, Fin.sum_univ_two, houtV,
      (by simp [M_err, factorizedModifiedTableau_def, factorizedModifiedTableauOf] :
        (M_err r).outAlpha 0 = 1),
      (by simp [M_err, factorizedModifiedTableau_def, factorizedModifiedTableauOf] :
        (M_err r).outAlpha 1 = 0),
      (by simp [M_err] : (M_err r).outBeta 0 = 0),
      (by simp [M_err] : (M_err r).outBeta 1 = r), h0, h1]
    simp [Complex.real_smul]; ring
  have hderiv0 : HasDerivAt R_err 0 0 := by
    refine ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hasDerivAt_pow 2 (0 : ℂ)).mul
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add
        ((hasDerivAt_id (0 : ℂ)).div_const 2)))).congr_deriv ?_
    norm_num
  have hnot1 : ¬ HasExpAccuracyOrder (stabilityPoly (M_err 2).toButcherTableau) 1 := fun hord ↦ by
    have hc1 : Complex.ofRealHom ((stabilityPoly (M_err 2).toButcherTableau).coeff 1) = 1 := by
      simpa using Complex.ofReal_inj.mpr (hord.coeff_eq le_rfl)
    have hpoly_eq : (stabilityPoly (M_err 2).toButcherTableau).map Complex.ofRealHom =
        1 + Polynomial.C (2 : ℂ) * Polynomial.X + Polynomial.X ^ 2 := Polynomial.funext fun z ↦ by
      rw [eval_map_stabilityPoly ((M_err 2).toButcherTableau_isExplicit (hM_exp 2)) z, hstab 2 z]
      simp; ring
    have hc1_eval := congrArg (fun P : Polynomial ℂ ↦ P.coeff 1) hpoly_eq
    simp only [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right Nat.one_ne_zero, zero_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow,
      ite_eq_right (by decide : (1 : ℕ) ≠ 2)] at hc1_eval
    rw [hc1_eval] at hc1; norm_num at hc1
  have hgood : HasExpAccuracyOrder
      (stabilityPoly (factorizedModifiedTableau [-2] []).toButcherTableau) 2 := by
    rw [hasExpAccuracyOrder_two_stabilityPoly_iff
        ((factorizedModifiedTableau [-2] []).toButcherTableau_isExplicit
          (factorizedModifiedTableau_isExplicit [-2] []))
        (factorizedModifiedTableau [-2] []).toButcherTableau_isNodeConsistent]
    exact factorizedModifiedTableau_isOrderTwo (fun _ h ↦ by cases h)
      (by simp [pseudoExtremaFromLists_def])
  exact ⟨fun r ↦ by rw [hstab r (r : ℂ)]; dsimp [R_err]; ring,
    hderiv0.deriv, by rw [hderiv0.deriv]; exact zero_ne_one, hnot1, hgood⟩

/-- **Source Erratum 2 (`\label{eq:IntermediateTwoSubstage}`, line 1203)**: omitting `\Delta t`
(`h`) before `\beta_{k,k-1}^{(j)} F(Y_{k-1})` disagrees with `(1 + z b10) • y` at `F = id`,
`h = 2`, `b10 = 1`, `μ = 1` on any nontrivial real vector space `E`. -/
theorem erratum_intermediateTwoSubstage_missing_dt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] :
    ∃ y : E,
      let b10 : ℝ := 1; let h : ℝ := 2; let μ : ℝ := 1; let z : ℝ := h * μ; let F : E → E := id
      y + b10 • F y ≠ (1 + z * b10) • y := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  refine ⟨y, fun heq ↦ hy ?_⟩
  have hdiff : (3 : ℝ) • y - (2 : ℝ) • y = 0 := by
    rw [← show (1 + (2 : ℝ) * 1 * 1) • y = (3 : ℝ) • y by norm_num, ← heq,
      show y + (1 : ℝ) • id y = (2 : ℝ) • y by rw [id_eq, one_smul, ← two_smul ℝ y], sub_self]
  rw [← sub_smul] at hdiff; norm_num at hdiff; exact hdiff

private lemma internalAmpSum_neg_one_gt_one {rReal : List ℝ} {rPairs : List ℂ}
    (hne : rReal ≠ [] ∨ rPairs ≠ []) :
    1 < internalAmpSum (factorizedModifiedTableau rReal rPairs) (-1) := by
  let M := factorizedModifiedTableau rReal rPairs
  have hM := factorizedModifiedTableau_isExplicit rReal rPairs
  have hlen : 0 < rReal.length + 2 * rPairs.length := by
    rcases hne with h | h <;> [have := List.length_pos_of_ne_nil h;
      have := List.length_pos_of_ne_nil h] <;> omega
  let lastIdx : Fin (1 + rReal.length + 2 * rPairs.length) :=
    ⟨rReal.length + 2 * rPairs.length, by omega⟩
  have hne0 : lastIdx ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
  have hcol : ∀ i, M.internalStabilityMatrix (-1) i lastIdx = if i = lastIdx then 1 else 0 := by
    intro i; rw [M.internalStabilityMatrix_eq_sum_pow hM (-1), Matrix.sum_apply]
    have hpow : ∀ k ∈ Finset.range (1 + rReal.length + 2 * rPairs.length),
        ((M.alpha.map Complex.ofReal + (-1 : ℂ) • M.beta.map Complex.ofReal) ^ k) i lastIdx =
          if k = 0 then (if i = lastIdx then 1 else 0) else 0 := fun k _ ↦ by
      rcases k with _ | k
      · simp [Matrix.one_apply]
      · rw [ite_eq_right (Nat.succ_ne_zero k)]
        exact Matrix.isStrictlyLower_pow_of_pos
          ((hM.1.map Complex.ofReal_zero).add ((hM.2.map Complex.ofReal_zero).smul (-1)))
          (Nat.succ_pos k) i lastIdx (Fin.le_def.mpr (by dsimp [lastIdx]; omega))
    rw [Finset.sum_congr rfl hpow, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  have hlast : M.internalStabilityVec (-1) lastIdx = -1 := by
    rw [M.internalStabilityVec_apply]
    simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [M, factorizedModifiedTableau_def, factorizedModifiedTableauOf, hne0, lastIdx]
  have hsum_ge := Finset.single_le_sum (f := fun j : Fin (1 + rReal.length + 2 * rPairs.length) ↦
      if 0 < j.1 then ‖M.internalStabilityVec (-1) j‖ else 0)
    (fun j _ ↦ by split_ifs <;> simp [norm_nonneg]) (Finset.mem_univ lastIdx)
  simp only [show 0 < lastIdx.1 by dsimp [lastIdx]; exact hlen, ↓reduceIte, hlast, norm_neg,
    norm_one] at hsum_ge
  change 1 < internalAmpSum M (-1); rw [internalAmpSum_def]; linarith

private lemma factorized_witness_summary {rReal : List ℝ} {rPairs : List ℂ}
    (hR : ∀ r ∈ rReal, r ≠ 0) (hP : ∀ w ∈ rPairs, w ≠ 0) (hne : rReal ≠ [] ∨ rPairs ≠ [])
    (hord : -((pseudoExtremaFromLists rReal rPairs).map Inv.inv).sum = 1 / 2)
    (hneg1 : (-1 : ℂ) ∈ stabilityRegionPoly
      (stabilityPoly (factorizedModifiedTableau rReal rPairs).toButcherTableau)) :
    let M := factorizedModifiedTableau rReal rPairs
    let P := stabilityPoly M.toButcherTableau
    M.IsExplicit ∧ M.HasRowSumOne ∧ (∀ c > 0, ¬ M.HasSSPCoeff c) ∧
      M.toButcherTableau.IsOrderTwo ∧ HasExpAccuracyOrder P 2 ∧
      (∀ z : ℂ, M.toButcherTableau.stabilityFunction z =
        (factorizedStabilityPoly (pseudoExtremaFromLists rReal rPairs)).eval z) ∧
      (-1 : ℂ) ∈ stabilityRegionPoly P ∧ 1 < internalAmpSum M (-1) ∧
      1 < maxInternalAmpFactor M P ∧
      (∃ z ∈ stabilityRegionPoly P, maxInternalAmpFactor M P = internalAmpSum M z) := by
  intro M P
  have hM_exp := factorizedModifiedTableau_isExplicit rReal rPairs
  have hM_ord2 := factorizedModifiedTableau_isOrderTwo hP hord
  have hamp_gt : 1 < internalAmpSum M (-1) := internalAmpSum_neg_one_gt_one hne
  have hP_deg : 1 ≤ P.natDegree := by
    have hlen : 0 < rReal.length + 2 * rPairs.length := by
      rcases hne with h | h <;> [have := List.length_pos_of_ne_nil h;
        have := List.length_pos_of_ne_nil h] <;> omega
    dsimp only [P, M]
    rw [factorizedModifiedTableau_stabilityPoly hP, natDegree_realFactorizedStabilityPoly
      (mem_pseudoExtremaFromLists_ne_zero hR hP) (map_star_pseudoExtremaFromLists rReal rPairs),
      card_pseudoExtremaFromLists]; omega
  exact ⟨hM_exp, factorizedModifiedTableau_hasRowSumOne rReal rPairs,
    factorizedModifiedTableau_not_hasSSPCoeff hne, hM_ord2,
    (hasExpAccuracyOrder_two_stabilityPoly_iff
      (M.toButcherTableau_isExplicit hM_exp) M.toButcherTableau_isNodeConsistent).mpr hM_ord2,
    factorizedModifiedTableau_stabilityFunction hP, hneg1, hamp_gt,
    hamp_gt.trans_le (le_maxInternalAmpFactor_of_mem hM_exp hP_deg hneg1),
    exists_maxInternalAmpFactor_eq hM_exp hP_deg ⟨-1, hneg1⟩⟩

private lemma pair_inv_sum (a b : ℝ) :
    let w : ℂ := ⟨a, b⟩
    w⁻¹ + (star w)⁻¹ = ((2 * a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  intro w; apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re]; simp [w, Complex.inv_re, Complex.normSq_apply]; ring
  · rw [Complex.add_im, Complex.ofReal_im]; simp [w, Complex.inv_im, Complex.normSq_apply]; ring

private lemma pair_factor_neg_one {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    let w : ℂ := ⟨a, b⟩
    (1 - w⁻¹ * (-1)) * (1 - (star w)⁻¹ * (-1)) =
      (((a ^ 2 + b ^ 2 + 2 * a + 1) / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  intro w; apply Complex.ext
  · rw [Complex.ofReal_re]; simp [w, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    field_simp [h]; ring
  · rw [Complex.ofReal_im]; simp [w, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]; ring

/-- **Joint 5-Stage Witness (`[-1 + 3i, -6 + 2i]`)**: pure conjugate-pair rational realization
(`1/5 + 3/10 = 1/2`), proving explicitness, row-sum `1`, non-SSP for all `c > 0`, order-2
accuracy, exact polynomial equivalence, negative `beta` entries, and `1 < internalAmpSum (-1) ≤
maxInternalAmpFactor`. -/
theorem witnessFiveTwo_factorizedMethod :
    let w₁ : ℂ := -1 + 3 * Complex.I
    let w₂ : ℂ := -6 + 2 * Complex.I
    let M := factorizedModifiedTableau [] [w₁, w₂]
    let P := stabilityPoly M.toButcherTableau
    M.IsExplicit ∧ M.HasRowSumOne ∧ (∀ c > 0, ¬ M.HasSSPCoeff c) ∧
      M.toButcherTableau.IsOrderTwo ∧ HasExpAccuracyOrder P 2 ∧
      (∀ z : ℂ, M.toButcherTableau.stabilityFunction z =
        (factorizedStabilityPoly (pseudoExtremaFromLists [] [w₁, w₂])).eval z) ∧
      M.beta 2 0 < 0 ∧ (-1 : ℂ) ∈ stabilityRegionPoly P ∧
      1 < internalAmpSum M (-1) ∧ 1 < maxInternalAmpFactor M P ∧
      (∃ z ∈ stabilityRegionPoly P, maxInternalAmpFactor M P = internalAmpSum M z) := by
  intro w₁ w₂ M P
  have hw₁_eq : w₁ = ⟨-1, 3⟩ := by apply Complex.ext <;> simp [w₁]
  have hw₂_eq : w₂ = ⟨-6, 2⟩ := by apply Complex.ext <;> simp [w₂]
  have hP : ∀ w ∈ ([w₁, w₂] : List ℂ), w ≠ 0 := fun w hw ↦ by
    rcases by simpa using hw with rfl | rfl <;>
      exact fun h ↦ by have := congrArg Complex.re h; norm_num [w₁, w₂] at this
  have hord : -((pseudoExtremaFromLists [] [w₁, w₂]).map Inv.inv).sum = 1 / 2 := by
    simp only [pseudoExtremaFromLists_def, List.map_nil, Multiset.coe_nil, zero_add,
      List.map_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe,
      List.sum_cons, List.sum_nil]
    rw [show (w₁⁻¹ + (w₂⁻¹ + 0)) + ((star w₁)⁻¹ + ((star w₂)⁻¹ + 0)) =
        (w₁⁻¹ + (star w₁)⁻¹) + (w₂⁻¹ + (star w₂)⁻¹) by ring,
      show w₁⁻¹ + (star w₁)⁻¹ = (-1 / 5 : ℂ) from by
        simpa [← hw₁_eq] using (pair_inv_sum (-1) 3).trans (by norm_num),
      show w₂⁻¹ + (star w₂)⁻¹ = (-3 / 10 : ℂ) from by
        simpa [← hw₂_eq] using (pair_inv_sum (-6) 2).trans (by norm_num)]; norm_num
  have hneg1 : (-1 : ℂ) ∈ stabilityRegionPoly P := by
    rw [mem_stabilityRegionPoly_iff, eval_map_stabilityPoly
        (M.toButcherTableau_isExplicit (factorizedModifiedTableau_isExplicit [] [w₁, w₂])) (-1),
      factorizedModifiedTableau_stabilityFunction hP (-1), factorizedStabilityPoly_def,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      eval_lowerDegreePoly]
    simp only [pseudoExtremaFromLists_def, List.map_nil, Multiset.coe_nil, zero_add,
      List.map_cons, Multiset.map_add, Multiset.prod_add, Multiset.map_coe, Multiset.prod_coe,
      List.prod_cons, List.prod_nil]
    rw [show (1 - w₁⁻¹ * -1) * ((1 - w₂⁻¹ * -1) * 1) * ((1 - (star w₁)⁻¹ * -1) *
        ((1 - (star w₂)⁻¹ * -1) * 1)) = ((1 - w₁⁻¹ * -1) * (1 - (star w₁)⁻¹ * -1)) *
        ((1 - w₂⁻¹ * -1) * (1 - (star w₂)⁻¹ * -1)) by ring,
      show (1 - w₁⁻¹ * (-1)) * (1 - (star w₁)⁻¹ * (-1)) = (9 / 10 : ℂ) from by
        simpa [← hw₁_eq] using (pair_factor_neg_one (a := -1) (b := 3) (by norm_num)).trans
          (by norm_num),
      show (1 - w₂⁻¹ * (-1)) * (1 - (star w₂)⁻¹ * (-1)) = (29 / 40 : ℂ) from by
        simpa [← hw₂_eq] using (pair_factor_neg_one (a := -6) (b := 2) (by norm_num)).trans
          (by norm_num)]; norm_num
  have hbeta : M.beta 2 0 < 0 := by
    dsimp [M, factorizedModifiedTableau_def, factorizedModifiedTableauOf,
      canonicalTwoStageParams_def, Complex.normSq_apply]
    change -2 * w₁.re / (w₁.re * w₁.re + w₁.im * w₁.im) -
      (w₁.re * w₁.re + w₁.im * w₁.im)⁻¹ - 1 < 0
    simp [w₁]; norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := factorized_witness_summary
    (fun _ h ↦ by cases h) hP (Or.inr (by simp)) hord hneg1
  exact ⟨h1, h2, h3, h4, h5, h6, hbeta, h8, h9, h10, h11⟩

/-- **Joint 4-Stage Mixed Witness (`[-10]`, `[-1 + 2i]`)**: mixed real + conjugate-pair
realization (`1/10 + 2/5 = 1/2`), proving explicitness, row-sum `1`, non-SSP for all `c > 0`,
order-2 accuracy, exact polynomial equivalence, negative `beta` entry `M.beta 3 1 = -4 / 5 < 0`,
and `1 < internalAmpSum (-1) ≤ maxInternalAmpFactor`. -/
theorem witnessFourTwo_mixedNegativeBetaMethod :
    let w : ℂ := -1 + 2 * Complex.I
    let M := factorizedModifiedTableau [-10] [w]
    let P := stabilityPoly M.toButcherTableau
    M.IsExplicit ∧ M.HasRowSumOne ∧ (∀ c > 0, ¬ M.HasSSPCoeff c) ∧
      M.toButcherTableau.IsOrderTwo ∧ HasExpAccuracyOrder P 2 ∧
      (∀ z : ℂ, M.toButcherTableau.stabilityFunction z =
        (factorizedStabilityPoly (pseudoExtremaFromLists [-10] [w])).eval z) ∧
      M.beta 3 1 < 0 ∧ (-1 : ℂ) ∈ stabilityRegionPoly P ∧
      1 < internalAmpSum M (-1) ∧ 1 < maxInternalAmpFactor M P ∧
      (∃ z ∈ stabilityRegionPoly P, maxInternalAmpFactor M P = internalAmpSum M z) := by
  intro w M P
  have hw_eq : w = ⟨-1, 2⟩ := by apply Complex.ext <;> simp [w]
  have hP : ∀ u ∈ ([w] : List ℂ), u ≠ 0 := fun u hu ↦ by
    rw [List.mem_singleton] at hu; subst hu
    exact fun h ↦ by have := congrArg Complex.re h; norm_num [w] at this
  have hord : -((pseudoExtremaFromLists [-10] [w]).map Inv.inv).sum = 1 / 2 := by
    simp only [pseudoExtremaFromLists_def, List.map_cons, List.map_nil, Multiset.map_add,
      Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe, List.sum_cons, List.sum_nil]
    push_cast; rw [show ((-10 : ℂ)⁻¹ + 0 + (w⁻¹ + 0) + ((star w)⁻¹ + 0)) =
      (-10 : ℂ)⁻¹ + (w⁻¹ + (star w)⁻¹) by ring, show w⁻¹ + (star w)⁻¹ = (-2 / 5 : ℂ) from by
        simpa [← hw_eq] using (pair_inv_sum (-1) 2).trans (by norm_num)]; norm_num
  have hneg1 : (-1 : ℂ) ∈ stabilityRegionPoly P := by
    rw [mem_stabilityRegionPoly_iff, eval_map_stabilityPoly
        (M.toButcherTableau_isExplicit (factorizedModifiedTableau_isExplicit [-10] [w])) (-1),
      factorizedModifiedTableau_stabilityFunction hP (-1), factorizedStabilityPoly_def,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      eval_lowerDegreePoly]
    simp only [pseudoExtremaFromLists_def, List.map_cons, List.map_nil, Multiset.map_add,
      Multiset.prod_add, Multiset.map_coe, Multiset.prod_coe, List.prod_cons, List.prod_nil]
    push_cast; rw [show (1 - (-10 : ℂ)⁻¹ * -1) * 1 * ((1 - w⁻¹ * -1) * 1) *
      ((1 - (star w)⁻¹ * -1) * 1) = (1 - (-10 : ℂ)⁻¹ * -1) *
      ((1 - w⁻¹ * -1) * (1 - (star w)⁻¹ * -1)) by ring,
      show (1 - w⁻¹ * (-1)) * (1 - (star w)⁻¹ * (-1)) = (4 / 5 : ℂ) from by
        simpa [← hw_eq] using (pair_factor_neg_one (a := -1) (b := 2) (by norm_num)).trans
          (by norm_num)]; norm_num
  have hbeta : M.beta 3 1 < 0 := by
    simp [M, factorizedModifiedTableau_def, factorizedModifiedTableauOf,
      canonicalTwoStageParams_def, Complex.normSq_apply, w]; norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ := factorized_witness_summary
    (fun r hr ↦ by rw [List.mem_singleton] at hr; subst hr; norm_num) hP
    (Or.inl (by simp)) hord hneg1
  exact ⟨h1, h2, h3, h4, h5, h6, hbeta, h8, h9, h10, h11⟩

end ErrataAndWitnesses

end NumericalAnalysis

end Papers.arxiv_2402_12140
