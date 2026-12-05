module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Existence
   of solutions for a class of integro-differential equations with the logarithmic Laplacian and
   transport", arXiv:2404.09019, https://arxiv.org/abs/2404.09019, DOI:
   https://doi.org/10.1007/s44007-024-00129-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09019/README.md.
-/

public import Papers.arxiv_2404_09019.PerturbedExistence

/-!
# Derivative Continuity of Solutions and Intended-Domain Witness (`arXiv:2404.09019`)

This module formalizes Section 3 (including Theorem 4, equations `(1.15)`–`(1.16)`, and the
intermediate resolvent and contraction-stability inequalities) of Chen and Vougalter
(`arXiv:2404.09019`), together with a concrete intended-domain joint witness on $L^2(\mathbb{R})$:

1. **Lipschitz continuity of the cumulative solution with respect to $g'$**: angular Fourier and
   $L^2(\mathbb{R})$ resolvent bounds for $t_{g_1} v - t_{g_2} v$, the contraction stability step
   $(1 - \sigma) \|u_{p,1} - u_{p,2}\|_{L^2} \le \|t_{g_1} u_{p,2} - t_{g_2} u_{p,2}\|_{L^2}$,
   and the quantitative Lipschitz estimate on both `perturbedSolution` and `cumulativeSolution` in
   terms of $\|g_1' - g_2'\|_{L^\infty(\mathbb{R})}$.
2. **Concrete intended-domain joint non-vacuity witness**: indicator functions
   $\mathbf{1}_{[0, 1]} \in L^2(\mathbb{R})$ and $\mathbf{1}_{[0, 1]} \in L^1(\mathbb{R})$ paired
   with $a = 0$, $b = 1$, $\rho = 1$, $M = 1$, $g_1 = \sin$, and $g_2 = \frac{1}{2}\sin$, jointly
   inhabiting all hypotheses of the linear, contraction, nonlinear solvability, and derivative
   continuity theorems with $g_1' \ne g_2'$ in $L^\infty(\mathbb{R})$.

## Main declarations

* `Papers.arxiv_2404_09019.ae_norm_bochnerPlancherelEquivReal_auxSolutionOp_sub_le`,
  `Papers.arxiv_2404_09019.norm_auxSolutionOp_sub_of_nonlinearity_le`,
  `Papers.arxiv_2404_09019.one_sub_contractionFactor_mul_norm_perturbedSolution_sub_le`,
  `Papers.arxiv_2404_09019.norm_perturbedSolution_sub_le`,
  `Papers.arxiv_2404_09019.norm_cumulativeSolution_sub_le`.
* `Papers.arxiv_2404_09019.unitIntervalIndicatorL2`,
  `Papers.arxiv_2404_09019.unitIntervalIndicatorL1`,
  `Papers.arxiv_2404_09019.exists_intendedDomain_joint_witness`.

## Source correspondence

* `main.tex`:
  * Theorem 4, and Section 3 (`\label{up12}`, lines 368–389 and 568–660):
    `ae_norm_bochnerPlancherelEquivReal_auxSolutionOp_sub_le`,
    `norm_auxSolutionOp_sub_of_nonlinearity_le`,
    `one_sub_contractionFactor_mul_norm_perturbedSolution_sub_le`,
    `norm_perturbedSolution_sub_le`, `norm_cumulativeSolution_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09019

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

/-! ### 1. Continuity of the Resulting Solution with Respect to $g'$ -/

/-- Pointwise almost-everywhere angular Fourier bound for $t_{g_1} v - t_{g_2} v$ under
`Lp.bochnerPlancherelEquivReal ℂ`:
$|\widehat{t_{g_1} v}(p) - \widehat{t_{g_2} v}(p)| \le \varepsilon (\|\mathcal{K}\|_{L^1} / C_{a,b})
|\widehat{g_1(u_0 + v)}(p) - \widehat{g_2(u_0 + v)}(p)|$ almost everywhere on $\mathbb{R}$. -/
theorem ae_norm_bochnerPlancherelEquivReal_auxSolutionOp_sub_le (a b : ℝ) (hb : b ≠ 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
    {M : ℝ} {g₁ g₂ : ℝ → ℝ} (hg₁ : IsAdmissibleNonlinearity M g₁)
    (hg₂ : IsAdmissibleNonlinearity M g₂) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      ‖(Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume
          (auxSolutionOp a b hb ε u₀ K hg₁ v - auxSolutionOp a b hb ε u₀ K hg₂ v)) : ℝ → ℂ) p‖ ≤
        ε * (‖K‖ / driftLogLowerBound a b) *
          ‖(Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume
              (nemytskiiL2 hg₁ (u₀ + v) - nemytskiiL2 hg₂ (u₀ + v))) : ℝ → ℂ) p‖ := by
  set U := Lp.bochnerPlancherelEquivReal ℂ
  set diffG := nemytskiiL2 hg₁ (u₀ + v) - nemytskiiL2 hg₂ (u₀ + v)
  set conv := TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume diffG
  have hsmul : U (Lp.ofRealL2CLM volume
        (auxSolutionOp a b hb ε u₀ K hg₁ v - auxSolutionOp a b hb ε u₀ K hg₂ v)) =
      (ε : ℂ) • U (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv)) := by
    rw [auxSolutionOp_sub_eq a b hb ε K hg₁ hg₂ u₀ v v, (Lp.ofRealL2CLM volume).map_smul,
      show ε • Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv) =
        (ε : ℂ) • Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv) from rfl,
      U.map_smul]
  rw [hsmul]
  filter_upwards [Lp.coeFn_smul (ε : ℂ)
      (U (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv))),
    ae_norm_bochnerPlancherelEquivReal_driftLogInverseCLM_convolutionLp_le hb K diffG]
    with p hsm hbd
  rw [hsm, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hbd hε0

/-- Nonlinearity-difference resolvent estimate:
$\|t_{g_1} v - t_{g_2} v\|_{L^2} \le \varepsilon (\|\mathcal{K}\|_{L^1} / C_{a,b})
\|g_1(u_0 + v) - g_2(u_0 + v)\|_{L^2}$. -/
theorem norm_auxSolutionOp_sub_of_nonlinearity_le (a b : ℝ) (hb : b ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε)
    (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ)) {M : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsAdmissibleNonlinearity M g₁) (hg₂ : IsAdmissibleNonlinearity M g₂)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖auxSolutionOp a b hb ε u₀ K hg₁ v - auxSolutionOp a b hb ε u₀ K hg₂ v‖ ≤
      ε * (‖K‖ / driftLogLowerBound a b) *
        ‖nemytskiiL2 hg₁ (u₀ + v) - nemytskiiL2 hg₂ (u₀ + v)‖ := by
  rw [auxSolutionOp_sub_eq a b hb ε K hg₁ hg₂ u₀ v v, norm_smul, Real.norm_of_nonneg hε0,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_driftLogInverseCLM_convolutionLp_le hb K _) hε0

section ContinuityInDerivative
variable (a b : ℝ) (hb : b ≠ 0) {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0)
  {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0) {ρ : ℝ} (hρ1 : ρ ≤ 1) {M : ℝ} {g₁ g₂ : ℝ → ℝ}
  (hg₁ : IsAdmissibleNonlinearity M g₁) (hg₂ : IsAdmissibleNonlinearity M g₂) {ε : ℝ} (hε0 : 0 < ε)
  (hε : ε ≤ ρ * driftLogLowerBound a b / (M * ‖K‖ * (‖driftLogLinearSolution a b hb f‖ + 1)))

/-- Contraction resolvent step:
$(1 - \sigma) \|u_{p,1} - u_{p,2}\|_{L^2(\mathbb{R})} \le
\|t_{g_1} u_{p,2} - t_{g_2} u_{p,2}\|_{L^2(\mathbb{R})}$. -/
theorem one_sub_contractionFactor_mul_norm_perturbedSolution_sub_le :
    (1 - driftLogContractionFactor a b ε M K) *
        ‖(perturbedSolution a b hb hf hK hρ1 hg₁ hε0 hε : Lp ℝ 2 (volume : Measure ℝ)) -
          (perturbedSolution a b hb hf hK hρ1 hg₂ hε0 hε : Lp ℝ 2 (volume : Measure ℝ))‖ ≤
      ‖auxSolutionOp a b hb ε (driftLogLinearSolution a b hb f) K hg₁
          (perturbedSolution a b hb hf hK hρ1 hg₂ hε0 hε : Lp ℝ 2 (volume : Measure ℝ)) -
        auxSolutionOp a b hb ε (driftLogLinearSolution a b hb f) K hg₂
          (perturbedSolution a b hb hf hK hρ1 hg₂ hε0 hε : Lp ℝ 2 (volume : Measure ℝ))‖ := by
  set u₀ := driftLogLinearSolution a b hb f
  set u₁ := (perturbedSolution a b hb hf hK hρ1 hg₁ hε0 hε : Lp ℝ 2 (volume : Measure ℝ))
  set u₂ := (perturbedSolution a b hb hf hK hρ1 hg₂ hε0 hε : Lp ℝ 2 (volume : Measure ℝ))
  have hfp₁ : auxSolutionOp a b hb ε u₀ K hg₁ u₁ = u₁ := by
    simpa only [coe_auxBallMap] using
      congrArg Subtype.val (isFixedPt_perturbedSolution a b hb hf hK hρ1 hg₁ hε0 hε)
  have hfp₂ : auxSolutionOp a b hb ε u₀ K hg₂ u₂ = u₂ := by
    simpa only [coe_auxBallMap] using
      congrArg Subtype.val (isFixedPt_perturbedSolution a b hb hf hK hρ1 hg₂ hε0 hε)
  have htri : ‖u₁ - u₂‖ ≤ ‖auxSolutionOp a b hb ε u₀ K hg₁ u₁ -
        auxSolutionOp a b hb ε u₀ K hg₁ u₂‖ +
      ‖auxSolutionOp a b hb ε u₀ K hg₁ u₂ - auxSolutionOp a b hb ε u₀ K hg₂ u₂‖ :=
    calc ‖u₁ - u₂‖
        = ‖auxSolutionOp a b hb ε u₀ K hg₁ u₁ - auxSolutionOp a b hb ε u₀ K hg₂ u₂‖ := by
          rw [hfp₁, hfp₂]
      _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (auxSolutionOp a b hb ε u₀ K hg₁ u₂) _
  linarith [norm_auxSolutionOp_sub_le a b hb hε0.le u₀ K hg₁ u₁ u₂]

/-- Lipschitz stability bound on `perturbedSolution` with respect to $g_1' - g_2' \in L^\infty$:
$\|u_{p,1} - u_{p,2}\|_{L^2} \le \frac{\varepsilon}{1 - \sigma}
\frac{\|\mathcal{K}\|_{L^1}}{C_{a,b}} (\|u_0\|_{L^2} + 1) \|g_1' - g_2'\|_{L^\infty}$. -/
theorem norm_perturbedSolution_sub_le :
    ‖(perturbedSolution a b hb hf hK hρ1 hg₁ hε0 hε : Lp ℝ 2 (volume : Measure ℝ)) -
        (perturbedSolution a b hb hf hK hρ1 hg₂ hε0 hε : Lp ℝ 2 (volume : Measure ℝ))‖ ≤
      (ε / (1 - driftLogContractionFactor a b ε M K)) * (‖K‖ / driftLogLowerBound a b) *
        (‖driftLogLinearSolution a b hb f‖ + 1) * ‖hg₁.derivLp - hg₂.derivLp‖ := by
  set u₀ := driftLogLinearSolution a b hb f
  set u₂ := perturbedSolution a b hb hf hK hρ1 hg₂ hε0 hε
  set σ := driftLogContractionFactor a b ε M K
  have h1σ : 0 < 1 - σ := sub_pos.mpr (driftLogContractionFactor_lt_one hb hf hK hρ1 hg₁ hε)
  have hprod : (1 - σ) *
      ‖(perturbedSolution a b hb hf hK hρ1 hg₁ hε0 hε : Lp ℝ 2 (volume : Measure ℝ)) - u₂.1‖ ≤
      ε * (‖K‖ / driftLogLowerBound a b) * (‖hg₁.derivLp - hg₂.derivLp‖ * (‖u₀‖ + 1)) :=
    (one_sub_contractionFactor_mul_norm_perturbedSolution_sub_le
      a b hb hf hK hρ1 hg₁ hg₂ hε0 hε).trans <|
      (norm_auxSolutionOp_sub_of_nonlinearity_le a b hb hε0.le u₀ K hg₁ hg₂ u₂.1).trans <|
        mul_le_mul_of_nonneg_left
          (norm_nemytskiiL2_sub_le_norm_derivLp_sub hg₁ hg₂ hρ1 u₀ u₂.1 u₂.2)
          (mul_nonneg hε0.le (div_nonneg (norm_nonneg K) (driftLogLowerBound_pos hb).le))
  rw [mul_comm (1 - σ), ← le_div_iff₀ h1σ] at hprod
  exact hprod.trans_eq (by ring)

/-- Lipschitz continuity of the cumulative solution $u_j = u_0 + u_{p,j}$ in $L^2(\mathbb{R})$
with respect to the derivative $g_j'$ in $L^\infty(\mathbb{R})$. -/
theorem norm_cumulativeSolution_sub_le :
    ‖cumulativeSolution a b hb hf hK hρ1 hg₁ hε0 hε -
        cumulativeSolution a b hb hf hK hρ1 hg₂ hε0 hε‖ ≤
      (ε / (1 - driftLogContractionFactor a b ε M K)) * (‖K‖ / driftLogLowerBound a b) *
        (‖driftLogLinearSolution a b hb f‖ + 1) * ‖hg₁.derivLp - hg₂.derivLp‖ := by
  rw [cumulativeSolution_def, cumulativeSolution_def, add_sub_add_left_eq_sub]
  exact norm_perturbedSolution_sub_le a b hb hf hK hρ1 hg₁ hg₂ hε0 hε
end ContinuityInDerivative

/-! ### 2. Concrete Intended-Domain Joint Non-Vacuity Witness -/

/-- Concrete nontrivial source term $\mathbf{1}_{[0, 1]} \in L^2(\mathbb{R})$. -/
def unitIntervalIndicatorL2 : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℝ)

/-- Definitional unfolding of `unitIntervalIndicatorL2`. -/
theorem unitIntervalIndicatorL2_def : unitIntervalIndicatorL2 =
    indicatorConstLp 2 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℝ) := by rfl

/-- A.e. representative `(unitIntervalIndicatorL2 : ℝ → ℝ) = Set.indicator [0, 1] 1`. -/
theorem coeFn_unitIntervalIndicatorL2 :
    (unitIntervalIndicatorL2 : ℝ → ℝ) =ᵐ[volume] Set.indicator (Set.Icc (0 : ℝ) 1) 1 :=
  unitIntervalIndicatorL2_def ▸ indicatorConstLp_coeFn

/-- Exact $L^2(\mathbb{R})$ norm $\|\mathbf{1}_{[0, 1]}\|_{L^2(\mathbb{R})} = 1$. -/
@[simp] theorem norm_unitIntervalIndicatorL2 : ‖unitIntervalIndicatorL2‖ = 1 := by
  rw [unitIntervalIndicatorL2_def, norm_indicatorConstLp (by norm_num) (by simp),
    Measure.real_def, Real.volume_Icc]; norm_num

/-- `unitIntervalIndicatorL2` is nonzero in $L^2(\mathbb{R})$. -/
theorem unitIntervalIndicatorL2_ne_zero : unitIntervalIndicatorL2 ≠ 0 :=
  fun h ↦ by simpa using congrArg norm h

/-- Concrete nontrivial convolution kernel $\mathbf{1}_{[0, 1]} \in L^1(\mathbb{R})$. -/
def unitIntervalIndicatorL1 : Lp ℝ 1 (volume : Measure ℝ) :=
  indicatorConstLp 1 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℝ)

/-- Definitional unfolding of `unitIntervalIndicatorL1`. -/
theorem unitIntervalIndicatorL1_def : unitIntervalIndicatorL1 =
    indicatorConstLp 1 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℝ) := by rfl

/-- A.e. representative `(unitIntervalIndicatorL1 : ℝ → ℝ) = Set.indicator [0, 1] 1`. -/
theorem coeFn_unitIntervalIndicatorL1 :
    (unitIntervalIndicatorL1 : ℝ → ℝ) =ᵐ[volume] Set.indicator (Set.Icc (0 : ℝ) 1) 1 :=
  unitIntervalIndicatorL1_def ▸ indicatorConstLp_coeFn

/-- Exact $L^1(\mathbb{R})$ norm $\|\mathbf{1}_{[0, 1]}\|_{L^1(\mathbb{R})} = 1$. -/
@[simp] theorem norm_unitIntervalIndicatorL1 : ‖unitIntervalIndicatorL1‖ = 1 := by
  rw [unitIntervalIndicatorL1_def, norm_indicatorConstLp (by norm_num) (by simp),
    Measure.real_def, Real.volume_Icc]; norm_num

/-- `unitIntervalIndicatorL1` is nonzero in $L^1(\mathbb{R})$. -/
theorem unitIntervalIndicatorL1_ne_zero : unitIntervalIndicatorL1 ≠ 0 :=
  fun h ↦ by simpa using congrArg norm h

/-- Concrete joint witness on $L^2(\mathbb{R})$: for $a = 0$, $b = 1$, $\rho = 1$, $M = 1$,
$f = \mathbf{1}_{[0, 1]} \in L^2(\mathbb{R})$, $\mathcal{K} = \mathbf{1}_{[0, 1]} \in
L^1(\mathbb{R})$, $g_1 = \sin$, and $g_2 = \frac{1}{2}\sin$, there exists $\varepsilon > 0$ within
the admissible contraction bound such that unique nontrivial linear solvability, strict
contraction on $B_1$, nontriviality and solvability of the cumulative solutions, and the
$L^\infty$-derivative Lipschitz continuity bound hold simultaneously with $g_1' \ne g_2'$. -/
theorem exists_intendedDomain_joint_witness :
    ∃ (ε : ℝ) (hε0 : 0 < ε)
      (hε : ε ≤ (1 : ℝ) * driftLogLowerBound 0 1 / ((1 : ℝ) * ‖unitIntervalIndicatorL1‖ *
        (‖driftLogLinearSolution 0 1 one_ne_zero unitIntervalIndicatorL2‖ + 1))),
      (∃! u : (driftLogLaplacian 0 1).domain, driftLogLaplacian 0 1 u = unitIntervalIndicatorL2 ∧
        (u : Lp ℝ 2 (volume : Measure ℝ)) ≠ 0) ∧
      isAdmissibleNonlinearity_sin.derivLp ≠ isAdmissibleNonlinearity_half_sin.derivLp ∧
      ContractingWith ⟨driftLogContractionFactor 0 1 ε 1 unitIntervalIndicatorL1,
          driftLogContractionFactor_nonneg one_ne_zero hε0.le
            isAdmissibleNonlinearity_sin unitIntervalIndicatorL1⟩
        (auxBallMap 0 1 one_ne_zero unitIntervalIndicatorL2
          unitIntervalIndicatorL1_ne_zero le_rfl isAdmissibleNonlinearity_sin hε0.le hε) ∧
      SolvesMainIntegroDiffEq 0 1 ε unitIntervalIndicatorL2 unitIntervalIndicatorL1
        isAdmissibleNonlinearity_sin (cumulativeSolution 0 1 one_ne_zero
          unitIntervalIndicatorL2_ne_zero unitIntervalIndicatorL1_ne_zero le_rfl
          isAdmissibleNonlinearity_sin hε0 hε) ∧
      SolvesMainIntegroDiffEq 0 1 ε unitIntervalIndicatorL2 unitIntervalIndicatorL1
        isAdmissibleNonlinearity_half_sin (cumulativeSolution 0 1 one_ne_zero
          unitIntervalIndicatorL2_ne_zero unitIntervalIndicatorL1_ne_zero le_rfl
          isAdmissibleNonlinearity_half_sin hε0 hε) ∧
      cumulativeSolution 0 1 one_ne_zero unitIntervalIndicatorL2_ne_zero
        unitIntervalIndicatorL1_ne_zero le_rfl isAdmissibleNonlinearity_sin hε0 hε ≠ 0 ∧
      ‖cumulativeSolution 0 1 one_ne_zero unitIntervalIndicatorL2_ne_zero
          unitIntervalIndicatorL1_ne_zero le_rfl isAdmissibleNonlinearity_sin hε0 hε -
        cumulativeSolution 0 1 one_ne_zero unitIntervalIndicatorL2_ne_zero
          unitIntervalIndicatorL1_ne_zero le_rfl isAdmissibleNonlinearity_half_sin hε0 hε‖ ≤
        (ε / (1 - driftLogContractionFactor 0 1 ε 1 unitIntervalIndicatorL1)) *
          (‖unitIntervalIndicatorL1‖ / driftLogLowerBound 0 1) *
          (‖driftLogLinearSolution 0 1 one_ne_zero unitIntervalIndicatorL2‖ + 1) *
          ‖isAdmissibleNonlinearity_sin.derivLp - isAdmissibleNonlinearity_half_sin.derivLp‖ := by
  let hf := unitIntervalIndicatorL2_ne_zero; let hK := unitIntervalIndicatorL1_ne_zero
  let hg₁ := isAdmissibleNonlinearity_sin; let hg₂ := isAdmissibleNonlinearity_half_sin
  set εMax : ℝ := (1 : ℝ) * driftLogLowerBound 0 1 / ((1 : ℝ) * ‖unitIntervalIndicatorL1‖ *
    (‖driftLogLinearSolution 0 1 one_ne_zero unitIntervalIndicatorL2‖ + 1))
  have hpos : 0 < εMax := div_pos (mul_pos zero_lt_one (driftLogLowerBound_pos one_ne_zero))
    (mul_pos (mul_pos zero_lt_one (norm_pos_iff.mpr hK))
      (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one))
  have hε0 := half_pos hpos; have hε := half_le_self hpos.le
  exact ⟨εMax / 2, hε0, hε, existsUnique_ne_zero_driftLogLaplacian_eq one_ne_zero hf,
    derivLp_sin_ne_derivLp_half_sin,
    contractingWith_auxBallMap 0 1 one_ne_zero hf hK le_rfl hg₁ hε0 hε,
    solvesMainIntegroDiffEq_cumulativeSolution 0 1 one_ne_zero hf hK le_rfl hg₁ hε0 hε,
    solvesMainIntegroDiffEq_cumulativeSolution 0 1 one_ne_zero hf hK le_rfl hg₂ hε0 hε,
    cumulativeSolution_ne_zero 0 1 one_ne_zero hf hK le_rfl hg₁ hε0 hε,
    norm_cumulativeSolution_sub_le 0 1 one_ne_zero hf hK le_rfl hg₁ hg₂ hε0 hε⟩

end Papers.arxiv_2404_09019

end
