module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.LimitedMemoryBFGS
public import Papers.arxiv_2409_16971.DualSSN
public import Papers.arxiv_2409_16971.LogisticRegression

/-!
# Dual Semismooth Newton Algorithm and Fast Compact L-BFGS Woodbury Implementation

Formalizes Algorithm 3 (`\label{algo: ssn}`, `\eqref{SSN_LS}`, lines 1154–1203), Section 5.2
(`\label{sec: ssn-implement}`, `\eqref{B_alpha}`, `\eqref{entries}`, `\eqref{eq: 3rd-computation}`,
`\eqref{eq: K-bar-topright}`, line 1352, lines 1205–1361), and Assumption 5.4
(`\label{ass: assumption2}`, lines 1223–1230) for `ℓ₁` regularization in Song–Wang–Yuan–Yue
(`arXiv:2409.16971`, compiled source `main_v27.tex`), under standard Lean axioms.

## Main declarations

* **Algorithm 3**: `ssnPrimal`, `ssnAux`, `ssnGrad`, `hasGradientAt_dualLambda_eq_ssnGrad`,
  `ssnSystemMatrix`, `posDef_ssnSystemMatrix`, `isUnit_ssnSystemMatrix`, `ssnDirection`,
  `inner_ssnGrad_ssnDirection_nonpos`, `inner_ssnGrad_ssnDirection_neg_of_ne_zero`,
  `ssnLineSearchDenom`, `ssnLineSearchDenom_pos`, `ssnLineSearchStep`, `ssnLineSearch`,
  `ssnStep`, `ssnIter`, `ssnDirection_eq_zero_iff_ssnGrad_eq_zero`,
  `ssnStep_eq_self_of_ssnGrad_eq_zero`, `ssnGrad_eq_zero_iff_isMinOn_dualLambda`,
  `ssnGrad_eq_zero_iff_isMinOn_subproblemObj`.
* **Section 5.2 fast Woodbury implementation & auxiliary outer products**:
  `repairedAlphaBar_le_sigma0`, `ssnShiftedFactorization`, `ssnFastPrimal_eq`,
  `ssnAuxOuter`, `lbfgsMatS_transpose_mul_lbfgsMatY_eq_sum_ssnAuxOuter`,
  `lbfgsCompactU_transpose_mul_self`, `ssnAuxOuter_snoc`, `ssnAuxOuter_tail_snoc`,
  `ssnActiveSet`, `ssnDiagMatrix`, `isUnit_ssnDiagInv`, `ssnDiagMatrix_eq_diagonal_maskWeight`,
  `ssnFastDirection_eq`, `ssnActiveBlock_topRight`, `ssnActiveBlock_topLeft`,
  `ssnActiveBlock_bottomRight`, `lbfgsCompactU_transpose_mul_ssnDiagMatrix_mul_lbfgsCompactU`.
* **Assumption 5.4 for `ℓ₁`**: `softThresholdGenJacobian`,
  `hasDiagZeroOneGenJacobian_softThreshold`, `hasFDerivAt_softThreshold_eq_genJacobian`,
  `hasFDerivAt_proximalMap_l1Regularizer`, `hasFDerivAt_ssnGrad_l1Regularizer`.
-/

@[expose] public section

noncomputable section

open Matrix PaperLib.Optimization.FirstOrder Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_16971

/-! ### Private linear-algebra helpers -/

section Helpers

private lemma inner_toEuclideanLin_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma toEuclideanLin_mul_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
  let _ : Invertible M := hM.isUnit.invertible
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec,
    Matrix.mul_inv_of_invertible, one_mulVec]

private lemma posDef_add_posSemidef {ι : Type*} [Finite ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.add hB.isHermitian) fun x hx ↦ ?_
  rw [add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hx) (hB.dotProduct_mulVec_nonneg x)

private lemma posSemidef_of_hasDiagZeroOne {ι : Type*} [Finite ι]
    {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hD : HasDiagZeroOneGenJacobian D_θ)
    (u : EuclideanSpace ℝ ι) : (D_θ u).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  have hdiag : D_θ u = Matrix.diagonal (fun i ↦ D_θ u i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [(hD u).1 i j hij, Matrix.diagonal_apply_ne _ hij]
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun i ↦ by rcases (hD u).2 i with h | h <;> simp [h]

end Helpers

/-! ### 1. Dual Semismooth Newton Algorithm, Descent, Line Search, and Stationarity -/

section Algorithm

variable {ι : Type*} [Fintype ι]

/-- Auxiliary proximal iterate `z_j = prox_{α⁻¹ θ}(-(α⁻¹ • λ_j))`. -/
def ssnAux (α : ℝ) (θ : EuclideanSpace ℝ ι → EReal) (lam : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam))

/-- Defining formula for `ssnAux`. -/
theorem ssnAux_def (α : ℝ) (θ : EuclideanSpace ℝ ι → EReal) (lam : EuclideanSpace ℝ ι) :
    ssnAux α θ lam = TauCeti.proximalMap θ (Real.toNNReal α⁻¹) (-(α⁻¹ • lam)) := rfl

variable [DecidableEq ι]

/-- Primal recovery iterate `x_j = (B - α • 1)⁻¹ (λ_j - g)`. -/
def ssnPrimal (B : Matrix ι ι ℝ) (α : ℝ) (g lam : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (B - α • 1)⁻¹.toEuclideanLin (lam - g)

/-- Defining formula for `ssnPrimal`. -/
theorem ssnPrimal_def (B : Matrix ι ι ℝ) (α : ℝ) (g lam : EuclideanSpace ℝ ι) :
    ssnPrimal B α g lam = (B - α • 1)⁻¹.toEuclideanLin (lam - g) := rfl

/-- Dual gradient vector `∇Λ(λ_j) = x_j - z_j`. -/
def ssnGrad (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (lam : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ssnPrimal B α g lam - ssnAux α θ lam

/-- Defining formula for `ssnGrad`. -/
theorem ssnGrad_def (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (lam : EuclideanSpace ℝ ι) :
    ssnGrad B α g θ lam = ssnPrimal B α g lam - ssnAux α θ lam := rfl

/-- The dual objective `dualLambda` has exact gradient `ssnGrad B α g θ lam` at `lam`. -/
theorem hasGradientAt_dualLambda_eq_ssnGrad {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (lam : EuclideanSpace ℝ ι) :
    HasGradientAt (dualLambda B α g θ) (ssnGrad B α g θ lam) lam :=
  hasGradientAt_dualLambda hBα hα g hθ hconv hlsc lam

/-- Semismooth Newton linear-system matrix `B_α⁻¹ + α⁻¹ D_θ(-(α⁻¹ • λ))`. -/
def ssnSystemMatrix (B : Matrix ι ι ℝ) (α : ℝ) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (lam : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (B - α • 1)⁻¹ + α⁻¹ • D_θ (-(α⁻¹ • lam))

/-- Defining formula for `ssnSystemMatrix`. -/
theorem ssnSystemMatrix_def (B : Matrix ι ι ℝ) (α : ℝ) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (lam : EuclideanSpace ℝ ι) :
    ssnSystemMatrix B α D_θ lam = (B - α • 1)⁻¹ + α⁻¹ • D_θ (-(α⁻¹ • lam)) := rfl

/-- Positive definiteness of `ssnSystemMatrix B α D_θ lam` when `(B - α • 1).PosDef`, `0 < α`,
and `HasDiagZeroOneGenJacobian D_θ`. -/
theorem posDef_ssnSystemMatrix {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α)
    {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hD : HasDiagZeroOneGenJacobian D_θ)
    (lam : EuclideanSpace ℝ ι) : (ssnSystemMatrix B α D_θ lam).PosDef :=
  posDef_add_posSemidef hBα.inv
    ((posSemidef_of_hasDiagZeroOne hD (-(α⁻¹ • lam))).smul (inv_pos.mpr hα).le)

/-- Invertibility of `ssnSystemMatrix B α D_θ lam`. -/
theorem isUnit_ssnSystemMatrix {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α)
    {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hD : HasDiagZeroOneGenJacobian D_θ)
    (lam : EuclideanSpace ℝ ι) : IsUnit (ssnSystemMatrix B α D_θ lam) :=
  (posDef_ssnSystemMatrix hBα hα hD lam).isUnit

/-- Dual semismooth Newton search direction `d_j = -(B_α⁻¹ + D_j)⁻¹ ∇Λ(λ_j)`. -/
def ssnDirection (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (lam : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -(ssnSystemMatrix B α D_θ lam)⁻¹.toEuclideanLin (ssnGrad B α g θ lam)

/-- Defining formula for `ssnDirection`. -/
theorem ssnDirection_def (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (lam : EuclideanSpace ℝ ι) :
    ssnDirection B α g θ D_θ lam =
      -(ssnSystemMatrix B α D_θ lam)⁻¹.toEuclideanLin (ssnGrad B α g θ lam) := rfl

/-- Nonpositivity `⟪∇Λ(λ_j), d_j⟫ ≤ 0` of the semismooth Newton direction. -/
theorem inner_ssnGrad_ssnDirection_nonpos {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : HasDiagZeroOneGenJacobian D_θ) (lam : EuclideanSpace ℝ ι) :
    ⟪ssnGrad B α g θ lam, ssnDirection B α g θ D_θ lam⟫_ℝ ≤ 0 := by
  have hM := (posDef_ssnSystemMatrix hBα hα hD lam).inv
  rw [ssnDirection, inner_neg_right, inner_toEuclideanLin_eq_dot, neg_nonpos]
  simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (ssnGrad B α g θ lam).ofLp

/-- Strict descent `⟪∇Λ(λ_j), d_j⟫ < 0` whenever `ssnGrad B α g θ lam ≠ 0`. -/
theorem inner_ssnGrad_ssnDirection_neg_of_ne_zero {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : HasDiagZeroOneGenJacobian D_θ) (lam : EuclideanSpace ℝ ι)
    (hgrad : ssnGrad B α g θ lam ≠ 0) :
    ⟪ssnGrad B α g θ lam, ssnDirection B α g θ D_θ lam⟫_ℝ < 0 := by
  have hM := (posDef_ssnSystemMatrix hBα hα hD lam).inv
  have hv : (ssnGrad B α g θ lam).ofLp ≠ 0 := fun h ↦ hgrad (by ext i; exact congr_fun h i)
  rw [ssnDirection, inner_neg_right, inner_toEuclideanLin_eq_dot, neg_lt_zero]
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv

/-- Denominator `⟪d, B_α⁻¹ d⟫ + α⁻¹ * ⟪d, D_θ(-(α⁻¹ • (λ + ρ d))) d⟫` of the 1D semismooth
Newton line search. -/
def ssnLineSearchDenom (B : Matrix ι ι ℝ) (α : ℝ) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (lam d : EuclideanSpace ℝ ι) (ρ : ℝ) : ℝ :=
  ⟪d, (B - α • 1)⁻¹.toEuclideanLin d⟫_ℝ +
    α⁻¹ * ⟪d, (D_θ (-(α⁻¹ • (lam + ρ • d)))).toEuclideanLin d⟫_ℝ

/-- Defining formula for `ssnLineSearchDenom`. -/
theorem ssnLineSearchDenom_def (B : Matrix ι ι ℝ) (α : ℝ)
    (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (lam d : EuclideanSpace ℝ ι) (ρ : ℝ) :
    ssnLineSearchDenom B α D_θ lam d ρ =
      ⟪d, (B - α • 1)⁻¹.toEuclideanLin d⟫_ℝ +
        α⁻¹ * ⟪d, (D_θ (-(α⁻¹ • (lam + ρ • d)))).toEuclideanLin d⟫_ℝ := rfl

/-- Strict positivity of `ssnLineSearchDenom` for every nonzero direction `d`. -/
theorem ssnLineSearchDenom_pos {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α)
    {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hD : HasDiagZeroOneGenJacobian D_θ)
    (lam : EuclideanSpace ℝ ι) {d : EuclideanSpace ℝ ι} (hd : d ≠ 0) (ρ : ℝ) :
    0 < ssnLineSearchDenom B α D_θ lam d ρ := by
  have hM := posDef_ssnSystemMatrix hBα hα hD (lam + ρ • d)
  have hd' : d.ofLp ≠ 0 := fun h ↦ hd (by ext i; exact congr_fun h i)
  have heq : ssnLineSearchDenom B α D_θ lam d ρ =
      d.ofLp ⬝ᵥ (ssnSystemMatrix B α D_θ (lam + ρ • d) *ᵥ d.ofLp) := by
    rw [ssnLineSearchDenom, inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot,
      ssnSystemMatrix, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [heq]
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hd'

/-- One 1D semismooth Newton line-search step for minimizing `ρ ↦ Λ(λ + ρ d)`. -/
def ssnLineSearchStep (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (lam d : EuclideanSpace ℝ ι) (ρ : ℝ) : ℝ :=
  ρ - (⟪d, (B - α • 1)⁻¹.toEuclideanLin (lam - g)⟫_ℝ +
    ρ * ⟪d, (B - α • 1)⁻¹.toEuclideanLin d⟫_ℝ -
    ⟪d, ssnAux α θ (lam + ρ • d)⟫_ℝ) / ssnLineSearchDenom B α D_θ lam d ρ

/-- Defining formula for `ssnLineSearchStep`. -/
theorem ssnLineSearchStep_def (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (lam d : EuclideanSpace ℝ ι) (ρ : ℝ) :
    ssnLineSearchStep B α g θ D_θ lam d ρ =
      ρ - (⟪d, (B - α • 1)⁻¹.toEuclideanLin (lam - g)⟫_ℝ +
        ρ * ⟪d, (B - α • 1)⁻¹.toEuclideanLin d⟫_ℝ -
        ⟪d, ssnAux α θ (lam + ρ • d)⟫_ℝ) / ssnLineSearchDenom B α D_θ lam d ρ := rfl

/-- Step size `ρ_j` from `K` iterations of `ssnLineSearchStep` starting at `1`. -/
def ssnLineSearch (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (K : ℕ) (lam d : EuclideanSpace ℝ ι) : ℝ :=
  (ssnLineSearchStep B α g θ D_θ lam d)^[K] 1

/-- Defining formula for `ssnLineSearch`. -/
theorem ssnLineSearch_def (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (K : ℕ) (lam d : EuclideanSpace ℝ ι) :
    ssnLineSearch B α g θ D_θ K lam d = (ssnLineSearchStep B α g θ D_θ lam d)^[K] 1 := rfl

/-- Single outer dual semismooth Newton update `λ ↦ λ + ρ d` with `K` inner line-search steps. -/
def ssnStep (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (K : ℕ) (lam : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let d := ssnDirection B α g θ D_θ lam
  lam + ssnLineSearch B α g θ D_θ K lam d • d

/-- Defining formula for `ssnStep`. -/
theorem ssnStep_def (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (K : ℕ) (lam : EuclideanSpace ℝ ι) :
    ssnStep B α g θ D_θ K lam =
      lam + ssnLineSearch B α g θ D_θ K lam (ssnDirection B α g θ D_θ lam) •
        ssnDirection B α g θ D_θ lam := rfl

/-- Constructive dual semismooth Newton iterate sequence `λ_j` from initial point `lam₀`. -/
def ssnIter (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (K : ℕ) (lam₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => lam₀
  | j + 1 => ssnStep B α g θ D_θ K (ssnIter B α g θ D_θ K lam₀ j)

/-- Initial iterate of `ssnIter`. -/
theorem ssnIter_zero (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (K : ℕ) (lam₀ : EuclideanSpace ℝ ι) :
    ssnIter B α g θ D_θ K lam₀ 0 = lam₀ := rfl

/-- Successor iterate of `ssnIter`. -/
theorem ssnIter_succ (B : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (K : ℕ) (lam₀ : EuclideanSpace ℝ ι) (j : ℕ) :
    ssnIter B α g θ D_θ K lam₀ (j + 1) = ssnStep B α g θ D_θ K (ssnIter B α g θ D_θ K lam₀ j) :=
  rfl

/-- The semismooth Newton direction vanishes iff the dual gradient vanishes. -/
theorem ssnDirection_eq_zero_iff_ssnGrad_eq_zero {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal) {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : HasDiagZeroOneGenJacobian D_θ) (lam : EuclideanSpace ℝ ι) :
    ssnDirection B α g θ D_θ lam = 0 ↔ ssnGrad B α g θ lam = 0 := by
  have hM := posDef_ssnSystemMatrix hBα hα hD lam
  refine ⟨fun hd ↦ ?_, fun hg ↦ by simp [ssnDirection, hg]⟩
  have h1 := congrArg (ssnSystemMatrix B α D_θ lam).toEuclideanLin (neg_eq_zero.mp hd)
  rwa [toEuclideanLin_mul_inv_eq hM, map_zero] at h1

/-- Any stationary point (`ssnGrad = 0`) is a fixed point of `ssnStep`. -/
theorem ssnStep_eq_self_of_ssnGrad_eq_zero {B : Matrix ι ι ℝ} {α : ℝ}
    (g : EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι → EReal)
    (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (K : ℕ) {lam : EuclideanSpace ℝ ι}
    (hgrad : ssnGrad B α g θ lam = 0) : ssnStep B α g θ D_θ K lam = lam := by
  simp [ssnStep, ssnDirection, hgrad]

/-- Dual stationarity equivalence: `ssnGrad = 0` iff `lam` globally minimizes `dualLambda`. -/
theorem ssnGrad_eq_zero_iff_isMinOn_dualLambda {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (lam : EuclideanSpace ℝ ι) :
    ssnGrad B α g θ lam = 0 ↔ IsMinOn (dualLambda B α g θ) Set.univ lam :=
  (isMinOn_iff_gradient_eq_zero_of_convexOn
    (convexOn_dualLambda hBα hα g hθ hconv hlsc)
    (hasGradientAt_dualLambda_eq_ssnGrad hBα hα g hθ hconv hlsc) lam).symm

/-- Primal–dual stationarity equivalence: `ssnGrad = 0` iff `ssnPrimal B α g lam` globally
minimizes `subproblemObj B g θ`. -/
theorem ssnGrad_eq_zero_iff_isMinOn_subproblemObj {B : Matrix ι ι ℝ} {α : ℝ}
    (hBα : (B - α • (1 : Matrix ι ι ℝ)).PosDef) (hα : 0 < α) (g : EuclideanSpace ℝ ι)
    {θ : EuclideanSpace ℝ ι → EReal} (hθ : TauCeti.IsProper θ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | θ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous θ) (lam : EuclideanSpace ℝ ι) :
    ssnGrad B α g θ lam = 0 ↔ IsMinOn (subproblemObj B g θ) Set.univ (ssnPrimal B α g lam) := by
  constructor
  · intro hgrad
    have hmin := (ssnGrad_eq_zero_iff_isMinOn_dualLambda hBα hα g hθ hconv hlsc lam).mp hgrad
    exact isMinOn_univ_iff.mpr
      (primal_recovery_of_isMinOn_dualLambda hBα hα g hθ hconv hlsc hmin).2.1
  · intro hmin
    have hB : B.PosDef := by
      simpa only [sub_add_cancel] using hBα.add ((Matrix.PosDef.one (n := ι) (R := ℝ)).smul hα)
    set x : EuclideanSpace ℝ ι := ssnPrimal B α g lam
    have hfix := (isMinOn_subproblemObj_iff_fixedPoint hB g hθ hconv hlsc x).mp hmin
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hθ hconv hlsc zero_lt_one,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hθ hconv zero_lt_one,
      NNReal.coe_one, inv_one, one_smul,
      show (x - B.toEuclideanLin x - g) - x = -(B.toEuclideanLin x + g) by abel] at hfix
    have hBαx : (B - α • (1 : Matrix ι ι ℝ)).toEuclideanLin x = lam - g :=
      toEuclideanLin_mul_inv_eq hBα (lam - g)
    have hBαx' : (B - α • (1 : Matrix ι ι ℝ)).toEuclideanLin x = B.toEuclideanLin x - α • x := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    set τ : ℝ≥0 := Real.toNNReal α⁻¹
    have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hα)
    have hsub : (τ : ℝ)⁻¹ • (-(α⁻¹ • lam) - x) = -(B.toEuclideanLin x + g) := by
      rw [Real.coe_toNNReal _ (inv_pos.mpr hα).le, inv_inv, smul_sub, smul_neg, smul_smul,
        mul_inv_cancel₀ hα.ne', one_smul,
        show B.toEuclideanLin x = lam - g + α • x by rw [← hBαx, hBαx']; abel]
      abel
    have hmem : x ∈ TauCeti.moreauYosidaResolvent θ τ (-(α⁻¹ • lam)) := by
      rwa [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hθ hconv hτ, hsub]
    exact sub_eq_zero.mpr
      ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hθ hconv hlsc hτ).mpr hmem)

end Algorithm

/-! ### 2. Fast Compact L-BFGS Woodbury Implementation and Active-Set Assembly -/

section FastWoodbury

variable {ι : Type*} [Fintype ι]

private lemma inv_sigma0_le_repairedInvUpperBound {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∀ {m : ℕ} (s y : Fin m → (ι → ℝ)),
      (∀ j, 0 < y j ⬝ᵥ s j) → σ₀⁻¹ ≤ repairedInvUpperBound σ₀ s y
  | 0, _, _, _ => le_rfl
  | m + 1, s, y, hys => by
      let s' : Fin m → (ι → ℝ) := fun j ↦ s j.castSucc
      let y' : Fin m → (ι → ℝ) := fun j ↦ y j.castSucc
      let sl : ι → ℝ := s (Fin.last m)
      let yl : ι → ℝ := y (Fin.last m)
      have hih := inv_sigma0_le_repairedInvUpperBound hσ₀ s' y' fun j ↦ hys j.castSucc
      have hrec := repairedInvUpperBound_pos hσ₀ s' y' fun j ↦ hys j.castSucc
      have hcs : (yl ⬝ᵥ sl) ^ 2 ≤ (sl ⬝ᵥ sl) * (yl ⬝ᵥ yl) := by
        classical
        simpa only [one_mulVec, mul_comm] using
          Optimization.sq_dotProduct_mulVec_le_of_posDef
            (Matrix.PosDef.one (n := ι) (R := ℝ)) yl sl
      have hκ : 1 ≤ ((sl ⬝ᵥ sl) * (yl ⬝ᵥ yl)) / (yl ⬝ᵥ sl) ^ 2 :=
        (one_le_div (sq_pos_of_pos (hys (Fin.last m)))).mpr hcs
      have hterm : 0 ≤ (sl ⬝ᵥ sl) / (yl ⬝ᵥ sl) :=
        div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (sl i)) (hys (Fin.last m)).le
      change σ₀⁻¹ ≤ ((sl ⬝ᵥ sl) * (yl ⬝ᵥ yl)) / (yl ⬝ᵥ sl) ^ 2 *
        repairedInvUpperBound σ₀ s' y' + (sl ⬝ᵥ sl) / (yl ⬝ᵥ sl)
      nlinarith

/-- The repaired shift threshold satisfies `repairedAlphaBar σ₀ s y ≤ σ₀`, so
`α < repairedAlphaBar σ₀ s y` automatically yields `α < σ₀` and `σ₀ ≠ α`. -/
theorem repairedAlphaBar_le_sigma0 {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {m : ℕ}
    (s y : Fin m → (ι → ℝ)) (hys : ∀ j, 0 < y j ⬝ᵥ s j) :
    repairedAlphaBar σ₀ s y ≤ σ₀ := by
  have hinv := inv_anti₀ (inv_pos.mpr hσ₀) (inv_sigma0_le_repairedInvUpperBound hσ₀ s y hys)
  rwa [inv_inv] at hinv

variable [DecidableEq ι]

/-- Shifted compact L-BFGS factorization `B - α • 1 = (σ₀ - α) • (1 - U * J⁻¹ * Uᵀ)`. -/
theorem ssnShiftedFactorization {σ₀ α : ℝ} (hσ₀ : 0 < σ₀) {m : ℕ}
    (s y : Fin m → (ι → ℝ)) (hys : ∀ j, 0 < y j ⬝ᵥ s j)
    (hα : α < repairedAlphaBar σ₀ s y) :
    let U := Optimization.lbfgsCompactU σ₀ s y
    let J := Optimization.lbfgsShiftedJ σ₀ α s y
    Optimization.lbfgsCompact σ₀ s y - α • 1 = (σ₀ - α) • (1 - U * J⁻¹ * Uᵀ) :=
  Optimization.lbfgsCompact_sub_smul_one
    (hα.trans_le (repairedAlphaBar_le_sigma0 hσ₀ s y hys)).ne' s y

/-- Fast Woodbury reduction for `ssnPrimal`: `Uᵀ U - J` is invertible and
`x_j = (σ₀ - α)⁻¹ • ((λ_j - g) - U (Uᵀ U - J)⁻¹ Uᵀ (λ_j - g))`. -/
theorem ssnFastPrimal_eq {σ₀ α : ℝ} (hσ₀ : 0 < σ₀) {m : ℕ}
    (s y : Fin m → (ι → ℝ)) (hys : ∀ j, 0 < y j ⬝ᵥ s j)
    (hα : α < repairedAlphaBar σ₀ s y) (g lam : EuclideanSpace ℝ ι) :
    let U := Optimization.lbfgsCompactU σ₀ s y
    let J := Optimization.lbfgsShiftedJ σ₀ α s y
    IsUnit (Uᵀ * U - J) ∧
      ssnPrimal (Optimization.lbfgsCompact σ₀ s y) α g lam =
        (σ₀ - α)⁻¹ • ((lam - g) - (U * (Uᵀ * U - J)⁻¹ * Uᵀ).toEuclideanLin (lam - g)) := by
  intro U J
  have hασ : α < σ₀ := hα.trans_le (repairedAlphaBar_le_sigma0 hσ₀ s y hys)
  have hs : ∀ j, s j ≠ 0 := fun j hj ↦ by have h0 := hys j; simp [hj] at h0
  have hM := Optimization.isUnit_lbfgsCompactM hσ₀ hs hys
  have hBα := (posDef_lbfgsCompact_sub_smul_one_of_lt_repairedAlphaBar hσ₀ s y hys hα).2.isUnit
  obtain ⟨hcap, hinv⟩ := Optimization.inv_lbfgsCompact_sub_smul_one hασ.ne' hM hBα
  refine ⟨hcap, ?_⟩
  rw [ssnPrimal, hinv]
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, U, J]

/-- Active index set `I_j = {i | (D_θ u)_{i, i} = 1}` for a diagonal `{0, 1}` Jacobian. -/
def ssnActiveSet (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) : Finset ι :=
  Finset.univ.filter fun i ↦ D_θ u i i = 1

omit [DecidableEq ι] in
/-- Defining formula for `ssnActiveSet`. -/
theorem ssnActiveSet_def (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    ssnActiveSet D_θ u = Finset.univ.filter fun i ↦ D_θ u i i = 1 := rfl

/-- Diagonal matrix `C_{α,j} = ((σ₀ - α)⁻¹ • 1 + α⁻¹ • D_θ u)⁻¹`. -/
def ssnDiagMatrix (σ₀ α : ℝ) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  ((σ₀ - α)⁻¹ • (1 : Matrix ι ι ℝ) + α⁻¹ • D_θ u)⁻¹

/-- Defining formula for `ssnDiagMatrix`. -/
theorem ssnDiagMatrix_def (σ₀ α : ℝ) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    ssnDiagMatrix σ₀ α D_θ u = ((σ₀ - α)⁻¹ • (1 : Matrix ι ι ℝ) + α⁻¹ • D_θ u)⁻¹ := rfl

private lemma ssnDiagInv_eq_diagonal {σ₀ α : ℝ} {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : HasDiagZeroOneGenJacobian D_θ) (u : EuclideanSpace ℝ ι) :
    (σ₀ - α)⁻¹ • (1 : Matrix ι ι ℝ) + α⁻¹ • D_θ u =
      Matrix.diagonal (fun i ↦ (σ₀ - α)⁻¹ + if i ∈ ssnActiveSet D_θ u then α⁻¹ else 0) := by
  ext i j
  by_cases hij : i = j
  · subst hij; rcases (hD u).2 i with h | h <;> simp [ssnActiveSet, h]
  · simp [(hD u).1 i j hij, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

omit [Fintype ι] in
private lemma ssnDiagWeight_pos {σ₀ α : ℝ} (hα : 0 < α) (hασ : α < σ₀) (I : Finset ι) (i : ι) :
    0 < (σ₀ - α)⁻¹ + if i ∈ I then α⁻¹ else 0 := by
  have h1 : 0 < (σ₀ - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hασ)
  split_ifs
  · exact add_pos h1 (inv_pos.mpr hα)
  · simpa only [add_zero] using h1

/-- Invertibility of `(σ₀ - α)⁻¹ • 1 + α⁻¹ • D_θ u` when `0 < α < σ₀` and
`HasDiagZeroOneGenJacobian D_θ`. -/
theorem isUnit_ssnDiagInv {σ₀ α : ℝ} (hα : 0 < α) (hασ : α < σ₀)
    {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hD : HasDiagZeroOneGenJacobian D_θ)
    (u : EuclideanSpace ℝ ι) : IsUnit ((σ₀ - α)⁻¹ • (1 : Matrix ι ι ℝ) + α⁻¹ • D_θ u) := by
  rw [ssnDiagInv_eq_diagonal hD u]
  exact (Matrix.PosDef.diagonal (ssnDiagWeight_pos hα hασ (ssnActiveSet D_θ u))).isUnit

/-- Explicit diagonal representation `C_{α,j} = diag(lbfgsMaskWeight σ₀ α I_j)`. -/
theorem ssnDiagMatrix_eq_diagonal_maskWeight {σ₀ α : ℝ} (hα : 0 < α) (hασ : α < σ₀)
    {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hD : HasDiagZeroOneGenJacobian D_θ)
    (u : EuclideanSpace ℝ ι) :
    ssnDiagMatrix σ₀ α D_θ u =
      Matrix.diagonal (Optimization.lbfgsMaskWeight σ₀ α (ssnActiveSet D_θ u)) := by
  rw [ssnDiagMatrix, ssnDiagInv_eq_diagonal hD u]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Optimization.lbfgsMaskWeight_def,
      mul_inv_cancel₀ (ssnDiagWeight_pos hα hασ (ssnActiveSet D_θ u) i).ne']
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Fast Woodbury reduction for `ssnDirection`: `Uᵀ C U - (σ₀ - α) • (Uᵀ U - J)` is invertible
and `d_j = -(C v - C U (Uᵀ C U - (σ₀ - α) • (Uᵀ U - J))⁻¹ Uᵀ C v)`. -/
theorem ssnFastDirection_eq {σ₀ α : ℝ} (hσ₀ : 0 < σ₀) (hα_pos : 0 < α) {m : ℕ}
    (s y : Fin m → (ι → ℝ)) (hys : ∀ j, 0 < y j ⬝ᵥ s j)
    (hα : α < repairedAlphaBar σ₀ s y) (g : EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι → EReal)
    {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hD : HasDiagZeroOneGenJacobian D_θ)
    (lam : EuclideanSpace ℝ ι) :
    let U := Optimization.lbfgsCompactU σ₀ s y
    let J := Optimization.lbfgsShiftedJ σ₀ α s y
    let C := ssnDiagMatrix σ₀ α D_θ (-(α⁻¹ • lam))
    let v := ssnGrad (Optimization.lbfgsCompact σ₀ s y) α g θ lam
    IsUnit (Uᵀ * C * U - (σ₀ - α) • (Uᵀ * U - J)) ∧
      ssnDirection (Optimization.lbfgsCompact σ₀ s y) α g θ D_θ lam =
        -(C.toEuclideanLin v -
          (C * U * (Uᵀ * C * U - (σ₀ - α) • (Uᵀ * U - J))⁻¹ * Uᵀ * C).toEuclideanLin v) := by
  intro U J C v
  have hασ : α < σ₀ := hα.trans_le (repairedAlphaBar_le_sigma0 hσ₀ s y hys)
  have hs : ∀ j, s j ≠ 0 := fun j hj ↦ by have h0 := hys j; simp [hj] at h0
  have hM := Optimization.isUnit_lbfgsCompactM hσ₀ hs hys
  have hBα := (posDef_lbfgsCompact_sub_smul_one_of_lt_repairedAlphaBar hσ₀ s y hys hα).2
  obtain ⟨hcap, hinv⟩ := Optimization.inv_inv_lbfgsCompact_sub_add_diag hασ.ne' hM hBα.isUnit
    (α⁻¹ • D_θ (-(α⁻¹ • lam))) (isUnit_ssnDiagInv hα_pos hασ hD _)
    (isUnit_ssnSystemMatrix hBα hα_pos hD lam)
  refine ⟨hcap, ?_⟩
  rw [ssnDirection, ssnSystemMatrix, hinv]
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, U, J, C, v, ssnDiagMatrix]

private lemma ssnActiveBlock_split {σ₀ α : ℝ} (hα : 0 < α) (hασ : α < σ₀) {m : ℕ}
    (p q : Fin m → (ι → ℝ)) {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : HasDiagZeroOneGenJacobian D_θ) (u : EuclideanSpace ℝ ι) :
    let P := Optimization.lbfgsMatS p
    let Q := Optimization.lbfgsMatY q
    let C := ssnDiagMatrix σ₀ α D_θ u
    let I := ssnActiveSet D_θ u
    let sumI := ∑ i ∈ I, Matrix.vecMulVec (fun j ↦ p j i) (fun j ↦ q j i)
    Pᵀ * C * Q = (α * (σ₀ - α) / σ₀) • sumI + (σ₀ - α) • (Pᵀ * Q - sumI) := by
  intro P Q C I sumI
  have hσ₀ : 0 < σ₀ := hα.trans hασ
  rw [show C = Matrix.diagonal (Optimization.lbfgsMaskWeight σ₀ α I) from
      ssnDiagMatrix_eq_diagonal_maskWeight hα hασ hD u,
    Optimization.lbfgsMatS_transpose_mul_diagonal_mask_mul_lbfgsMatY hσ₀.ne' hα.ne' hασ.ne' p q I]
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hσ₀.ne']; ring

/-- Active-set outer-product assembly for the top-right block `σ₀ • (Sᵀ C Y)`. -/
theorem ssnActiveBlock_topRight {σ₀ α : ℝ} (hα : 0 < α) (hασ : α < σ₀) {m : ℕ}
    (s y : Fin m → (ι → ℝ)) {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : HasDiagZeroOneGenJacobian D_θ) (u : EuclideanSpace ℝ ι) :
    let S := Optimization.lbfgsMatS s
    let Y := Optimization.lbfgsMatY y
    let C := ssnDiagMatrix σ₀ α D_θ u
    let I := ssnActiveSet D_θ u
    let sumI := ∑ i ∈ I, Matrix.vecMulVec (fun j ↦ s j i) (fun j ↦ y j i)
    σ₀ • (Sᵀ * C * Y) =
      ∑ i : ι, (σ₀ / ((σ₀ - α)⁻¹ + D_θ u i i / α)) •
        Matrix.vecMulVec (fun j ↦ s j i) (fun j ↦ y j i) ∧
    σ₀ • (Sᵀ * C * Y) =
      (α * (σ₀ - α)) • sumI + (σ₀ * (σ₀ - α)) • (Sᵀ * Y - sumI) := by
  intro S Y C I sumI
  have hσ₀ : 0 < σ₀ := hα.trans hασ
  constructor
  · rw [show C = Matrix.diagonal (Optimization.lbfgsMaskWeight σ₀ α I) from
        ssnDiagMatrix_eq_diagonal_maskWeight hα hασ hD u,
      Optimization.lbfgsMatS_transpose_mul_diagonal_mul_lbfgsMatY, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, Optimization.lbfgsMaskWeight_def, div_eq_mul_inv]
    congr 2; rcases (hD u).2 i with h | h <;> simp [I, ssnActiveSet, h, div_eq_mul_inv]
  · rw [ssnActiveBlock_split hα hασ s y hD u, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hσ₀.ne']

/-- Active-set outer-product assembly for `Sᵀ C S`. -/
theorem ssnActiveBlock_topLeft {σ₀ α : ℝ} (hα : 0 < α) (hασ : α < σ₀) {m : ℕ}
    (s : Fin m → (ι → ℝ)) {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : HasDiagZeroOneGenJacobian D_θ) (u : EuclideanSpace ℝ ι) :
    let S := Optimization.lbfgsMatS s
    let C := ssnDiagMatrix σ₀ α D_θ u
    let I := ssnActiveSet D_θ u
    let sumI := ∑ i ∈ I, Matrix.vecMulVec (fun j ↦ s j i) (fun j ↦ s j i)
    Sᵀ * C * S = (α * (σ₀ - α) / σ₀) • sumI + (σ₀ - α) • (Sᵀ * S - sumI) :=
  ssnActiveBlock_split hα hασ s s hD u

/-- Active-set outer-product assembly for `Yᵀ C Y`. -/
theorem ssnActiveBlock_bottomRight {σ₀ α : ℝ} (hα : 0 < α) (hασ : α < σ₀) {m : ℕ}
    (y : Fin m → (ι → ℝ)) {D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : HasDiagZeroOneGenJacobian D_θ) (u : EuclideanSpace ℝ ι) :
    let Y := Optimization.lbfgsMatY y
    let C := ssnDiagMatrix σ₀ α D_θ u
    let I := ssnActiveSet D_θ u
    let sumI := ∑ i ∈ I, Matrix.vecMulVec (fun j ↦ y j i) (fun j ↦ y j i)
    Yᵀ * C * Y = (α * (σ₀ - α) / σ₀) • sumI + (σ₀ - α) • (Yᵀ * Y - sumI) :=
  ssnActiveBlock_split hα hασ y y hD u

/-- Block structure of `Uᵀ C U` for `U = [σ₀ S, Y]`. -/
theorem lbfgsCompactU_transpose_mul_ssnDiagMatrix_mul_lbfgsCompactU (σ₀ α : ℝ) {m : ℕ}
    (s y : Fin m → (ι → ℝ)) (D_θ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    let S := Optimization.lbfgsMatS s
    let Y := Optimization.lbfgsMatY y
    let U := Optimization.lbfgsCompactU σ₀ s y
    let C := ssnDiagMatrix σ₀ α D_θ u
    Uᵀ * C * U = Matrix.fromBlocks (σ₀ ^ 2 • (Sᵀ * C * S)) (σ₀ • (Sᵀ * C * Y))
      (σ₀ • (Yᵀ * C * S)) (Yᵀ * C * Y) := by
  intro S Y U C
  rw [show U = Matrix.fromCols (σ₀ • S) Y from Optimization.lbfgsCompactU_def σ₀ s y,
    Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

/-- Coordinatewise `m × m` rank-one auxiliary matrix `p̄_i ⊗ q̄_i` (`main_v27.tex:1248-1250`). -/
def ssnAuxOuter {m : ℕ} (p q : Fin m → (ι → ℝ)) (i : ι) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.vecMulVec (fun j ↦ p j i) (fun j ↦ q j i)

omit [Fintype ι] [DecidableEq ι] in
theorem ssnAuxOuter_def {m : ℕ} (p q : Fin m → (ι → ℝ)) (i : ι) :
    ssnAuxOuter p q i = Matrix.vecMulVec (fun j ↦ p j i) (fun j ↦ q j i) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp, grind =]
theorem ssnAuxOuter_apply {m : ℕ} (p q : Fin m → (ι → ℝ)) (i : ι) (j k : Fin m) :
    ssnAuxOuter p q i j k = p j i * q k i := rfl

omit [DecidableEq ι] in
/-- Outer-product assembly `Sᵀ Y = ∑ i, s̄_i ⊗ ȳ_i` (`main_v27.tex:1329`, covering `Sᵀ Y`, `Sᵀ S`,
and `Yᵀ Y` by specializing `(p, q)`). -/
theorem lbfgsMatS_transpose_mul_lbfgsMatY_eq_sum_ssnAuxOuter {m : ℕ}
    (p q : Fin m → (ι → ℝ)) :
    (Optimization.lbfgsMatS p)ᵀ * Optimization.lbfgsMatY q =
      ∑ i : ι, ssnAuxOuter p q i :=
  Optimization.lbfgsMatS_transpose_mul_lbfgsMatY p q

omit [DecidableEq ι] in
/-- Block decomposition `Uᵀ U = [[σ₀² Sᵀ S, σ₀ Sᵀ Y], [σ₀ Yᵀ S, Yᵀ Y]]` (`main_v27.tex:1325`). -/
theorem lbfgsCompactU_transpose_mul_self (σ₀ : ℝ) {m : ℕ} (s y : Fin m → (ι → ℝ)) :
    let S := Optimization.lbfgsMatS s
    let Y := Optimization.lbfgsMatY y
    let U := Optimization.lbfgsCompactU σ₀ s y
    Uᵀ * U = Matrix.fromBlocks (σ₀ ^ 2 • (Sᵀ * S)) (σ₀ • (Sᵀ * Y))
      (σ₀ • (Yᵀ * S)) (Yᵀ * Y) := by
  intro S Y U
  rw [show U = Matrix.fromCols (σ₀ • S) Y from Optimization.lbfgsCompactU_def σ₀ s y,
    Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

omit [Fintype ι] [DecidableEq ι] in
/-- Incremental border update of `ssnAuxOuter` when appending a new pair `(sNew, yNew)` (`t ≤ l`
branch of `\eqref{entries}`, `main_v27.tex:1252-1271`). -/
theorem ssnAuxOuter_snoc {m : ℕ} (p q : Fin m → (ι → ℝ)) (sNew yNew : ι → ℝ) (i : ι) :
    let p' := Fin.snoc p sNew
    let q' := Fin.snoc q yNew
    (∀ j k : Fin m, ssnAuxOuter p' q' i j.castSucc k.castSucc = ssnAuxOuter p q i j k) ∧
    (∀ j : Fin m, ssnAuxOuter p' q' i j.castSucc (Fin.last m) = p j i * yNew i) ∧
    (∀ k : Fin m, ssnAuxOuter p' q' i (Fin.last m) k.castSucc = sNew i * q k i) ∧
    ssnAuxOuter p' q' i (Fin.last m) (Fin.last m) = sNew i * yNew i := by
  simp [ssnAuxOuter_apply, Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype ι] [DecidableEq ι] in
/-- Incremental sliding-window update of `ssnAuxOuter` when dropping the oldest pair and appending
`(sNew, yNew)` (`t > l` branch of `\eqref{entries}`, `main_v27.tex:1252-1272`). -/
theorem ssnAuxOuter_tail_snoc {m : ℕ} (p q : Fin (m + 1) → (ι → ℝ)) (sNew yNew : ι → ℝ)
    (i : ι) :
    let p' := Fin.snoc (Fin.tail p) sNew
    let q' := Fin.snoc (Fin.tail q) yNew
    (∀ j k : Fin m, ssnAuxOuter p' q' i j.castSucc k.castSucc =
      ssnAuxOuter p q i j.succ k.succ) ∧
    (∀ j : Fin m, ssnAuxOuter p' q' i j.castSucc (Fin.last m) = p j.succ i * yNew i) ∧
    (∀ k : Fin m, ssnAuxOuter p' q' i (Fin.last m) k.castSucc = sNew i * q k.succ i) ∧
    ssnAuxOuter p' q' i (Fin.last m) (Fin.last m) = sNew i * yNew i := by
  simp [ssnAuxOuter_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.tail]

end FastWoodbury

/-! ### 3. Diagonal Generalized Jacobian Realization for `ℓ₁` Regularization -/

section SoftThresholdJacobian

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal `{0, 1}` generalized Jacobian of `softThreshold τ`: `1` where `τ < |u_i|`, else `0`. -/
def softThresholdGenJacobian (τ : ℝ) (u : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ if τ < |u.ofLp i| then 1 else 0

/-- Defining formula for `softThresholdGenJacobian`. -/
theorem softThresholdGenJacobian_def (τ : ℝ) (u : EuclideanSpace ℝ ι) :
    softThresholdGenJacobian τ u = Matrix.diagonal (fun i ↦ if τ < |u.ofLp i| then 1 else 0) := rfl

/-- Entrywise evaluation of `softThresholdGenJacobian`. -/
@[simp, grind =]
theorem softThresholdGenJacobian_apply (τ : ℝ) (u : EuclideanSpace ℝ ι) (i j : ι) :
    softThresholdGenJacobian τ u i j =
      if i = j then (if τ < |u.ofLp i| then 1 else 0) else 0 := by
  simp [softThresholdGenJacobian_def, Matrix.diagonal_apply]

/-- `softThresholdGenJacobian τ` satisfies `HasDiagZeroOneGenJacobian`. -/
theorem hasDiagZeroOneGenJacobian_softThreshold (τ : ℝ) :
    HasDiagZeroOneGenJacobian (softThresholdGenJacobian (ι := ι) τ) := by
  intro u
  refine ⟨fun i j hij ↦ by simp [hij], fun i ↦ ?_⟩
  simp only [softThresholdGenJacobian_apply, ↓reduceIte]
  split_ifs <;> simp

variable [Fintype ι]

/-- Away from the threshold locus (`∀ i, |u_i| ≠ τ`), `softThresholdGenJacobian τ u` is the exact
Fréchet derivative of `softThreshold τ` at `u`. -/
theorem hasFDerivAt_softThreshold_eq_genJacobian {τ : ℝ} (hτ : 0 ≤ τ)
    {u : EuclideanSpace ℝ ι} (hu : ∀ i : ι, |u.ofLp i| ≠ τ) :
    HasFDerivAt (softThreshold τ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (softThresholdGenJacobian τ u)) u :=
  hasFDerivAt_softThreshold hτ hu

/-- Away from `|u_i| = α⁻¹ * lam`, the `ℓ₁` proximal map `prox_{α⁻¹ (lam ‖·‖₁)}` has exact
diagonal `{0, 1}` Fréchet Jacobian `softThresholdGenJacobian (α⁻¹ * lam) u`. -/
theorem hasFDerivAt_proximalMap_l1Regularizer {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α)
    {u : EuclideanSpace ℝ ι} (hu : ∀ i : ι, |u.ofLp i| ≠ α⁻¹ * lam) :
    HasFDerivAt (TauCeti.proximalMap (l1Regularizer lam) (Real.toNNReal α⁻¹))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (softThresholdGenJacobian (α⁻¹ * lam) u)) u := by
  have hτ : 0 < Real.toNNReal α⁻¹ := Real.toNNReal_pos.mpr (inv_pos.mpr hα)
  have hτ_coe : (Real.toNNReal α⁻¹ : ℝ) = α⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr hα).le
  have hfun : TauCeti.proximalMap (l1Regularizer (ι := ι) lam) (Real.toNNReal α⁻¹) =
      softThreshold (α⁻¹ * lam) := by
    ext v i; rw [proximalMap_l1Regularizer hlam hτ v, hτ_coe]
  rw [hfun]
  exact hasFDerivAt_softThreshold_eq_genJacobian (mul_nonneg (inv_pos.mpr hα).le hlam) hu

/-- Away from the kink locus (`∀ i, |lam_i| ≠ c`), `ssnSystemMatrix` with `softThresholdGenJacobian`
is the exact Fréchet derivative of `ssnGrad B α g (l1Regularizer c)` at `lam`
(`main_v27.tex:1154-1157`). -/
theorem hasFDerivAt_ssnGrad_l1Regularizer {B : Matrix ι ι ℝ} {c α : ℝ} (hc : 0 ≤ c)
    (hα : 0 < α) (g : EuclideanSpace ℝ ι) {lam : EuclideanSpace ℝ ι}
    (hlam : ∀ i : ι, |lam.ofLp i| ≠ c) :
    HasFDerivAt (ssnGrad B α g (l1Regularizer c))
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ssnSystemMatrix B α (softThresholdGenJacobian (α⁻¹ * c)) lam)) lam := by
  let L₁ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (B - α • 1)⁻¹
  have hprim : HasFDerivAt (ssnPrimal B α g) L₁ lam := by
    have haff : ssnPrimal B α g = fun v ↦ L₁ v - L₁ g := by
      ext v i
      simp [ssnPrimal_def, L₁, map_sub]
    rw [haff]
    exact L₁.hasFDerivAt.sub_const (L₁ g)
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := (-α⁻¹) • ContinuousLinearMap.id ℝ _
  have hA_eq (v : EuclideanSpace ℝ ι) : A v = -(α⁻¹ • v) := by simp [A, neg_smul]
  have hu : ∀ i : ι, |(A lam).ofLp i| ≠ α⁻¹ * c := fun i ↦ by
    rw [hA_eq, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, abs_neg, abs_mul,
      abs_of_pos (inv_pos.mpr hα)]
    exact fun heq ↦ hlam i (mul_left_cancel₀ (inv_pos.mpr hα).ne' heq)
  have haux : HasFDerivAt (ssnAux α (l1Regularizer c))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (softThresholdGenJacobian (α⁻¹ * c) (-(α⁻¹ • lam)))).comp A)
      lam := by
    have hcomp := (hasFDerivAt_proximalMap_l1Regularizer hc hα
      (u := A lam) hu).comp lam A.hasFDerivAt
    rw [hA_eq lam] at hcomp
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
      simp [ssnAux_def, hA_eq])
  refine (hprim.sub haux).congr_fderiv ?_
  ext v i
  simp [L₁, A, ssnSystemMatrix_def, Matrix.ofLp_toEuclideanCLM]

end SoftThresholdJacobian

end Papers.arxiv_2409_16971

end
