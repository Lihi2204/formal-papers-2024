module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12443.FirstOrderPMLScheme
public import Papers.arxiv_2411_12443.PMLAttenuation
public import Papers.arxiv_2411_12443.SecondOrderPMLScheme

/-!
# Source Discrepancy Counterexamples and Sharp Repaired Equivalence (`arXiv:2411.12443`)

Formalization of the algebraic discrepancy in Section 3.2, eq. (64) of
`main.tex` (`arXiv:2411.12443`):

* Equation (63) states the central-difference discretization of the third equation of the
  second-order PML system (61):
  $$\frac{u_{i,j}^{t+1} - 2 u_{i,j}^t + u_{i,j}^{t-1}}{\tau^2}
    + (\lambda_x + \lambda_y)\frac{u_{i,j}^{t+1} - u_{i,j}^{t-1}}{2\tau}
    + \lambda_x \lambda_y u_{i,j}^t = \mathrm{RHS}.$$
* Multiplying eq. (63) through by $\tau^2$ gives the coefficient
  $(2 - \tau^2 \lambda_x(x_i) \lambda_y(y_j)) u_{i,j}^t$ on the right-hand side (`pml2UStepRHS` /
  `pml2UStep`, proved equivalent to `IsPml2CentralTimeEq` in `isPml2CentralTimeEq_iff_pml2UStep`).
* In the printed displayed formula eq. (64), the factor $\tau^2$ in front of
  $\lambda_x(x_i) \lambda_y(y_j) u_{i,j}^t$ is omitted, reading
  $(2 - \lambda_x(x_i) \lambda_y(y_j)) u_{i,j}^t$.

This module defines `literalPml2UStepRHS` and `literalPml2UStep` faithfully transcriptionally from
eq. (64), proves the exact algebraic difference formula `literalPml2UStep_sub_pml2UStep`, proves
general non-equivalence whenever $\tau^2 \neq 1$ and $\lambda_x(x_i) \lambda_y(y_j) u_{i,j}^t
\neq 0$,
constructs a concrete positive-parameter stationary counterexample satisfying every standing
physical and CFL assumption of Section 3.2 where eq. (63) holds with $u^{t+1} = 1$ while literal
eq. (64) yields a value strictly $\neq 1$, and proves that the literal eq. (64) local truncation
residual diverges at rate $\Theta(\tau^{-2})$ as $\tau \to 0^+$.

## Main declarations

* `Papers.arxiv_2411_12443.literalPml2UStepRHS`,
  `Papers.arxiv_2411_12443.literalPml2UStepRHS_def`,
  `Papers.arxiv_2411_12443.literalPml2UStep`,
  `Papers.arxiv_2411_12443.literalPml2UStep_def`.
* `Papers.arxiv_2411_12443.literalPml2UStep_sub_pml2UStep`,
  `Papers.arxiv_2411_12443.literalPml2UStep_ne_pml2UStep`.
* `Papers.arxiv_2411_12443.literalPml2UStep_counterexample`,
  `Papers.arxiv_2411_12443.literalPml2UStep_counterexample_aux_steps`,
  `Papers.arxiv_2411_12443.literalPml2UStep_truncation_blowup`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`), Section 3.2, eq. (63) vs. eq. (64), paired with the sharp
  repaired equivalence `isPml2CentralTimeEq_iff_pml2UStep` in `SecondOrderPMLScheme.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open NumericalAnalysis
open Filter InnerProductSpace Topology
open scoped Gradient Laplacian

noncomputable section

section LiteralEq377

/-- Literal right-hand side of displayed equations (377)–(380) in Section 3.2 (lines 377–380),
with `(2 - λ_x(x_i) λ_y(y_j)) u_{i,j}^t` missing the `τ²` factor on `λ_x λ_y`. -/
def literalPml2UStepRHS (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  (2 - lamX (xGrid i) * lamY (yGrid j)) * uCurr (i, j) -
    (1 - (τ / 2) * (lamX (xGrid i) + lamY (yGrid j))) * uPrev (i, j) -
    (μ * τ ^ 2 / (2 * h)) *
      (lamX (xGrid (i + 1)) * vxNext (i + 1, j) - lamX (xGrid (i - 1)) * vxNext (i - 1, j) +
       lamY (yGrid (j + 1)) * vyNext (i, j + 1) - lamY (yGrid (j - 1)) * vyNext (i, j - 1)) +
    (μ * τ ^ 2 / (ρ * h ^ 2)) * (gridEvenDiffX 1 uCurr (i, j) + gridEvenDiffY 1 uCurr (i, j)) +
    τ ^ 2 * psiNext (i, j)

/-- Literal explicit displacement update `u_{i,j}^{t+1}` defined by displayed eqs. (377)–(380). -/
def literalPml2UStep (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  literalPml2UStepRHS μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j /
    pml2UStepCoeff τ lamX lamY xGrid yGrid i j

/-- Definitional unfolding of `literalPml2UStepRHS`. -/
theorem literalPml2UStepRHS_def (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    literalPml2UStepRHS μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j =
      (2 - lamX (xGrid i) * lamY (yGrid j)) * uCurr (i, j) -
        (1 - (τ / 2) * (lamX (xGrid i) + lamY (yGrid j))) * uPrev (i, j) -
        (μ * τ ^ 2 / (2 * h)) *
          (lamX (xGrid (i + 1)) * vxNext (i + 1, j) - lamX (xGrid (i - 1)) * vxNext (i - 1, j) +
           lamY (yGrid (j + 1)) * vyNext (i, j + 1) - lamY (yGrid (j - 1)) * vyNext (i, j - 1)) +
        (μ * τ ^ 2 / (ρ * h ^ 2)) * (gridEvenDiffX 1 uCurr (i, j) + gridEvenDiffY 1 uCurr (i, j)) +
        τ ^ 2 * psiNext (i, j) := rfl

/-- Definitional unfolding of `literalPml2UStep`. -/
theorem literalPml2UStep_def (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    literalPml2UStep μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j =
      literalPml2UStepRHS μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j /
        pml2UStepCoeff τ lamX lamY xGrid yGrid i j := rfl

/-- Exact discrepancy identity between literal eq. (377) and the true rearrangement `pml2UStep`
of eqs. (371)–(374):
`literalPml2UStep - pml2UStep = ((τ² - 1) * λ_x(x_i) * λ_y(y_j) * u_{i,j}^t) / coeff`. -/
theorem literalPml2UStep_sub_pml2UStep (μ ρ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    literalPml2UStep μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j -
      pml2UStep μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j =
      ((τ ^ 2 - 1) * lamX (xGrid i) * lamY (yGrid j) * uCurr (i, j)) /
        pml2UStepCoeff τ lamX lamY xGrid yGrid i j := by
  rw [literalPml2UStep_def, pml2UStep_def, ← sub_div, literalPml2UStepRHS_def, pml2UStepRHS_def]
  congr 1
  ring

/-- Whenever `pml2UStepCoeff ≠ 0`, `τ² ≠ 1`, `λ_x(x_i) ≠ 0`, `λ_y(y_j) ≠ 0`, and `uCurr (i, j) ≠ 0`,
literal displayed eq. (377) strictly disagrees with `pml2UStep` (and hence violates
`IsPml2CentralTimeEq`). -/
theorem literalPml2UStep_ne_pml2UStep {μ ρ h τ : ℝ} {lamX lamY : ℝ → ℝ} {xGrid yGrid : ℤ → ℝ}
    {uPrev uCurr vxNext vyNext psiNext : ℤ × ℤ → ℝ} {i j : ℤ}
    (hc : pml2UStepCoeff τ lamX lamY xGrid yGrid i j ≠ 0)
    (hτ1 : τ ^ 2 ≠ 1) (hlx : lamX (xGrid i) ≠ 0) (hly : lamY (yGrid j) ≠ 0)
    (hu : uCurr (i, j) ≠ 0) :
    literalPml2UStep μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j ≠
      pml2UStep μ ρ h τ lamX lamY xGrid yGrid uPrev uCurr vxNext vyNext psiNext i j := by
  intro heq
  have hsub := literalPml2UStep_sub_pml2UStep μ ρ h τ lamX lamY xGrid yGrid
    uPrev uCurr vxNext vyNext psiNext i j
  rw [heq, sub_self] at hsub
  have hnum : (τ ^ 2 - 1) * lamX (xGrid i) * lamY (yGrid j) * uCurr (i, j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hτ1) hlx) hly) hu
  exact div_ne_zero hnum hc hsub.symm

/-- **Concrete Counterexample to Literal Eq. (377) under All Standing Physical & CFL Hypotheses**:
Consider a homogeneous positive acoustic medium `μ = 1, ρ = 1` (`c = 1`), uniform grid `h = 1`
(`x_i = i, y_j = j`), CFL-stable step `τ = 1 / 4` (matching Example 4's `τ = h / (4 c)`),
polynomial PML damping `lamX = lamY = pmlDampingPoly 1 1e-4 4 0 1` evaluated at the outer PML
node `(i, j) = (1, 1)` (so `0 < λ_x(1) = λ_y(1)`), and the spatially constant equilibrium state
`u ≡ 1`, `v ≡ 0`, `ψ(x, y) = λ_x(x) * λ_y(y)` solving `IsSecondOrderPML` continuously and
`IsPml2CentralTimeEq` on the grid with `uNext (1, 1) = 1`.
1. `IsSecondOrderPML` and `IsPml2CentralTimeEq` hold with `uNext (1, 1) = 1`, and repaired
   `pml2UStep` gives `1`.
2. Literal displayed eq. (377) (`literalPml2UStep`) does **not** give `1`, hence violates eqs.
   (371)–(374). -/
theorem literalPml2UStep_counterexample :
    let lam : ℝ → ℝ := pmlDampingPoly 1 (1e-4 : ℝ) 4 0 1
    let xGrid : ℤ → ℝ := fun k ↦ (k : ℝ)
    let uConst : ℤ × ℤ → ℝ := fun _ ↦ 1
    let vZero : ℤ × ℤ → ℝ := fun _ ↦ 0
    let psiEq : ℤ × ℤ → ℝ := fun pq ↦ lam (xGrid pq.1) * lam (xGrid pq.2)
    0 < lam (xGrid 1) ∧
    IsSecondOrderPML 1 1 ⟨lam, lam⟩ (fun _ _ ↦ 1) (fun _ p ↦ lam (p 0) * lam (p 1))
      (fun _ _ ↦ 0) ∧
    IsPml2CentralTimeEq 1 1 1 (1 / 4 : ℝ) lam lam xGrid xGrid
      uConst uConst uConst vZero vZero psiEq 1 1 ∧
    pml2UStep 1 1 1 (1 / 4 : ℝ) lam lam xGrid xGrid uConst uConst vZero vZero psiEq 1 1 = 1 ∧
    literalPml2UStep 1 1 1 (1 / 4 : ℝ) lam lam xGrid xGrid uConst uConst vZero vZero psiEq 1 1 ≠
      1 ∧
    ¬ IsPml2CentralTimeEq 1 1 1 (1 / 4 : ℝ) lam lam xGrid xGrid
      uConst uConst
      (fun pq ↦ literalPml2UStep 1 1 1 (1 / 4 : ℝ) lam lam xGrid xGrid
        uConst uConst vZero vZero psiEq pq.1 pq.2)
      vZero vZero psiEq 1 1 := by
  intro lam xGrid uConst vZero psiEq
  have hlam1_pos : 0 < lam (xGrid 1) := by
    have hx1 : xGrid 1 = 1 := by simp [xGrid]
    rw [hx1]
    dsimp only [lam]
    rw [pmlDampingPoly_def]
    norm_num
    exact pmlLambdaMax_pos one_pos (by norm_num) (by norm_num) zero_lt_one 4
  have hpde : IsSecondOrderPML 1 1 ⟨lam, lam⟩ (fun _ _ ↦ 1) (fun _ p ↦ lam (p 0) * lam (p 1))
      (fun _ _ ↦ 0) := by
    intro t p
    have hgrad : ∇ (fun _ : Space2D ↦ (1 : ℝ)) p = 0 := by
      ext i
      fin_cases i <;> simp
    have hlap : Δ (fun _ : Space2D ↦ (1 : ℝ)) p = 0 := by
      rw [laplacian_eq_secondPartialX_add_secondPartialY contDiffAt_const,
        secondPartialX_const, secondPartialY_const, add_zero]
    have hhad : hadamardPML ⟨lam, lam⟩ (fun _ ↦ (0 : Space2D)) = fun _ ↦ 0 :=
      funext fun q ↦ by ext i; fin_cases i <;> simp [hadamardPML_def]
    have hmul0 : ∀ (f : ℝ → ℝ) (i : Fin 2), (fun q : Space2D ↦ f (q i) * (0 : Space2D) i) =
        fun _ ↦ (0 : ℝ) := fun f i ↦ funext fun q ↦ by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [deriv_const', hgrad, smul_zero, hhad, sub_self]
    · rw [deriv_const', secondPartialX_const, secondPartialY_const, hmul0 lam 0, hmul0 lam 1,
        partialX_const, partialY_const]
      ring
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : (deriv (fun _ : ℝ ↦ (1 : ℝ))) = fun _ ↦ 0 := deriv_const' (1 : ℝ)
      rw [hd1, deriv_const, hlap, hhad, divergence2D_const]
      ring
  have hcoeff_pos : 0 < pml2UStepCoeff (1 / 4 : ℝ) lam lam xGrid xGrid 1 1 :=
    pml2UStepCoeff_pos (by norm_num) hlam1_pos.le hlam1_pos.le
  have hcentral : IsPml2CentralTimeEq 1 1 1 (1 / 4 : ℝ) lam lam xGrid xGrid
      uConst uConst uConst vZero vZero psiEq 1 1 := by
    rw [isPml2CentralTimeEq_iff, gridEvenDiffX_one, gridEvenDiffY_one]
    dsimp only [uConst, vZero, psiEq]
    ring
  have hrep : pml2UStep 1 1 1 (1 / 4 : ℝ) lam lam xGrid xGrid
      uConst uConst vZero vZero psiEq 1 1 = 1 :=
    ((isPml2CentralTimeEq_iff_pml2UStep (by norm_num) one_ne_zero one_ne_zero
      hcoeff_pos.ne').mp hcentral).symm
  have hlit_ne : literalPml2UStep 1 1 1 (1 / 4 : ℝ) lam lam xGrid xGrid
      uConst uConst vZero vZero psiEq 1 1 ≠ 1 := by
    have hne := literalPml2UStep_ne_pml2UStep (μ := 1) (ρ := 1) (h := 1) (τ := (1 / 4 : ℝ))
      (lamX := lam) (lamY := lam) (xGrid := xGrid) (yGrid := xGrid)
      (uPrev := uConst) (uCurr := uConst) (vxNext := vZero) (vyNext := vZero) (psiNext := psiEq)
      (i := 1) (j := 1) hcoeff_pos.ne' (by norm_num) hlam1_pos.ne' hlam1_pos.ne' one_ne_zero
    exact fun heq ↦ hne (heq.trans hrep.symm)
  refine ⟨hlam1_pos, hpde, hcentral, hrep, hlit_ne, ?_⟩
  intro hbad
  have heq := (isPml2CentralTimeEq_iff_pml2UStep (by norm_num) one_ne_zero one_ne_zero
    hcoeff_pos.ne').mp hbad
  dsimp only at heq
  exact hlit_ne (heq.trans hrep)

/-- Verification that on the stationary counterexample state `(uConst, vZero, psiEq)` of
`literalPml2UStep_counterexample`, the Section 3.2 auxiliary updates `pml1VxStep`, `pml1VyStep`,
and `pml2PsiStep` preserve `vZero` and `psiEq (1, 1)` identically. -/
theorem literalPml2UStep_counterexample_aux_steps :
    let lam : ℝ → ℝ := pmlDampingPoly 1 (1e-4 : ℝ) 4 0 1
    let xGrid : ℤ → ℝ := fun k ↦ (k : ℝ)
    let uConst : ℤ × ℤ → ℝ := fun _ ↦ 1
    let vZero : ℤ × ℤ → ℝ := fun _ ↦ 0
    let psiEq : ℤ × ℤ → ℝ := fun pq ↦ lam (xGrid pq.1) * lam (xGrid pq.2)
    pml1VxStep 1 1 (1 / 4 : ℝ) lam xGrid uConst vZero 1 1 = 0 ∧
    pml1VyStep 1 1 (1 / 4 : ℝ) lam xGrid uConst vZero 1 1 = 0 ∧
    pml2PsiStep 1 1 1 (1 / 4 : ℝ) lam lam xGrid xGrid uConst psiEq vZero vZero 1 1 =
      psiEq (1, 1) := by
  intro lam xGrid uConst vZero psiEq
  refine ⟨?_, ?_, ?_⟩
  · simp [pml1VxStep_def, uConst, vZero]
  · simp [pml1VyStep_def, uConst, vZero]
  · simp [pml2PsiStep_def, gridEvenDiffX_one, gridEvenDiffY_one, uConst, vZero]
    norm_num

/-- **Inconsistency / `O(τ⁻²)` Truncation Blow-Up of Literal Eq. (377) as `τ → 0⁺`**:
when inserted into the central-time PDE operator `(uNext - 2 uCurr + uPrev) / τ² + ...` on a
stationary PML state `u ≡ u₀ ≠ 0` with active corner damping `0 < λ_x, 0 < λ_y`, the residual of
`literalPml2UStep` behaves like `-λ_x λ_y u₀ / τ²` and diverges to `±∞` in magnitude as `τ → 0⁺`. -/
theorem literalPml2UStep_truncation_blowup {μ ρ h u₀ lx ly : ℝ}
    (hhlx : 0 < lx) (hhly : 0 < ly) (hu₀ : u₀ ≠ 0) :
    Tendsto (fun τ : ℝ ↦
      |((literalPml2UStep μ ρ h τ (fun _ ↦ lx) (fun _ ↦ ly) (fun k ↦ k) (fun k ↦ k)
            (fun _ ↦ u₀) (fun _ ↦ u₀) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ lx * ly * u₀) 0 0 -
          u₀) / τ ^ 2)|) (𝓝[>] 0) atTop := by
  have hprod_ne : lx * ly * u₀ ≠ 0 := mul_ne_zero (mul_ne_zero hhlx.ne' hhly.ne') hu₀
  have hprod_pos : 0 < |lx * ly * u₀| := abs_pos.mpr hprod_ne
  have heq_ev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      |((literalPml2UStep μ ρ h τ (fun _ ↦ lx) (fun _ ↦ ly) (fun k ↦ k) (fun k ↦ k)
            (fun _ ↦ u₀) (fun _ ↦ u₀) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ lx * ly * u₀) 0 0 -
          u₀) / τ ^ 2)| =
        (|1 - τ ^ 2| * |lx * ly * u₀| / (1 + (τ / 2) * (lx + ly))) * (τ ^ 2)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hc_pos : 0 < pml2UStepCoeff τ (fun _ ↦ lx) (fun _ ↦ ly) (fun k ↦ k) (fun k ↦ k) 0 0 :=
      pml2UStepCoeff_pos hτ.le hhlx.le hhly.le
    have hrep : pml2UStep μ ρ h τ (fun _ ↦ lx) (fun _ ↦ ly) (fun k ↦ k) (fun k ↦ k)
        (fun _ ↦ u₀) (fun _ ↦ u₀) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ lx * ly * u₀) 0 0 = u₀ := by
      rw [pml2UStep_def, pml2UStepRHS_def, pml2UStepCoeff_def, gridEvenDiffX_one, gridEvenDiffY_one]
      have hc' : 1 + τ / 2 * (lx + ly) ≠ 0 := by
        simpa only [pml2UStepCoeff_def] using hc_pos.ne'
      rw [div_eq_iff hc']
      ring
    have hsub := literalPml2UStep_sub_pml2UStep μ ρ h τ (fun _ ↦ lx) (fun _ ↦ ly)
      (fun k ↦ k) (fun k ↦ k) (fun _ ↦ u₀) (fun _ ↦ u₀) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ lx * ly * u₀) 0 0
    rw [hrep] at hsub
    have hc' : 0 < 1 + τ / 2 * (lx + ly) := by simpa only [pml2UStepCoeff_def] using hc_pos
    have halg : ((τ ^ 2 - 1) * lx * ly * u₀ / pml2UStepCoeff τ (fun _ ↦ lx) (fun _ ↦ ly)
          (fun k ↦ k) (fun k ↦ k) 0 0) / τ ^ 2 =
        ((τ ^ 2 - 1) * (lx * ly * u₀) / (1 + τ / 2 * (lx + ly))) * (τ ^ 2)⁻¹ := by
      rw [pml2UStepCoeff_def]
      ring
    rw [hsub, halg, abs_mul, abs_div, abs_mul, abs_sub_comm, abs_of_pos hc',
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hτ))]
  refine Tendsto.congr' (heq_ev.mono fun τ hτ ↦ hτ.symm) ?_
  have hc_lim : Tendsto (fun τ : ℝ ↦ |1 - τ ^ 2| * |lx * ly * u₀| / (1 + (τ / 2) * (lx + ly)))
      (𝓝[>] 0) (𝓝 |lx * ly * u₀|) := by
    have hcont : ContinuousAt
        (fun τ : ℝ ↦ |1 - τ ^ 2| * |lx * ly * u₀| / (1 + (τ / 2) * (lx + ly))) 0 := by
      refine ContinuousAt.div ?_ ?_ (by norm_num)
      · fun_prop
      · fun_prop
    have hval : (|1 - (0 : ℝ) ^ 2| * |lx * ly * u₀| / (1 + ((0 : ℝ) / 2) * (lx + ly))) =
        |lx * ly * u₀| := by norm_num
    have hlim : Tendsto (fun τ : ℝ ↦ |1 - τ ^ 2| * |lx * ly * u₀| / (1 + (τ / 2) * (lx + ly)))
        (𝓝[>] 0) (𝓝 (|1 - (0 : ℝ) ^ 2| * |lx * ly * u₀| / (1 + ((0 : ℝ) / 2) * (lx + ly)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at hlim
  have hinv_atTop : Tendsto (fun τ : ℝ ↦ (τ ^ 2)⁻¹) (𝓝[>] 0) atTop := by
    have hsq : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ) using sq_pos_of_pos hτ
    exact tendsto_inv_nhdsGT_zero.comp hsq
  exact Filter.Tendsto.pos_mul_atTop hprod_pos hc_lim hinv_atTop

end LiteralEq377

end

end Papers.arxiv_2411_12443
