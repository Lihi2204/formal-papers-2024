module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Narendra Kumar, Lok Nath Kannaujiya, and Amit K. Verma, "Uniform Haar Wavelet Solutions for
Fractional Regular beta-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge Effects",
arXiv:2408.10212 (v1), https://arxiv.org/abs/2408.10212. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2408_10212.Convergence
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Stability Analysis, Numerical Residual/Rate Metrics, and Test Cases

Formalizes Section 4.2 and Section 5
(`\label{P3_examples}`, Test Cases 1–3, `\eqref{chandra_DE}`, `\eqref{P3_4_1}`–`\eqref{P3_4_3}`) of
Kumar, Kannaujiya, and Verma (`arXiv:2408.10212v1`):

- **Section 4.2 (Stability & Conditioning)**: Euclidean $L^2$-operator condition number
  $\kappa(T) = \|T\| \|T^{-1}\|$ (`condNum`), uniform inverse-norm stability `IsNumericallyStable`
  following LeVeque (2007), and proved absolute and relative linear-system perturbation bounds
  (`norm_sol_sub_le`, `norm_sol_sub_le_of_isNumericallyStable`, `rel_sol_sub_le`). Note that Tables
  1–2 in Section 4.2 are numerical
  Mathematica observations of these quantities on Test Cases 1–3 rather than proved analytic
  uniform bounds.
- **Section 5 (Residual Error, Rate of Convergence, and Test Cases 1–3)**: pointwise and supremum
  residual errors (`residualAt`, `residualError`, `residualError_nonneg`,
  `residualError_eq_zero_iff`), empirical convergence rate (`rateOfConvergence`,
  `rateOfConvergence_eq_one_of_half`), concrete BVP definitions `testCase1BVP`, `testCase2BVP`,
  `testCase3BVP`, collocation and boundary-condition instantiations on all three test cases,
  explicit collocation matrix invertibility and UFHWCM non-vacuity on `testCase1BVP 2 1`
  (`testCase1_collocationMatrix_det`, `testCase1_collocationMatrix_isUnit_det`,
  `testCase1_ufhwcmStep_nonvacuous`), the exact classical Chandrasekhar solution
  `\eqref{chandra_DE}` (`chandrasekharSol`, `chandrasekharSol_isSolution`), and joint non-vacuity
  witnesses for the convergence theorem on Test Cases 1 and 2 (`testCase1_conv_nonvacuous`,
  `testCase2_fractional_conv_nonvacuous`).

## Main declarations

- `Papers.arxiv_2408_10212.condNum`, `Papers.arxiv_2408_10212.IsNumericallyStable`,
  `Papers.arxiv_2408_10212.norm_sol_sub_le`,
  `Papers.arxiv_2408_10212.norm_sol_sub_le_of_isNumericallyStable`,
  `Papers.arxiv_2408_10212.rel_sol_sub_le`
- `Papers.arxiv_2408_10212.residualAt`, `Papers.arxiv_2408_10212.residualError`,
  `Papers.arxiv_2408_10212.residualError_nonneg`,
  `Papers.arxiv_2408_10212.residualError_eq_zero_iff`,
  `Papers.arxiv_2408_10212.rateOfConvergence`,
  `Papers.arxiv_2408_10212.rateOfConvergence_eq_one_of_half`
- `Papers.arxiv_2408_10212.testCase1BVP`, `Papers.arxiv_2408_10212.testCase2BVP`,
  `Papers.arxiv_2408_10212.testCase3BVP`,
  `Papers.arxiv_2408_10212.testCase1_ufhwcmStep_isQuasilinearizedAt`,
  `Papers.arxiv_2408_10212.testCase2_ufhwcmStep_isQuasilinearizedAt`,
  `Papers.arxiv_2408_10212.testCase3_ufhwcmStep_isQuasilinearizedAt`,
  `Papers.arxiv_2408_10212.testCase1_collocationMatrix_det`,
  `Papers.arxiv_2408_10212.testCase1_collocationMatrix_isUnit_det`,
  `Papers.arxiv_2408_10212.testCase1_ufhwcmStep_nonvacuous`,
  `Papers.arxiv_2408_10212.chandrasekharSol`,
  `Papers.arxiv_2408_10212.chandrasekharSol_isSolution`,
  `Papers.arxiv_2408_10212.testCase1_conv_nonvacuous`,
  `Papers.arxiv_2408_10212.testCase2_fractional_conv_nonvacuous`

## Source correspondence

- `LN3.tex`:
  - Section 4.2 (Stability Analysis, LeVeque stability theorem citing `\cite{Randall_2007}`)
  - Section 5 (`\label{P3_examples}`, Test Case 1 `\label{P3Test1}` / `\eqref{P3_4_1}`,
    Test Case 2 `\label{P3Test2}` / `\eqref{P3_4_2}`, Test Case 3 `\label{P3Test3}` /
    `\eqref{P3_4_3}`, and Section 1 `\eqref{chandra_DE}`)

## Formalization Notes

None for Sections 4.2 and 5 (for `rateOfConvergence`, we guard $0 < E_{\mathrm{next}}$ and
$0 < E_{\mathrm{prev}}$ against division and logarithm boundary defaults; for `residualError`, we
guard supremum bounds with `BddAbove`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2408_10212

/-! ### Section 4.2: Matrix Condition Number and LeVeque Stability -/

section Stability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Euclidean $L^2$-operator condition number $\kappa(T) = \|T\| \|T^{-1}\|$ of a square
matrix $T$. -/
noncomputable def condNum (T : Matrix n n ℝ) : ℝ := ‖T‖ * ‖T⁻¹‖

theorem condNum_def (T : Matrix n n ℝ) : condNum T = ‖T‖ * ‖T⁻¹‖ := by rw [condNum]

theorem condNum_nonneg (T : Matrix n n ℝ) : 0 ≤ condNum T :=
  mul_nonneg (norm_nonneg T) (norm_nonneg T⁻¹)

/-- Lower bound $1 \le \kappa(T)$ for any invertible square matrix $T$ over a nonempty index type.
-/
theorem one_le_condNum [Nonempty n] {T : Matrix n n ℝ} (hinv : IsUnit T.det) :
    1 ≤ condNum T := by
  have hmul : ‖(1 : Matrix n n ℝ)‖ ≤ ‖T‖ * ‖T⁻¹‖ := by
    calc ‖(1 : Matrix n n ℝ)‖ = ‖T * T⁻¹‖ := by rw [Matrix.mul_nonsing_inv _ hinv]
      _ ≤ ‖T‖ * ‖T⁻¹‖ := Matrix.l2_opNorm_mul T T⁻¹
  have hnorm1 : ‖(1 : Matrix n n ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact norm_one
  rw [condNum_def]
  linarith [hnorm1 ▸ hmul]

/-- Absolute perturbation bound for linear collocation systems $T (\delta V) = \delta B$:
$\|\delta V\|_2 \le \|T^{-1}\| \|\delta B\|_2$ whenever $\det(T)$ is a unit. -/
theorem norm_sol_sub_le {T : Matrix n n ℝ} (hinv : IsUnit T.det)
    {δV δB : EuclideanSpace ℝ n} (hlin : Matrix.mulVec T δV.ofLp = δB.ofLp) :
    ‖δV‖ ≤ ‖T⁻¹‖ * ‖δB‖ := by
  have h1 : δV = (EuclideanSpace.equiv n ℝ).symm (Matrix.mulVec T⁻¹ δB.ofLp) := by
    ext i
    have hmul : Matrix.mulVec T⁻¹ δB.ofLp = δV.ofLp := by
      rw [← hlin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec]
    simp [hmul]
  rw [h1]
  exact Matrix.l2_opNorm_mulVec T⁻¹ δB

/-- Relative condition-number sensitivity bound for $T V = B$ and $T (\delta V) = \delta B$:
$\frac{\|\delta V\|_2}{\|V\|_2} \le \kappa(T) \frac{\|\delta B\|_2}{\|B\|_2}$ whenever
$\det(T)$ is a unit, $V \neq 0$, and $B \neq 0$. -/
theorem rel_sol_sub_le {T : Matrix n n ℝ} (hinv : IsUnit T.det)
    {V B δV δB : EuclideanSpace ℝ n} (hV : V ≠ 0) (hB : B ≠ 0)
    (hVB : Matrix.mulVec T V.ofLp = B.ofLp) (hlin : Matrix.mulVec T δV.ofLp = δB.ofLp) :
    ‖δV‖ / ‖V‖ ≤ condNum T * (‖δB‖ / ‖B‖) := by
  have hVpos : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hB_eq : B = (EuclideanSpace.equiv n ℝ).symm (Matrix.mulVec T V.ofLp) := by
    ext i; simp [hVB]
  have hB_le : ‖B‖ ≤ ‖T‖ * ‖V‖ := by
    rw [hB_eq]
    exact Matrix.l2_opNorm_mulVec T V
  have hδV_le : ‖δV‖ ≤ ‖T⁻¹‖ * ‖δB‖ := norm_sol_sub_le hinv hlin
  have hinvB_V : ‖B‖ / ‖V‖ ≤ ‖T‖ := (div_le_iff₀ hVpos).mpr hB_le
  have hdiv : ‖δV‖ / ‖V‖ ≤ ‖T‖ * ‖T⁻¹‖ * (‖δB‖ / ‖B‖) := by
    calc ‖δV‖ / ‖V‖
        ≤ (‖T⁻¹‖ * ‖δB‖) / ‖V‖ := div_le_div_of_nonneg_right hδV_le hVpos.le
      _ = (‖B‖ / ‖V‖) * (‖T⁻¹‖ * (‖δB‖ / ‖B‖)) := by
          field_simp [hVpos.ne', hBpos.ne']
      _ ≤ ‖T‖ * (‖T⁻¹‖ * (‖δB‖ / ‖B‖)) := by
          gcongr
      _ = ‖T‖ * ‖T⁻¹‖ * (‖δB‖ / ‖B‖) := by ring
  simpa only [condNum_def] using hdiv

end Stability

/-- LeVeque numerical stability predicate for a family of $2M \times 2M$ collocation matrices
$T_J$ indexed by $M = 2^J$: there exist $C > 0$ and $M_0 \in \mathbb{N}$ such that for all $J$
with $M > M_0$, $T_J$ is invertible and $\|T_J^{-1}\|_2 \le C$. -/
def IsNumericallyStable
    (T : ∀ J : ℕ, Matrix (Fin (2 * haarM J)) (Fin (2 * haarM J)) ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∃ M₀ : ℕ, ∀ J : ℕ, M₀ < haarM J →
    IsUnit (T J).det ∧ ‖(T J)⁻¹‖ ≤ C

theorem isNumericallyStable_iff
    {T : ∀ J : ℕ, Matrix (Fin (2 * haarM J)) (Fin (2 * haarM J)) ℝ} {C : ℝ} :
    IsNumericallyStable T C ↔
      0 < C ∧ ∃ M₀ : ℕ, ∀ J : ℕ, M₀ < haarM J →
        IsUnit (T J).det ∧ ‖(T J)⁻¹‖ ≤ C := by
  rw [IsNumericallyStable]

/-- Under `IsNumericallyStable T C`, linear perturbations $T_J (\delta V) = \delta B$ for
$M = 2^J > M_0$ satisfy the uniform stability estimate $\|\delta V\|_2 \le C \|\delta B\|_2$. -/
theorem norm_sol_sub_le_of_isNumericallyStable
    {T : ∀ J : ℕ, Matrix (Fin (2 * haarM J)) (Fin (2 * haarM J)) ℝ} {C : ℝ}
    (hstab : IsNumericallyStable T C) :
    ∃ M₀ : ℕ, ∀ J : ℕ, M₀ < haarM J →
      ∀ δV δB : EuclideanSpace ℝ (Fin (2 * haarM J)),
        Matrix.mulVec (T J) δV.ofLp = δB.ofLp → ‖δV‖ ≤ C * ‖δB‖ := by
  rcases isNumericallyStable_iff.mp hstab with ⟨_, M₀, hM₀⟩
  refine ⟨M₀, fun J hJ δV δB hlin ↦ ?_⟩
  obtain ⟨hinv, hnorm⟩ := hM₀ J hJ
  exact (norm_sol_sub_le hinv hlin).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-! ### Section 5: Residual Error and Rate of Convergence -/

/-- Pointwise residual $|D^\alpha y(x) + \frac{\lambda}{x^\beta} D^\beta y(x) + f(y(x))|$
for the fractional regular $\beta$-singular BVP `P`. -/
noncomputable def residualAt (P : BetaSingularBVP) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  |caputoDerivCeil P.alpha 0 y x + (P.lam / x ^ P.beta) * caputoDerivCeil P.beta 0 y x +
    P.forcing (y x)|

theorem residualAt_def (P : BetaSingularBVP) (y : ℝ → ℝ) (x : ℝ) :
    residualAt P y x =
      |caputoDerivCeil P.alpha 0 y x + (P.lam / x ^ P.beta) * caputoDerivCeil P.beta 0 y x +
        P.forcing (y x)| := by
  rw [residualAt]

theorem residualAt_nonneg (P : BetaSingularBVP) (y : ℝ → ℝ) (x : ℝ) : 0 ≤ residualAt P y x :=
  abs_nonneg _

theorem residualAt_eq_zero_iff (P : BetaSingularBVP) (y : ℝ → ℝ) (x : ℝ) :
    residualAt P y x = 0 ↔ P.IsEqAt y x := by
  rw [residualAt_def, abs_eq_zero, BetaSingularBVP.isEqAt_iff]

/-- Supremum residual error $E_{\mathrm{res}} = \sup_{x \in (0, 1)} |D^\alpha y(x) +
\frac{\lambda}{x^\beta} D^\beta y(x) + f(y(x))|$ on the open interval $(0, 1)$. -/
noncomputable def residualError (P : BetaSingularBVP) (y : ℝ → ℝ) : ℝ :=
  sSup (residualAt P y '' Set.Ioo 0 1)

theorem residualError_def (P : BetaSingularBVP) (y : ℝ → ℝ) :
    residualError P y = sSup (residualAt P y '' Set.Ioo 0 1) := by
  rw [residualError]

theorem residualError_nonneg (P : BetaSingularBVP) (y : ℝ → ℝ) : 0 ≤ residualError P y := by
  rw [residualError_def]
  exact Real.sSup_nonneg fun r hr ↦ by
    rcases hr with ⟨x, _, rfl⟩
    exact residualAt_nonneg P y x

/-- Any pointwise residual on $(0, 1)$ is bounded above by the supremum residual error when
bounded above. -/
theorem residualAt_le_residualError {P : BetaSingularBVP} {y : ℝ → ℝ}
    (hbdd : BddAbove (residualAt P y '' Set.Ioo 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    residualAt P y x ≤ residualError P y :=
  le_csSup hbdd (Set.mem_image_of_mem _ hx)

/-- Exact solutions have zero residual error, and conversely a bounded-residual function satisfying
the boundary conditions and `residualError P y = 0` is an exact solution. -/
theorem residualError_eq_zero_iff {P : BetaSingularBVP} {y : ℝ → ℝ}
    (hbdd : BddAbove (residualAt P y '' Set.Ioo 0 1)) :
    residualError P y = 0 ↔ ∀ x ∈ Set.Ioo (0 : ℝ) 1, P.IsEqAt y x := by
  constructor
  · intro hzero x hx
    rw [← residualAt_eq_zero_iff]
    exact le_antisymm (hzero ▸ residualAt_le_residualError hbdd hx) (residualAt_nonneg P y x)
  · intro heq
    rw [residualError_def]
    refine le_antisymm (csSup_le ⟨residualAt P y (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩ ?_)
      (residualError_nonneg P y)
    rintro _ ⟨x, hx, rfl⟩
    exact le_of_eq ((residualAt_eq_zero_iff P y x).mpr (heq x hx))

/-- Empirical rate of convergence
$\mathrm{RoC} = \frac{\log(E_{\mathrm{prev}} / E_{\mathrm{next}})}{\log 2}$ across consecutive
dyadic resolution levels. -/
noncomputable def rateOfConvergence (ePrev eNext : ℝ) : ℝ :=
  Real.log (ePrev / eNext) / Real.log 2

theorem rateOfConvergence_def (ePrev eNext : ℝ) :
    rateOfConvergence ePrev eNext = Real.log (ePrev / eNext) / Real.log 2 := by
  rw [rateOfConvergence]

theorem rateOfConvergence_nonneg {ePrev eNext : ℝ} (hnext : 0 < eNext) (hle : eNext ≤ ePrev) :
    0 ≤ rateOfConvergence ePrev eNext := by
  rw [rateOfConvergence_def]
  have h1 : 1 ≤ ePrev / eNext := (one_le_div hnext).mpr hle
  exact div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num))

/-- Halving a positive residual error gives empirical convergence rate equal to $1$. -/
theorem rateOfConvergence_eq_one_of_half {eNext : ℝ} (hnext : 0 < eNext) :
    rateOfConvergence (2 * eNext) eNext = 1 := by
  rw [rateOfConvergence_def, mul_div_cancel_right₀ _ hnext.ne',
    div_self (Real.log_pos (by norm_num)).ne']

/-! ### Section 5.1–5.3: Concrete Test Cases and Classical Chandrasekhar Solution -/

/-- First benchmark fractional Lane–Emden BVP (Chandrasekhar type):
$D^\alpha y(x) + \frac{2}{x^\beta} D^\beta y(x) + y^5(x) = 0$ on $(0, 1)$ with
$y'(0) = 0$, $y(1) = \frac{\sqrt{3}}{2}$. -/
noncomputable def testCase1BVP (α β : ℝ) : BetaSingularBVP where
  alpha := α
  beta := β
  lam := 2
  forcing := fun u ↦ u ^ 5
  bcA := 0
  bcB := Real.sqrt 3 / 2
  bcC := 0
  bcD := 1

theorem testCase1BVP_def (α β : ℝ) :
    testCase1BVP α β = ⟨α, β, 2, fun u ↦ u ^ 5, 0, Real.sqrt 3 / 2, 0, 1⟩ := by
  rw [testCase1BVP]

/-- Second benchmark fractional Lane–Emden BVP (exponential-cooling Robin type):
$D^\alpha y(x) + \frac{2}{x^\beta} D^\beta y(x) + \exp(-y(x)) = 0$ on $(0, 1)$ with
$y'(0) = 0$, $2 y(1) + y'(1) = 0$. -/
noncomputable def testCase2BVP (α β : ℝ) : BetaSingularBVP where
  alpha := α
  beta := β
  lam := 2
  forcing := fun u ↦ Real.exp (-u)
  bcA := 0
  bcB := 0
  bcC := 1
  bcD := 2

theorem testCase2BVP_def (α β : ℝ) :
    testCase2BVP α β = ⟨α, β, 2, fun u ↦ Real.exp (-u), 0, 0, 1, 2⟩ := by
  rw [testCase2BVP]

/-- Third benchmark fractional Lane–Emden BVP (Poisson–Boltzmann exponential type):
$D^\alpha y(x) + \frac{1}{x^\beta} D^\beta y(x) + \exp(y(x)) = 0$ on $(0, 1)$ with
$y'(0) = 0$, $y(1) = 0$. -/
noncomputable def testCase3BVP (α β : ℝ) : BetaSingularBVP where
  alpha := α
  beta := β
  lam := 1
  forcing := fun u ↦ Real.exp u
  bcA := 0
  bcB := 0
  bcC := 0
  bcD := 1

theorem testCase3BVP_def (α β : ℝ) :
    testCase3BVP α β = ⟨α, β, 1, fun u ↦ Real.exp u, 0, 0, 0, 1⟩ := by
  rw [testCase3BVP]

/-- Exact satisfaction of the first benchmark BVP boundary conditions by `haarApproxSol` for
$1 < \alpha$. -/
theorem testCase1_haarApproxSol_hasBoundaryCond {α β : ℝ} (hα : 1 < α) (J : ℕ)
    (a : Fin (2 * haarM J) → ℝ) :
    (testCase1BVP α β).HasBoundaryCond (haarApproxSol (testCase1BVP α β) J a) :=
  haarApproxSol_hasBoundaryCond hα one_ne_zero J a

/-- Exact satisfaction of the second benchmark BVP Robin boundary conditions by `haarApproxSol`
for $1 < \alpha$. -/
theorem testCase2_haarApproxSol_hasBoundaryCond {α β : ℝ} (hα : 1 < α) (J : ℕ)
    (a : Fin (2 * haarM J) → ℝ) :
    (testCase2BVP α β).HasBoundaryCond (haarApproxSol (testCase2BVP α β) J a) :=
  haarApproxSol_hasBoundaryCond hα two_ne_zero J a

/-- Exact satisfaction of the third benchmark BVP boundary conditions by `haarApproxSol` for
$1 < \alpha$. -/
theorem testCase3_haarApproxSol_hasBoundaryCond {α β : ℝ} (hα : 1 < α) (J : ℕ)
    (a : Fin (2 * haarM J) → ℝ) :
    (testCase3BVP α β).HasBoundaryCond (haarApproxSol (testCase3BVP α β) J a) :=
  haarApproxSol_hasBoundaryCond hα one_ne_zero J a

/-- Instantiation of the UFHWCM quasilinearized collocation step on the first benchmark BVP. -/
theorem testCase1_ufhwcmStep_isQuasilinearizedAt {α β : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (J : ℕ) (yPrev : ℝ → ℝ)
    (hinv : IsUnit (collocationMatrix (testCase1BVP α β) J yPrev).det) :
    (testCase1BVP α β).HasBoundaryCond (ufhwcmStep (testCase1BVP α β) J yPrev) ∧
      ∀ j : Fin (2 * haarM J),
        IsQuasilinearizedAt (testCase1BVP α β) yPrev (ufhwcmStep (testCase1BVP α β) J yPrev)
          (collocationPoint J (j.1 + 1)) :=
  ufhwcmStep_isQuasilinearizedAt
    (BetaSingularBVP.validOrders_iff.mpr ⟨hα1, hα2, hβ0, hβ1⟩) one_ne_zero J yPrev hinv

/-- Instantiation of the UFHWCM quasilinearized collocation step on the second benchmark BVP. -/
theorem testCase2_ufhwcmStep_isQuasilinearizedAt {α β : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (J : ℕ) (yPrev : ℝ → ℝ)
    (hinv : IsUnit (collocationMatrix (testCase2BVP α β) J yPrev).det) :
    (testCase2BVP α β).HasBoundaryCond (ufhwcmStep (testCase2BVP α β) J yPrev) ∧
      ∀ j : Fin (2 * haarM J),
        IsQuasilinearizedAt (testCase2BVP α β) yPrev (ufhwcmStep (testCase2BVP α β) J yPrev)
          (collocationPoint J (j.1 + 1)) :=
  ufhwcmStep_isQuasilinearizedAt
    (BetaSingularBVP.validOrders_iff.mpr ⟨hα1, hα2, hβ0, hβ1⟩) two_ne_zero J yPrev hinv

/-- Instantiation of the UFHWCM quasilinearized collocation step on the third benchmark BVP. -/
theorem testCase3_ufhwcmStep_isQuasilinearizedAt {α β : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (J : ℕ) (yPrev : ℝ → ℝ)
    (hinv : IsUnit (collocationMatrix (testCase3BVP α β) J yPrev).det) :
    (testCase3BVP α β).HasBoundaryCond (ufhwcmStep (testCase3BVP α β) J yPrev) ∧
      ∀ j : Fin (2 * haarM J),
        IsQuasilinearizedAt (testCase3BVP α β) yPrev (ufhwcmStep (testCase3BVP α β) J yPrev)
          (collocationPoint J (j.1 + 1)) :=
  ufhwcmStep_isQuasilinearizedAt
    (BetaSingularBVP.validOrders_iff.mpr ⟨hα1, hα2, hβ0, hβ1⟩) one_ne_zero J yPrev hinv

/-- Exact evaluation of the $2 \times 2$ collocation matrix determinant for `testCase1BVP 2 1`
at $J = 0$ and constant initial guess $y^{(0)} \equiv 1$: $\det T = -\frac{2025}{512}$. -/
theorem testCase1_collocationMatrix_det :
    (collocationMatrix (testCase1BVP 2 1) 0 (fun _ ↦ (1 : ℝ))).det = -2025 / 512 := by
  let T : Matrix (Fin 2) (Fin 2) ℝ := collocationMatrix (testCase1BVP 2 1) 0 (fun _ ↦ (1 : ℝ))
  let i0 : Fin (2 * haarM 0) := ⟨0, by decide⟩
  let i1 : Fin (2 * haarM 0) := ⟨1, by decide⟩
  have hη1 : collocationPoint 0 1 = 1 / 4 := by
    rw [collocationPoint_eq (J := 0) (cl := 1) le_rfl, haarM_def]; norm_num
  have hη2 : collocationPoint 0 2 = 3 / 4 := by
    rw [collocationPoint_eq (J := 0) (cl := 2) (by decide), haarM_def]; norm_num
  have hu1 : upsilon1 0 2 = 0 := by
    rw [upsilon1_eq (by decide), haarLevel_two, haarShift_two]; norm_num
  have hu2 : upsilon2 0 2 = 1 / 2 := by
    rw [upsilon2_eq (by decide), haarLevel_two, haarShift_two]; norm_num
  have hu3 : upsilon3 0 2 = 1 := by
    rw [upsilon3_eq (by decide), haarLevel_two, haarShift_two]; norm_num
  have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [Real.Gamma_add_one two_ne_zero, show (2 : ℝ) = 1 + 1 by norm_num, hG2]; norm_num
  have hdf : deriv (testCase1BVP 2 1).forcing 1 = 5 := by
    dsimp only [testCase1BVP]
    simp [(hasDerivAt_pow 5 (1 : ℝ)).deriv]
  have hEntry (j i : Fin (2 * haarM 0)) :
      collocationMatrix (testCase1BVP 2 1) 0 (fun _ ↦ (1 : ℝ)) j i =
        uniformHaar 0 (i.1 + 1) (collocationPoint 0 (j.1 + 1)) +
          (2 / collocationPoint 0 (j.1 + 1)) *
            fracIntHaar 0 1 (i.1 + 1) (collocationPoint 0 (j.1 + 1)) +
          5 * (fracIntHaar 0 2 (i.1 + 1) (collocationPoint 0 (j.1 + 1)) -
            fracIntHaar 0 2 (i.1 + 1) 1) := by
    rw [collocationMatrix_apply, haarMatrix_apply, fracIntMatrix_apply, fracIntMatrix_apply, hdf]
    dsimp only [testCase1BVP]
    rw [Real.rpow_one, zero_div, zero_mul, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num]
  have h00 : T 0 0 = 21 / 32 := by
    change collocationMatrix (testCase1BVP 2 1) 0 (fun _ ↦ (1 : ℝ)) i0 i0 = 21 / 32
    rw [hEntry i0 i0]
    dsimp only [i0]
    rw [zero_add, hη1, uniformHaar_def, fracIntHaar_one]
    norm_num [Real.rpow_one, Real.rpow_two, hG2, hG3]
  have h01 : T 0 1 = 61 / 32 := by
    change collocationMatrix (testCase1BVP 2 1) 0 (fun _ ↦ (1 : ℝ)) i0 i1 = 61 / 32
    rw [hEntry i0 i1]
    dsimp only [i0, i1]
    rw [zero_add, show (1 : ℕ) + 1 = 2 by rfl, hη1, uniformHaar_def]
    simp_rw [fracIntHaar_def, hu1, hu2, hu3]
    norm_num [Real.rpow_one, Real.rpow_two, hG2, hG3]
  have h10 : T 1 0 = 61 / 32 := by
    change collocationMatrix (testCase1BVP 2 1) 0 (fun _ ↦ (1 : ℝ)) i1 i0 = 61 / 32
    rw [hEntry i1 i0]
    dsimp only [i0, i1]
    rw [zero_add, show (1 : ℕ) + 1 = 2 by rfl, hη2, uniformHaar_def, fracIntHaar_one]
    norm_num [Real.rpow_one, Real.rpow_two, hG2, hG3]
  have h11 : T 1 1 = -47 / 96 := by
    change collocationMatrix (testCase1BVP 2 1) 0 (fun _ ↦ (1 : ℝ)) i1 i1 = -47 / 96
    rw [hEntry i1 i1]
    dsimp only [i1]
    rw [show (1 : ℕ) + 1 = 2 by rfl, hη2, uniformHaar_def]
    simp_rw [fracIntHaar_def, hu1, hu2, hu3]
    norm_num [Real.rpow_one, Real.rpow_two, hG2, hG3]
  change T.det = -2025 / 512
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  norm_num

/-- Invertibility of the $2 \times 2$ collocation matrix for `testCase1BVP 2 1` at $J = 0$ and
$y^{(0)} \equiv 1$. -/
theorem testCase1_collocationMatrix_isUnit_det :
    IsUnit (collocationMatrix (testCase1BVP 2 1) 0 (fun _ ↦ (1 : ℝ))).det :=
  isUnit_iff_ne_zero.mpr (by rw [testCase1_collocationMatrix_det]; norm_num)

/-- Joint non-vacuity witness for `one_le_condNum` and `ufhwcmStep_isQuasilinearizedAt` on
`testCase1BVP 2 1` at $J = 0$ and $y^{(0)} \equiv 1$. -/
theorem testCase1_ufhwcmStep_nonvacuous :
    let P := testCase1BVP 2 1
    let y0 : ℝ → ℝ := fun _ ↦ 1
    IsUnit (collocationMatrix P 0 y0).det ∧
      1 ≤ condNum (collocationMatrix P 0 y0) ∧
      P.HasBoundaryCond (ufhwcmStep P 0 y0) ∧
      ∀ j : Fin (2 * haarM 0),
        IsQuasilinearizedAt P y0 (ufhwcmStep P 0 y0) (collocationPoint 0 (j.1 + 1)) := by
  have : Nonempty (Fin (2 * haarM 0)) := ⟨⟨0, by decide⟩⟩
  have hinv := testCase1_collocationMatrix_isUnit_det
  have hstep := testCase1_ufhwcmStep_isQuasilinearizedAt one_lt_two le_rfl zero_lt_one le_rfl
    0 (fun _ ↦ (1 : ℝ)) hinv
  exact ⟨hinv, one_le_condNum hinv, hstep.1, hstep.2⟩

/-- Exact classical Lane–Emden / Chandrasekhar stellar-structure solution at
$(\alpha, \beta) = (2, 1)$: $\theta(t) = (1 + t^2 / 3)^{-1 / 2}$. -/
noncomputable def chandrasekharSol (t : ℝ) : ℝ := (1 + t ^ 2 / 3) ^ (-(1 / 2 : ℝ))

theorem chandrasekharSol_def (t : ℝ) :
    chandrasekharSol t = (1 + t ^ 2 / 3) ^ (-(1 / 2 : ℝ)) := by
  rw [chandrasekharSol]

private lemma hasDerivAt_chandrasekharSol (t : ℝ) :
    HasDerivAt chandrasekharSol (-(t / 3) * (1 + t ^ 2 / 3) ^ (-(3 / 2 : ℝ))) t := by
  have hpos : 0 < 1 + t ^ 2 / 3 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 3) (2 * t / 3) t :=
    (((hasDerivAt_pow 2 t).div_const 3).const_add 1).congr_deriv (by ring)
  have hr : HasDerivAt chandrasekharSol
      ((2 * t / 3) * -(1 / 2 : ℝ) * (1 + t ^ 2 / 3) ^ (-(1 / 2 : ℝ) - 1)) t :=
    HasDerivAt.rpow_const h1 (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
  refine hr.congr_deriv ?_
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  ring

private lemma hasDerivAt_deriv_chandrasekharSol (t : ℝ) :
    HasDerivAt (deriv chandrasekharSol)
      ((-(1 / 3 : ℝ) * (1 + t ^ 2 / 3) ^ (-(3 / 2 : ℝ))) +
        (t ^ 2 / 3) * (1 + t ^ 2 / 3) ^ (-(5 / 2 : ℝ))) t := by
  have hfun : deriv chandrasekharSol = fun s : ℝ ↦ -(s / 3) * (1 + s ^ 2 / 3) ^ (-(3 / 2 : ℝ)) :=
    funext fun s ↦ (hasDerivAt_chandrasekharSol s).deriv
  rw [hfun]
  have hpos : 0 < 1 + t ^ 2 / 3 := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ -(s / 3)) (-(1 / 3 : ℝ)) t :=
    ((hasDerivAt_id' t).div_const 3).neg.congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 3) (2 * t / 3) t :=
    (((hasDerivAt_pow 2 t).div_const 3).const_add 1).congr_deriv (by ring)
  have hr := HasDerivAt.rpow_const h1 (p := -(3 / 2 : ℝ)) (Or.inl hpos.ne')
  refine (hlin.mul hr).congr_deriv ?_
  rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
  ring

/-- Global $C^3$-regularity of `chandrasekharSol`. -/
theorem contDiff_chandrasekharSol : ContDiff ℝ 3 chandrasekharSol := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hpos : 0 < 1 + t ^ 2 / 3 := by positivity
  exact (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) hpos.ne').comp t
    (contDiffAt_const.add ((contDiffAt_id.pow 2).div_const 3))

/-- Exact verification that `chandrasekharSol` solves the Chandrasekhar BVP
`testCase1BVP 2 1` on $(0, 1)$ with zero residual error. -/
theorem chandrasekharSol_isSolution : (testCase1BVP 2 1).IsSolution chandrasekharSol := by
  refine (BetaSingularBVP.isSolution_iff _ _).mpr
    ⟨(BetaSingularBVP.hasBoundaryCond_iff _ _).mpr ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · have hd0 : HasDerivWithinAt chandrasekharSol 0 (Set.Icc 0 1) 0 := by
      simpa using (hasDerivAt_chandrasekharSol 0).hasDerivWithinAt
    exact hd0.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ⟨le_rfl, zero_le_one⟩)
  · simp only [testCase1BVP, zero_mul, zero_add, one_mul]
    rw [chandrasekharSol_def, one_pow, show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      inv_div]
  · rw [BetaSingularBVP.isEqAt_two_one_iff rfl rfl, isClassicalLaneEmdenEq_def]
    dsimp only [testCase1BVP]
    have h1 : deriv chandrasekharSol x = -(x / 3) * (1 + x ^ 2 / 3) ^ (-(3 / 2 : ℝ)) :=
      (hasDerivAt_chandrasekharSol x).deriv
    have h2 : iteratedDeriv 2 chandrasekharSol x =
        (-(1 / 3 : ℝ) * (1 + x ^ 2 / 3) ^ (-(3 / 2 : ℝ))) +
          (x ^ 2 / 3) * (1 + x ^ 2 / 3) ^ (-(5 / 2 : ℝ)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hasDerivAt_deriv_chandrasekharSol x).deriv
    have hpos : 0 < 1 + x ^ 2 / 3 := by positivity
    have hpow5 : (chandrasekharSol x) ^ 5 = (1 + x ^ 2 / 3) ^ (-(5 / 2 : ℝ)) := by
      rw [chandrasekharSol_def, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hpos.le]
      congr 1; norm_num
    have hpow_rel : (1 + x ^ 2 / 3) ^ (-(3 / 2 : ℝ)) =
        (1 + x ^ 2 / 3) * (1 + x ^ 2 / 3) ^ (-(5 / 2 : ℝ)) := by
      conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + (-(5 / 2 : ℝ)) by norm_num]
      rw [Real.rpow_add hpos, Real.rpow_one]
    rw [h1, h2, hpow5, hpow_rel]
    have hx0 : x ≠ 0 := hx.1.ne'
    field_simp [hx0]
    ring

/-- Joint non-vacuity witness of the classical Chandrasekhar solution `chandrasekharSol` solving
`testCase1BVP 2 1` and simultaneously satisfying all hypotheses of the $L^2([0, 1])$ convergence
estimate `l2Norm01_haarError_le_of_contDiff`. -/
theorem testCase1_conv_nonvacuous :
    ∃ (ε : ℝ), 0 ≤ ε ∧ (testCase1BVP 2 1).ValidOrders ∧ (testCase1BVP 2 1).bcD ≠ 0 ∧
      ContDiff ℝ 3 chandrasekharSol ∧ (testCase1BVP 2 1).IsSolution chandrasekharSol ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        |caputoDerivCeil ((testCase1BVP 2 1).alpha + 1) 0 chandrasekharSol x| ≤ ε) ∧
      ∀ J : ℕ, l2Norm01 (haarError (testCase1BVP 2 1) J chandrasekharSol) ≤
        convBound (testCase1BVP 2 1) J ε (2 / Real.Gamma ((testCase1BVP 2 1).alpha + 1)) := by
  have hc3 : ContDiff ℝ 3 chandrasekharSol := contDiff_chandrasekharSol
  have hcont : ContinuousOn (fun x ↦ |iteratedDeriv 3 chandrasekharSol x|) (Set.Icc 0 1) :=
    ((hc3.continuous_iteratedDeriv 3 (by norm_num)).abs).continuousOn
  obtain ⟨xMax, _, hεmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont
  let ε : ℝ := |iteratedDeriv 3 chandrasekharSol xMax|
  have hεnn : 0 ≤ ε := abs_nonneg _
  have hcap : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |caputoDerivCeil ((testCase1BVP 2 1).alpha + 1) 0 chandrasekharSol x| ≤ ε := fun x hx ↦ by
    rw [show (testCase1BVP 2 1).alpha + 1 = ((3 : ℕ) : ℝ) by dsimp only [testCase1BVP]; norm_num,
      caputoDerivCeil_natCast]
    exact hεmax (Set.Ioo_subset_Icc_self hx)
  refine ⟨ε, hεnn,
    BetaSingularBVP.validOrders_iff.mpr ⟨by dsimp only [testCase1BVP]; norm_num,
      by dsimp only [testCase1BVP]; norm_num, by dsimp only [testCase1BVP]; norm_num,
      by dsimp only [testCase1BVP]; norm_num⟩,
    one_ne_zero, hc3, chandrasekharSol_isSolution, hcap, fun J ↦ ?_⟩
  exact l2Norm01_haarError_le_of_contDiff (by dsimp only [testCase1BVP]; norm_num)
    (by dsimp only [testCase1BVP]; norm_num) one_ne_zero hc3.contDiffOn
    ((BetaSingularBVP.isSolution_iff _ _).mp chandrasekharSol_isSolution).1
    (Or.inl rfl) hεnn hcap le_rfl J

/-- Joint non-vacuity witness at fractional order $\alpha = 3 / 2$, $\beta = 1 / 2$ for the
Robin boundary condition of `testCase2BVP (3 / 2) (1 / 2)` ($y'(0) = 0$, $2 y(1) + y'(1) = 0$)
with $y''(0) = 0$ on $y(t) = 5 / 2 - t^3$, simultaneously satisfying all hypotheses of
`l2Norm01_haarError_le_of_contDiff`. -/
theorem testCase2_fractional_conv_nonvacuous :
    let P := testCase2BVP (3 / 2) (1 / 2)
    let y : ℝ → ℝ := fun t ↦ 5 / 2 - t ^ 3
    P.ValidOrders ∧ P.bcD ≠ 0 ∧ ContDiff ℝ 3 y ∧ P.HasBoundaryCond y ∧
      iteratedDeriv 2 y 0 = 0 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, |caputoDerivCeil (P.alpha + 1) 0 y x| ≤ 12) ∧
      ∀ J : ℕ, l2Norm01 (haarError P J y) ≤
        convBound P J 12 (2 / Real.Gamma (P.alpha + 1)) := by
  let P := testCase2BVP (3 / 2) (1 / 2)
  let y : ℝ → ℝ := fun t ↦ 5 / 2 - t ^ 3
  have hd (t : ℝ) : HasDerivAt y (-(3 * t ^ 2)) t :=
    ((hasDerivAt_const t (5 / 2 : ℝ)).sub (hasDerivAt_pow 3 t)).congr_deriv (by ring)
  have hbc : P.HasBoundaryCond y := by
    refine (BetaSingularBVP.hasBoundaryCond_iff _ _).mpr ⟨?_, ?_⟩
    · rw [(hd 0).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one _ ⟨le_rfl, zero_le_one⟩)]
      dsimp only [P, testCase2BVP]
      norm_num
    · rw [(hd 1).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ ⟨zero_le_one, le_rfl⟩)]
      dsimp only [P, testCase2BVP, y]
      norm_num
  have hy2 : iteratedDeriv 2 y 0 = 0 := by
    have hd1 : deriv y = fun t : ℝ ↦ -(3 * t ^ 2) := funext fun t ↦ (hd t).deriv
    have hd2 : HasDerivAt (fun t : ℝ ↦ -(3 * t ^ 2)) (-(3 * (2 * (0 : ℝ) ^ 1))) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).neg
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]
    norm_num
  have hc3 : ContDiff ℝ 3 y := contDiff_const.sub (contDiff_id.pow 3)
  have hy2_within : iteratedDerivWithin 2 y (Set.Icc 0 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hc3.of_le (by norm_num)).contDiffAt ⟨le_rfl, zero_le_one⟩]
    exact hy2
  have hcap : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |caputoDerivCeil (P.alpha + 1) 0 y x| ≤ 12 := fun x hx ↦ by
    have hcongr : caputoDerivCeil (P.alpha + 1) 0 y x =
        caputoDerivCeil (5 / 2 : ℝ) 0 (fun t : ℝ ↦ -t ^ 3) x := by
      have hd3 : iteratedDeriv 3 y = fun _ : ℝ ↦ -6 := funext fun t ↦ by
        have hd1 : deriv y = fun s : ℝ ↦ -(3 * s ^ 2) := funext fun s ↦ (hd s).deriv
        have hd2 : deriv (deriv y) = fun s : ℝ ↦ -(6 * s) := funext fun s ↦ by
          rw [hd1]
          exact (((hasDerivAt_pow 2 s).const_mul 3).neg.congr_deriv (by ring)).deriv
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd2]
        exact (((hasDerivAt_id' t).const_mul 6).neg.congr_deriv (by ring)).deriv
      rw [show P.alpha + 1 = (5 / 2 : ℝ) by dsimp only [P, testCase2BVP]; norm_num,
        caputoDerivCeil_eq_caputoDerivOrder (n := 3) (by norm_num) (by norm_num),
        caputoDerivOrder_def,
        caputoDerivCeil_eq_caputoDerivOrder (n := 3) (by norm_num) (by norm_num),
        caputoDerivOrder_def, hd3]
      refine riemannLiouvilleIntegral_congr fun t _ ↦ ?_
      have hneg : iteratedDeriv 3 (fun u : ℝ ↦ -u ^ 3) t = -6 := by
        change iteratedDeriv 3 (-(fun u : ℝ ↦ u ^ 3)) t = -6
        rw [iteratedDeriv_neg, iteratedDeriv_pow]; norm_num
      exact hneg.symm
    have hneg : caputoDerivCeil (5 / 2 : ℝ) 0 (fun t : ℝ ↦ -t ^ 3) x =
        -caputoDerivCeil (5 / 2 : ℝ) 0 (fun t : ℝ ↦ t ^ 3) x :=
      caputoDerivCeil_neg _ _ _ _
    have hval : caputoDerivCeil (5 / 2 : ℝ) 0 (fun t : ℝ ↦ t ^ 3) x =
        (6 / Real.Gamma (3 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) := by
      rw [caputoDerivCeil_eq_caputoDerivOrder (n := 3) (by norm_num) (by norm_num),
        caputoDerivOrder_def, Nat.cast_ofNat]
      have h3 : iteratedDeriv 3 (fun t : ℝ ↦ t ^ 3) = fun _ : ℝ ↦ 6 := funext fun t ↦ by
        rw [iteratedDeriv_pow]; norm_num
      rw [h3, riemannLiouvilleIntegral_const (by norm_num) hx.1.le (6 : ℝ), sub_zero, smul_eq_mul,
        show (3 : ℝ) - 5 / 2 = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
      ring
    have hG32_pos : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hxpow : x ^ (1 / 2 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow hx.1.le hx.2.le (by norm_num)).trans_eq (Real.one_rpow _)
    have hpi : 1 < Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
    rw [hcongr, hneg, hval, abs_neg,
      abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) hG32_pos.le)
        (Real.rpow_nonneg hx.1.le _)),
      hG32]
    calc (6 / (Real.sqrt Real.pi / 2)) * x ^ (1 / 2 : ℝ)
        ≤ (6 / (Real.sqrt Real.pi / 2)) * 1 := by gcongr
      _ = 12 / Real.sqrt Real.pi := by ring
      _ ≤ 12 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hpi.le
      _ = 12 := div_one 12
  refine ⟨BetaSingularBVP.validOrders_iff.mpr
      ⟨by dsimp only [P, testCase2BVP]; norm_num, by dsimp only [P, testCase2BVP]; norm_num,
        by dsimp only [P, testCase2BVP]; norm_num, by dsimp only [P, testCase2BVP]; norm_num⟩,
    two_ne_zero, hc3, hbc, hy2, hcap, fun J ↦ ?_⟩
  exact l2Norm01_haarError_le_of_contDiff (by dsimp only [P, testCase2BVP]; norm_num)
    (by dsimp only [P, testCase2BVP]; norm_num) two_ne_zero hc3.contDiffOn hbc
    (Or.inr hy2_within) (by norm_num) hcap le_rfl J

end Papers.arxiv_2408_10212
