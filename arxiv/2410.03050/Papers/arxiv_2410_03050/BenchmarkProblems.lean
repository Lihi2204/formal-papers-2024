module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Romero, Damián Fernández, and Germán
   Ariel Torres, "Enhancing sharp augmented Lagrangian methods with smoothing techniques for
   nonlinear programming", arXiv:2410.03050 (v1), https://arxiv.org/abs/2410.03050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Formalization license: Apache-2.0.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03050.ExactAlgorithm
public import Papers.arxiv_2410_03050.PenaltyBoundedness

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Solutions of Appendix A Benchmark Problems (501–514)

Formalization under standard Lean axioms of all fourteen equality-constrained nonlinear programming
benchmark problems (Problems 501–514) catalogued in Appendix A of `arXiv:2410.03050v1`, establishing
$C^2$ smoothness of the objectives and constraints, KKT stationarity with the analytical Lagrange
multipliers, global primal optimality (and for Problem 509 positive-branch optimality alongside
global unboundedness below; for Problem 511 unique feasibility at the origin alongside failure of
LICQ and non-existence of KKT multipliers; and for Problem 512 infeasibility stationarity at the
origin).

## Main declarations

- **Coordinate helper**: `Papers.arxiv_2410_03050.spacePt`.
- **Appendix A problems & solution theorems**:
  - `prob501Obj`, `prob501Con`, `prob501_solution`.
  - `prob502Obj`, `prob502Con`, `prob502_solution`.
  - `prob503Obj`, `prob503Con`, `prob503_solution`.
  - `prob504Obj`, `prob504Con`, `prob504_solution`.
  - `prob505Obj`, `prob505Con`, `prob505_solution`.
  - `prob506Obj`, `prob506Con`, `prob506_solution`.
  - `prob507Obj`, `prob507Con`, `prob507_solution`.
  - `prob508Obj`, `prob508Con`, `prob508_solution`.
  - `prob509Obj`, `prob509Con`, `prob509_solution`.
  - `prob510Obj`, `prob510Con`, `prob510_solution`.
  - `prob511Obj`, `prob511Con`, `prob511_solution`.
  - `prob512Obj`, `prob512Con`, `prob512_solution`.
  - `prob513Obj`, `prob513Con`, `prob513_solution`.
  - `prob514Obj`, `prob514Con`, `prob514_solution`.

## Source correspondence

Corresponds to `paper_ROMERO.tex` (`arXiv:2410.03050v1`),
Appendix A (*Description of the problems 501–514*, lines 1210–1325).
-/

public section

namespace Papers.arxiv_2410_03050

open Set
open scoped Gradient InnerProductSpace ContDiff

section BenchmarkCatalog

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Three-dimensional point $(a, b, c) \in \mathbb{R}^3$. -/
def spacePt (a b c : ℝ) : E3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else c

/-- Definitional unfolding of `spacePt`. -/
theorem spacePt_def (a b c : ℝ) :
    spacePt a b c = WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else c := by
  rfl

@[simp] theorem spacePt_zero (a b c : ℝ) : spacePt a b c 0 = a := by rfl
@[simp] theorem spacePt_one (a b c : ℝ) : spacePt a b c 1 = b := by rfl
@[simp] theorem spacePt_two (a b c : ℝ) : spacePt a b c 2 = c := by rfl

private lemma gradient_eq_zero_of_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E → ℝ} {x : E}
    (hfd : HasFDerivAt ψ (0 : E →L[ℝ] ℝ) x) : ∇ ψ x = 0 :=
  (hasGradientAt_iff_hasFDerivAt.2 (by simpa using hfd)).gradient

private lemma isNLPStationaryWith_e1_of_hasDerivAt {f : E1 → ℝ} {h : E1 → E1} {x lam : E1}
    {G : ℝ → ℝ} (hG : ∀ y : E1, nlpLagrangian f h y lam = G (y 0))
    (hd : HasDerivAt G 0 (x 0)) (hx : h x = 0) :
    IsNLPStationaryWith f h x lam := by
  rw [isNLPStationaryWith_iff]
  refine ⟨?_, hx⟩
  have hfun : (fun y : E1 ↦ nlpLagrangian f h y lam) = G ∘ EuclideanSpace.proj (𝕜 := ℝ) 0 :=
    funext hG
  rw [hfun]
  refine gradient_eq_zero_of_hasFDerivAt_zero ?_
  have hcomp := HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) x hd
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  simpa using hcomp

private lemma isNLPStationaryWith_of_hasFDerivAt_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hfd : HasFDerivAt (fun y ↦ nlpLagrangian f h y lam)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x)
    (hx : h x = 0) :
    IsNLPStationaryWith f h x lam :=
  (isNLPStationaryWith_iff f h x lam).2 ⟨gradient_eq_zero_of_hasFDerivAt_zero hfd, hx⟩

private lemma contDiff_scalarDual_comp {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ scalarDual (g x)) := by
  rw [contDiff_euclidean]
  intro i
  simpa only [scalarDual_apply] using hg

private lemma contDiff_planarPt_comp {g₀ g₁ : E2 → ℝ}
    (hg₀ : ContDiff ℝ 2 g₀) (hg₁ : ContDiff ℝ 2 g₁) :
    ContDiff ℝ 2 (fun x : E2 ↦ planarPt (g₀ x) (g₁ x)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ 2 fun x : E2 ↦ planarPt (g₀ x) (g₁ x) 0
    simpa only [planarPt_zero] using hg₀
  · change ContDiff ℝ 2 fun x : E2 ↦ planarPt (g₀ x) (g₁ x) 1
    simpa only [planarPt_one] using hg₁

private lemma isPrimalOptimal_of_le {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : h xStar = 0) (hle : ∀ x, h x = 0 → f xStar ≤ f x) :
    IsPrimalOptimal f h xStar := by
  rw [isPrimalOptimal_iff]
  exact ⟨(mem_nlpFeasibleSet_iff h).2 hfeas, fun x hx ↦ hle x ((mem_nlpFeasibleSet_iff h).1 hx)⟩

/-! ### Problem 501 -/

/-- Objective of Problem 501: $f(x) = \frac{1}{2} x^2 - 2x$ on $\mathbb{R}^1$. -/
noncomputable def prob501Obj (x : E1) : ℝ := (1 / 2 : ℝ) * (x 0) ^ 2 - 2 * x 0

/-- Constraint of Problem 501: $h(x) = x(x - 1)(x + 1)$ on $\mathbb{R}^1$. -/
def prob501Con (x : E1) : E1 := scalarDual (x 0 * (x 0 - 1) * (x 0 + 1))

/-- Analytical solution of Problem 501: $x^* = 1$ is globally primal optimal and KKT-stationary
with $\lambda^* = \frac{1}{2}$. -/
theorem prob501_solution :
    ContDiff ℝ 2 prob501Obj ∧ ContDiff ℝ 2 prob501Con ∧
      IsPrimalOptimal prob501Obj prob501Con (scalarDual 1) ∧
      IsNLPStationaryWith prob501Obj prob501Con (scalarDual 1) (scalarDual (1 / 2)) := by
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf : ContDiff ℝ 2 prob501Obj :=
    (contDiff_const.mul (p0.contDiff.pow 2)).sub (contDiff_const.mul p0.contDiff)
  have hh : ContDiff ℝ 2 prob501Con := contDiff_scalarDual_comp
    ((p0.contDiff.mul (p0.contDiff.sub contDiff_const)).mul (p0.contDiff.add contDiff_const))
  have hfeas1 : prob501Con (scalarDual 1) = 0 := by ext i; simp [prob501Con]
  have hopt : IsPrimalOptimal prob501Obj prob501Con (scalarDual 1) := by
    refine isPrimalOptimal_of_le hfeas1 fun x hx ↦ ?_
    have hx0 : x 0 * (x 0 - 1) * (x 0 + 1) = 0 := by
      simpa [prob501Con] using congrArg (fun w : E1 ↦ w 0) hx
    rcases mul_eq_zero.1 hx0 with h12 | h3
    · rcases mul_eq_zero.1 h12 with h1 | h2
      · simp only [prob501Obj, scalarDual_apply, h1]
        norm_num
      · have hx1 : x 0 = 1 := sub_eq_zero.1 h2
        simp only [prob501Obj, scalarDual_apply, hx1]
        norm_num
    · have hxm1 : x 0 = -1 := by linarith
      simp only [prob501Obj, scalarDual_apply, hxm1]
      norm_num
  have hstat : IsNLPStationaryWith prob501Obj prob501Con (scalarDual 1) (scalarDual (1 / 2)) := by
    refine isNLPStationaryWith_e1_of_hasDerivAt
      (G := fun u ↦ (1 / 2 : ℝ) * u ^ 2 - 2 * u + (1 / 2 : ℝ) * (u ^ 3 - u))
      (fun y ↦ ?_) ?_ hfeas1
    · simp only [nlpLagrangian_apply, prob501Obj, prob501Con, PiLp.inner_apply, Fin.sum_univ_one,
        scalarDual_apply, RCLike.inner_apply, conj_trivial]
      ring
    · simp only [scalarDual_apply]
      have hd1 := (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 : ℝ)).fun_sub
        ((hasDerivAt_id (1 : ℝ)).const_mul 2)).fun_add
        (((hasDerivAt_pow 3 (1 : ℝ)).fun_sub (hasDerivAt_id (1 : ℝ))).const_mul (1 / 2 : ℝ))
      have hd0 : HasDerivAt
          (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 - 2 * id u + (1 / 2 : ℝ) * (u ^ 3 - id u))
          0 (1 : ℝ) := by
        convert hd1 using 1
        norm_num
      simpa only [id_eq] using hd0
  exact ⟨hf, hh, hopt, hstat⟩

/-! ### Problem 502 -/

/-- Objective of Problem 502: $f(x) = \frac{1}{2} x^2$ on $\mathbb{R}^1$. -/
noncomputable abbrev prob502Obj : E1 → ℝ := scalarQuadObj

/-- Constraint of Problem 502: $h(x) = x$ on $\mathbb{R}^1$. -/
abbrev prob502Con : E1 → E1 := scalarIdCon

/-- Analytical solution of Problem 502: $x^* = 0$ is globally primal optimal and KKT-stationary
with $\lambda^* = 0$. -/
theorem prob502_solution :
    ContDiff ℝ 2 prob502Obj ∧ ContDiff ℝ 2 prob502Con ∧
      IsPrimalOptimal prob502Obj prob502Con 0 ∧
      IsNLPStationaryWith prob502Obj prob502Con 0 0 := by
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf : ContDiff ℝ 2 prob502Obj := by
    rw [prob502Obj, scalarQuadObj_def]
    exact contDiff_const.mul (p0.contDiff.pow 2)
  have hh : ContDiff ℝ 2 prob502Con := by
    rw [prob502Con, scalarIdCon_def]
    exact contDiff_id
  have hopt : IsPrimalOptimal prob502Obj prob502Con 0 :=
    isPrimalOptimal_of_le (by simp) fun x hx ↦ by
      have hx0 : x = 0 := by simpa using hx
      rw [hx0]
  exact ⟨hf, hh, hopt, isNLPStationaryWith_scalarQuad_zero⟩

/-! ### Problem 503 -/

/-- Objective of Problem 503: $f(x_1, x_2) = x_1^2 + x_2^2$ on $\mathbb{R}^2$. -/
def prob503Obj (x : E2) : ℝ := (x 0) ^ 2 + (x 1) ^ 2

/-- Constraint of Problem 503: $h(x_1, x_2) = x_1 + x_2$ on $\mathbb{R}^2$. -/
def prob503Con (x : E2) : E1 := scalarDual (x 0 + x 1)

/-- Analytical solution of Problem 503: $x^* = (0, 0)$ is globally primal optimal and
KKT-stationary with $\lambda^* = 0$. -/
theorem prob503_solution :
    ContDiff ℝ 2 prob503Obj ∧ ContDiff ℝ 2 prob503Con ∧
      IsPrimalOptimal prob503Obj prob503Con 0 ∧
      IsNLPStationaryWith prob503Obj prob503Con 0 0 := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf : ContDiff ℝ 2 prob503Obj := (p0.contDiff.pow 2).add (p1.contDiff.pow 2)
  have hh : ContDiff ℝ 2 prob503Con := contDiff_scalarDual_comp (p0.contDiff.add p1.contDiff)
  have hfeas : prob503Con 0 = 0 := by ext i; simp [prob503Con]
  have hopt : IsPrimalOptimal prob503Obj prob503Con 0 :=
    isPrimalOptimal_of_le hfeas fun x _ ↦ by
      dsimp only [prob503Obj]
      rw [show ((0 : E2) 0) ^ 2 + ((0 : E2) 1) ^ 2 = 0 by simp]
      positivity
  have hfd : HasFDerivAt (fun y : E2 ↦ nlpLagrangian prob503Obj prob503Con y 0)
      (0 : E2 →L[ℝ] ℝ) 0 := by
    have heq : (fun y : E2 ↦ nlpLagrangian prob503Obj prob503Con y 0) = fun y ↦ ‖y‖ ^ 2 := by
      ext y; simp [prob503Obj, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [heq]
    simpa using (hasStrictFDerivAt_norm_sq (0 : E2)).hasFDerivAt
  exact ⟨hf, hh, hopt, isNLPStationaryWith_of_hasFDerivAt_zero hfd hfeas⟩

/-! ### Problem 504 -/

/-- Objective of Problem 504: $f(x) = (x^2 - 1)^2$ on $\mathbb{R}^1$. -/
def prob504Obj (x : E1) : ℝ := ((x 0) ^ 2 - 1) ^ 2

/-- Constraint of Problem 504: $h(x) = (x^2 - 1)(x^2 - 4)$ on $\mathbb{R}^1$. -/
def prob504Con (x : E1) : E1 := scalarDual (((x 0) ^ 2 - 1) * ((x 0) ^ 2 - 4))

/-- Analytical solutions of Problem 504: both $x^* = 1$ and $x^* = -1$ are globally primal optimal
and KKT-stationary with $\lambda^* = 0$. -/
theorem prob504_solution :
    ContDiff ℝ 2 prob504Obj ∧ ContDiff ℝ 2 prob504Con ∧
      IsPrimalOptimal prob504Obj prob504Con (scalarDual 1) ∧
      IsPrimalOptimal prob504Obj prob504Con (scalarDual (-1)) ∧
      IsNLPStationaryWith prob504Obj prob504Con (scalarDual 1) 0 ∧
      IsNLPStationaryWith prob504Obj prob504Con (scalarDual (-1)) 0 := by
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hsq1 : ContDiff ℝ 2 (fun x : E1 ↦ (x 0) ^ 2 - 1) :=
    (p0.contDiff.pow 2).sub contDiff_const
  have hf : ContDiff ℝ 2 prob504Obj := hsq1.pow 2
  have hh : ContDiff ℝ 2 prob504Con :=
    contDiff_scalarDual_comp (hsq1.mul ((p0.contDiff.pow 2).sub contDiff_const))
  have hfeas1 : prob504Con (scalarDual 1) = 0 := by ext i; simp [prob504Con]
  have hfeasm1 : prob504Con (scalarDual (-1)) = 0 := by ext i; simp [prob504Con]
  have hstat (s : ℝ) (hs : s ^ 2 = 1) :
      IsNLPStationaryWith prob504Obj prob504Con (scalarDual s) 0 := by
    have hf_s : prob504Con (scalarDual s) = 0 := by ext i; simp [prob504Con, hs]
    refine isNLPStationaryWith_e1_of_hasDerivAt (G := fun u ↦ (u ^ 2 - 1) ^ 2)
      (fun y ↦ by simp [prob504Obj]) ?_ hf_s
    simp only [scalarDual_apply]
    have hd := ((hasDerivAt_pow 2 s).sub_const (1 : ℝ)).pow 2
    convert hd using 1
    rw [hs]
    norm_num
  exact ⟨hf, hh,
    isPrimalOptimal_of_le hfeas1 fun x _ ↦ by
      dsimp only [prob504Obj]
      rw [show ((scalarDual 1 0) ^ 2 - 1) ^ 2 = 0 by simp]
      positivity,
    isPrimalOptimal_of_le hfeasm1 fun x _ ↦ by
      dsimp only [prob504Obj]
      rw [show ((scalarDual (-1) 0) ^ 2 - 1) ^ 2 = 0 by simp]
      positivity,
    hstat 1 (by norm_num), hstat (-1) (by norm_num)⟩

/-! ### Problem 505 -/

/-- Objective of Problem 505: $f(x_1, x_2, x_3) = x_2^3 + x_1 x_3^2$ on $\mathbb{R}^3$. -/
def prob505Obj (x : E3) : ℝ := (x 1) ^ 3 + x 0 * (x 2) ^ 2

/-- Constraint of Problem 505: $h(x_1, x_2, x_3) = x_1^2 + x_2^2 + x_3^2 - 1$ on $\mathbb{R}^3$. -/
def prob505Con (x : E3) : E1 := scalarDual ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - 1)

/-- Analytical solution of Problem 505: $x^* = (0, -1, 0)$ is globally primal optimal on the unit
sphere and KKT-stationary with $\lambda^* = \frac{3}{2}$. -/
theorem prob505_solution :
    ContDiff ℝ 2 prob505Obj ∧ ContDiff ℝ 2 prob505Con ∧
      IsPrimalOptimal prob505Obj prob505Con (spacePt 0 (-1) 0) ∧
      IsNLPStationaryWith prob505Obj prob505Con (spacePt 0 (-1) 0) (scalarDual (3 / 2)) := by
  let p0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hf : ContDiff ℝ 2 prob505Obj :=
    (p1.contDiff.pow 3).add (p0.contDiff.mul (p2.contDiff.pow 2))
  have hh : ContDiff ℝ 2 prob505Con := contDiff_scalarDual_comp
    ((((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).add (p2.contDiff.pow 2)).sub contDiff_const)
  let xStar : E3 := spacePt 0 (-1) 0
  have hfeas : prob505Con xStar = 0 := by ext i; simp [prob505Con, xStar]
  have hopt : IsPrimalOptimal prob505Obj prob505Con xStar := by
    refine isPrimalOptimal_of_le hfeas fun x hx ↦ ?_
    have hsphere : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 := by
      have h0 : prob505Con x 0 = 0 := by simp [hx]
      simp only [prob505Con, scalarDual_apply] at h0
      linarith
    have hx0_ge : -1 ≤ x 0 := by nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1_ge : -1 ≤ x 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 + 1), sq_nonneg (x 2)]
    have hterm1 : 0 ≤ (1 + x 0) * (x 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hterm2 : 0 ≤ (x 1) ^ 2 * (1 + x 1) := mul_nonneg (sq_nonneg _) (by linarith)
    simp only [prob505Obj, xStar, spacePt_zero, spacePt_one, spacePt_two]
    nlinarith [sq_nonneg (x 0)]
  have hfd : HasFDerivAt
      (fun y : E3 ↦ nlpLagrangian prob505Obj prob505Con y (scalarDual (3 / 2)))
      (0 : E3 →L[ℝ] ℝ) xStar := by
    have heq : (fun y : E3 ↦ nlpLagrangian prob505Obj prob505Con y (scalarDual (3 / 2))) =
        fun y ↦ (p1 y) ^ 3 + p0 y * (p2 y) ^ 2 +
          (3 / 2 : ℝ) * ((p0 y) ^ 2 + (p1 y) ^ 2 + (p2 y) ^ 2 - 1) := by
      ext y
      simp [prob505Obj, prob505Con, PiLp.inner_apply, p0, p1, p2, mul_comm]
    rw [heq]
    refine (((p1.hasFDerivAt.pow 3).add (p0.hasFDerivAt.mul (p2.hasFDerivAt.pow 2))).add
      (((((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).add
        (p2.hasFDerivAt.pow 2)).sub_const 1).const_mul (3 / 2 : ℝ))).congr_fderiv ?_
    ext v
    simp [xStar, p0, p1, p2]
    ring
  exact ⟨hf, hh, hopt, isNLPStationaryWith_of_hasFDerivAt_zero hfd hfeas⟩

/-! ### Problem 506 -/

/-- Objective of Problem 506: $f(x_1, x_2) = x_1 + x_2$ on $\mathbb{R}^2$. -/
def prob506Obj (x : E2) : ℝ := x 0 + x 1

/-- Constraint of Problem 506: $h(x_1, x_2) = x_1^2 + x_2^2 - 1$ on $\mathbb{R}^2$. -/
def prob506Con (x : E2) : E1 := scalarDual ((x 0) ^ 2 + (x 1) ^ 2 - 1)

/-- Analytical solution of Problem 506: $x^* = (-\frac{\sqrt{2}}{2}, -\frac{\sqrt{2}}{2})$ is
globally primal optimal and KKT-stationary with $\lambda^* = \frac{\sqrt{2}}{2}$. -/
theorem prob506_solution :
    ContDiff ℝ 2 prob506Obj ∧ ContDiff ℝ 2 prob506Con ∧
      IsPrimalOptimal prob506Obj prob506Con
        (planarPt (-Real.sqrt 2 / 2) (-Real.sqrt 2 / 2)) ∧
      IsNLPStationaryWith prob506Obj prob506Con
        (planarPt (-Real.sqrt 2 / 2) (-Real.sqrt 2 / 2)) (scalarDual (Real.sqrt 2 / 2)) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf : ContDiff ℝ 2 prob506Obj := p0.contDiff.add p1.contDiff
  have hh : ContDiff ℝ 2 prob506Con :=
    contDiff_scalarDual_comp (((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).sub contDiff_const)
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.2 (by norm_num)
  let xStar : E2 := planarPt (-s2 / 2) (-s2 / 2)
  have hfeas : prob506Con xStar = 0 := by
    ext i
    simp only [prob506Con, xStar, scalarDual_apply, planarPt_zero, planarPt_one, PiLp.zero_apply]
    nlinarith [hs2_sq]
  have hopt : IsPrimalOptimal prob506Obj prob506Con xStar := by
    refine isPrimalOptimal_of_le hfeas fun x hx ↦ ?_
    have hc : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by
      have h0 : prob506Con x 0 = 0 := by simp [hx]
      simp only [prob506Con, scalarDual_apply] at h0; linarith
    simp only [prob506Obj, xStar, planarPt_zero, planarPt_one]
    have hsq : 0 ≤ (x 0 + s2 / 2) ^ 2 + (x 1 + s2 / 2) ^ 2 := by positivity
    nlinarith [hs2_sq, hs2_pos]
  have hfd : HasFDerivAt
      (fun y : E2 ↦ nlpLagrangian prob506Obj prob506Con y (scalarDual (s2 / 2)))
      (0 : E2 →L[ℝ] ℝ) xStar := by
    have heq : (fun y : E2 ↦ nlpLagrangian prob506Obj prob506Con y (scalarDual (s2 / 2))) =
        fun y ↦ (p0 y + p1 y) + (s2 / 2) * ((p0 y) ^ 2 + (p1 y) ^ 2 - 1) := by
      ext y; simp [prob506Obj, prob506Con, PiLp.inner_apply, p0, p1, mul_comm]
    rw [heq]
    refine ((p0.hasFDerivAt.add p1.hasFDerivAt).add
      ((((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).sub_const 1).const_mul
        (s2 / 2))).congr_fderiv ?_
    ext v
    simp [xStar, p0, p1]
    ring_nf
    rw [show √2 ^ 2 = (2 : ℝ) from hs2_sq]
    ring
  exact ⟨hf, hh, hopt, isNLPStationaryWith_of_hasFDerivAt_zero hfd hfeas⟩

/-! ### Problem 507 -/

/-- Objective of Problem 507: $f(x) = x$ on $\mathbb{R}^1$. -/
def prob507Obj (x : E1) : ℝ := x 0

/-- Constraint of Problem 507: $h(x) = x^3 - x$ on $\mathbb{R}^1$. -/
def prob507Con (x : E1) : E1 := scalarDual ((x 0) ^ 3 - x 0)

/-- Analytical solution of Problem 507: $x^* = -1$ is globally primal optimal and KKT-stationary
with $\lambda^* = -\frac{1}{2}$. -/
theorem prob507_solution :
    ContDiff ℝ 2 prob507Obj ∧ ContDiff ℝ 2 prob507Con ∧
      IsPrimalOptimal prob507Obj prob507Con (scalarDual (-1)) ∧
      IsNLPStationaryWith prob507Obj prob507Con (scalarDual (-1)) (scalarDual (-1 / 2)) := by
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf : ContDiff ℝ 2 prob507Obj := p0.contDiff
  have hh : ContDiff ℝ 2 prob507Con :=
    contDiff_scalarDual_comp ((p0.contDiff.pow 3).sub p0.contDiff)
  have hfeas : prob507Con (scalarDual (-1)) = 0 := by ext i; simp [prob507Con]; norm_num
  have hopt : IsPrimalOptimal prob507Obj prob507Con (scalarDual (-1)) := by
    refine isPrimalOptimal_of_le hfeas fun x hx ↦ ?_
    have hx0 : x 0 * (x 0 - 1) * (x 0 + 1) = 0 := by
      have h0 : (x 0) ^ 3 - x 0 = 0 := by simpa [prob507Con] using congrArg (fun w : E1 ↦ w 0) hx
      linarith [show x 0 * (x 0 - 1) * (x 0 + 1) = (x 0) ^ 3 - x 0 by ring]
    simp only [prob507Obj, scalarDual_apply]
    rcases mul_eq_zero.1 hx0 with h12 | h3
    · rcases mul_eq_zero.1 h12 with h1 | h2 <;> linarith
    · linarith
  have hstat :
      IsNLPStationaryWith prob507Obj prob507Con (scalarDual (-1)) (scalarDual (-1 / 2)) := by
    refine isNLPStationaryWith_e1_of_hasDerivAt
      (G := fun u ↦ u + (-1 / 2 : ℝ) * (u ^ 3 - u))
      (fun y ↦ by simp [prob507Obj, prob507Con, PiLp.inner_apply]; ring)
      ?_ hfeas
    simp only [scalarDual_apply]
    have hd := (hasDerivAt_id (-1 : ℝ)).fun_add
      (((hasDerivAt_pow 3 (-1 : ℝ)).fun_sub (hasDerivAt_id (-1 : ℝ))).const_mul (-1 / 2 : ℝ))
    have hd0 : HasDerivAt (fun u : ℝ ↦ id u + (-1 / 2 : ℝ) * (u ^ 3 - id u)) 0 (-1 : ℝ) := by
      convert hd using 1
      norm_num
    simpa only [id_eq] using hd0
  exact ⟨hf, hh, hopt, hstat⟩

/-! ### Problem 508 -/

/-- Objective of Problem 508 (Rosenbrock): $f(x_1, x_2) = 100(x_2 - x_1^2)^2 + (1 - x_1)^2$. -/
def prob508Obj (x : E2) : ℝ := 100 * (x 1 - (x 0) ^ 2) ^ 2 + (1 - x 0) ^ 2

/-- Constraint of Problem 508: $h(x_1, x_2) = x_1 - x_2$ on $\mathbb{R}^2$. -/
def prob508Con (x : E2) : E1 := scalarDual (x 0 - x 1)

/-- Analytical solution of Problem 508: $x^* = (1, 1)$ is globally primal optimal and
KKT-stationary with $\lambda^* = 0$. -/
theorem prob508_solution :
    ContDiff ℝ 2 prob508Obj ∧ ContDiff ℝ 2 prob508Con ∧
      IsPrimalOptimal prob508Obj prob508Con (planarPt 1 1) ∧
      IsNLPStationaryWith prob508Obj prob508Con (planarPt 1 1) 0 := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf : ContDiff ℝ 2 prob508Obj :=
    (contDiff_const.mul ((p1.contDiff.sub (p0.contDiff.pow 2)).pow 2)).add
      ((contDiff_const.sub p0.contDiff).pow 2)
  have hh : ContDiff ℝ 2 prob508Con := contDiff_scalarDual_comp (p0.contDiff.sub p1.contDiff)
  have hfeas : prob508Con (planarPt 1 1) = 0 := by ext i; simp [prob508Con]
  have hopt : IsPrimalOptimal prob508Obj prob508Con (planarPt 1 1) :=
    isPrimalOptimal_of_le hfeas fun x _ ↦ by
      dsimp only [prob508Obj]
      rw [show 100 * (planarPt 1 1 1 - (planarPt 1 1 0) ^ 2) ^ 2 + (1 - planarPt 1 1 0) ^ 2 = 0
        by simp]
      positivity
  have hfd : HasFDerivAt (fun y : E2 ↦ nlpLagrangian prob508Obj prob508Con y 0)
      (0 : E2 →L[ℝ] ℝ) (planarPt 1 1) := by
    have heq : (fun y : E2 ↦ nlpLagrangian prob508Obj prob508Con y 0) =
        fun y ↦ 100 * (p1 y - (p0 y) ^ 2) ^ 2 + (1 - p0 y) ^ 2 := by
      ext y; simp [prob508Obj, p0, p1]
    rw [heq]
    have hd := (((p1.hasFDerivAt.sub (p0.hasFDerivAt.pow 2)).pow 2).const_mul 100).add
      (((hasFDerivAt_const (1 : ℝ) (planarPt 1 1)).sub p0.hasFDerivAt).pow 2)
    refine hd.congr_fderiv ?_
    ext v; simp [p0, p1]
  exact ⟨hf, hh, hopt, isNLPStationaryWith_of_hasFDerivAt_zero hfd hfeas⟩

/-! ### Problem 509 -/

/-- Objective of Problem 509: $f(x_1, x_2) = -x_1^2 x_2$ on $\mathbb{R}^2$. -/
def prob509Obj (x : E2) : ℝ := -(x 0) ^ 2 * x 1

/-- Constraint of Problem 509: $h(x_1, x_2) = 4 x_1 x_2 + x_1^2 - 108$ on $\mathbb{R}^2$. -/
def prob509Con (x : E2) : E1 := scalarDual (4 * x 0 * x 1 + (x 0) ^ 2 - 108)

/-- Analytical solution of Problem 509: $x^* = (6, 3)$ is KKT-stationary with
$\lambda^* = \frac{3}{2}$, globally minimizes $f$ over all feasible points with $x_1 \ge -12$
(in particular on the positive branch $x_1 > 0$), while $f$ is unbounded below on the negative
feasible branch. -/
theorem prob509_solution :
    ContDiff ℝ 2 prob509Obj ∧ ContDiff ℝ 2 prob509Con ∧
      IsNLPStationaryWith prob509Obj prob509Con (planarPt 6 3) (scalarDual (3 / 2)) ∧
      (∀ x ∈ nlpFeasibleSet prob509Con, -12 ≤ x 0 →
        prob509Obj (planarPt 6 3) ≤ prob509Obj x) ∧
      ∀ B : ℝ, ∃ x ∈ nlpFeasibleSet prob509Con, prob509Obj x < B := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf : ContDiff ℝ 2 prob509Obj := (p0.contDiff.pow 2).neg.mul p1.contDiff
  have hh : ContDiff ℝ 2 prob509Con := contDiff_scalarDual_comp
    ((((contDiff_const.mul p0.contDiff).mul p1.contDiff).add (p0.contDiff.pow 2)).sub
      contDiff_const)
  have hfeas : prob509Con (planarPt 6 3) = 0 := by ext i; simp [prob509Con]; norm_num
  have hfd : HasFDerivAt
      (fun y : E2 ↦ nlpLagrangian prob509Obj prob509Con y (scalarDual (3 / 2)))
      (0 : E2 →L[ℝ] ℝ) (planarPt 6 3) := by
    have heq : (fun y : E2 ↦ nlpLagrangian prob509Obj prob509Con y (scalarDual (3 / 2))) =
        fun y ↦ -(p0 y) ^ 2 * p1 y +
          (3 / 2 : ℝ) * (4 * p0 y * p1 y + (p0 y) ^ 2 - 108) := by
      ext y; simp [prob509Obj, prob509Con, PiLp.inner_apply, p0, p1, mul_comm]
    rw [heq]
    refine (((p0.hasFDerivAt.pow 2).neg.mul p1.hasFDerivAt).add
      (((((p0.hasFDerivAt.const_mul 4).mul p1.hasFDerivAt).add
        (p0.hasFDerivAt.pow 2)).sub_const 108).const_mul (3 / 2 : ℝ))).congr_fderiv ?_
    ext v; simp [p0, p1]; ring
  have hhalf : ∀ x ∈ nlpFeasibleSet prob509Con, -12 ≤ x 0 →
      prob509Obj (planarPt 6 3) ≤ prob509Obj x := fun x hx hx0 ↦ by
    rw [mem_nlpFeasibleSet_iff] at hx
    have hc : 4 * x 0 * x 1 + (x 0) ^ 2 - 108 = 0 := by
      simpa [prob509Con] using congrArg (fun w : E1 ↦ w 0) hx
    have hident : 4 * (prob509Obj x - prob509Obj (planarPt 6 3)) =
        (x 0 - 6) ^ 2 * (x 0 + 12) - x 0 * (4 * x 0 * x 1 + (x 0) ^ 2 - 108) := by
      simp only [prob509Obj, planarPt_zero, planarPt_one]; ring
    rw [hc, mul_zero, sub_zero] at hident
    have hnn : 0 ≤ (x 0 - 6) ^ 2 * (x 0 + 12) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hunbdd : ∀ B : ℝ, ∃ x ∈ nlpFeasibleSet prob509Con, prob509Obj x < B := fun B ↦ by
    let u : ℝ := -(max 13 (|B| + 13))
    have hu_lt : u ≤ -13 := by dsimp only [u]; linarith [le_max_left (13 : ℝ) (|B| + 13)]
    have hu_B : u ≤ -(|B| + 13) := by dsimp only [u]; linarith [le_max_right (13 : ℝ) (|B| + 13)]
    have hu0 : u ≠ 0 := by linarith
    have hu_ne : 4 * u ≠ 0 := by linarith
    let x : E2 := planarPt u ((108 - u ^ 2) / (4 * u))
    refine ⟨x, ?_, ?_⟩
    · rw [mem_nlpFeasibleSet_iff]; ext i
      simp only [prob509Con, x, scalarDual_apply, planarPt_zero, planarPt_one, PiLp.zero_apply]
      field_simp; ring
    · have hval : prob509Obj x = -108 + (u - 6) ^ 2 * (u + 12) / 4 := by
        simp only [prob509Obj, x, planarPt_zero, planarPt_one]; field_simp; ring
      rw [hval]
      have hsq : 16 ≤ (u - 6) ^ 2 := by nlinarith [hu_lt]
      have hneg : u + 12 < 0 := by linarith [hu_lt]
      have hprod : (u - 6) ^ 2 * (u + 12) ≤ 16 * (u + 12) :=
        mul_le_mul_of_nonpos_right hsq hneg.le
      linarith [neg_abs_le B]
  exact ⟨hf, hh, isNLPStationaryWith_of_hasFDerivAt_zero hfd hfeas, hhalf, hunbdd⟩

/-! ### Problem 510 -/

/-- Objective of Problem 510: $f(x_1, x_2, x_3) = 2 x_1 + 3 x_2 + x_3$ on $\mathbb{R}^3$. -/
def prob510Obj (x : E3) : ℝ := 2 * x 0 + 3 * x 1 + x 2

/-- Constraint of Problem 510: $h(x_1, x_2, x_3) = x_1^2 + x_2^2 + x_3^2 - 1$ on $\mathbb{R}^3$. -/
def prob510Con (x : E3) : E1 := scalarDual ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - 1)

/-- Analytical solution of Problem 510: $x^* = -\frac{\sqrt{14}}{14}(2, 3, 1)$ is globally primal
optimal and KKT-stationary with $\lambda^* = \frac{\sqrt{14}}{2}$. -/
theorem prob510_solution :
    ContDiff ℝ 2 prob510Obj ∧ ContDiff ℝ 2 prob510Con ∧
      IsPrimalOptimal prob510Obj prob510Con
        (spacePt (-Real.sqrt 14 / 7) (-3 * Real.sqrt 14 / 14) (-Real.sqrt 14 / 14)) ∧
      IsNLPStationaryWith prob510Obj prob510Con
        (spacePt (-Real.sqrt 14 / 7) (-3 * Real.sqrt 14 / 14) (-Real.sqrt 14 / 14))
        (scalarDual (Real.sqrt 14 / 2)) := by
  let p0 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hf : ContDiff ℝ 2 prob510Obj :=
    ((contDiff_const.mul p0.contDiff).add (contDiff_const.mul p1.contDiff)).add p2.contDiff
  have hh : ContDiff ℝ 2 prob510Con := contDiff_scalarDual_comp
    ((((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).add (p2.contDiff.pow 2)).sub contDiff_const)
  let s14 : ℝ := Real.sqrt 14
  have hs14_sq : s14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hs14_pos : 0 < s14 := Real.sqrt_pos.2 (by norm_num)
  let xStar : E3 := spacePt (-s14 / 7) (-3 * s14 / 14) (-s14 / 14)
  have hfeas : prob510Con xStar = 0 := by
    ext i
    simp only [prob510Con, xStar, scalarDual_apply, spacePt_zero, spacePt_one, spacePt_two,
      PiLp.zero_apply]
    nlinarith [hs14_sq]
  have hopt : IsPrimalOptimal prob510Obj prob510Con xStar := by
    refine isPrimalOptimal_of_le hfeas fun x hx ↦ ?_
    have hc : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 := by
      have h0 : prob510Con x 0 = 0 := by simp [hx]
      simp only [prob510Con, scalarDual_apply] at h0; linarith
    simp only [prob510Obj, xStar, spacePt_zero, spacePt_one, spacePt_two]
    have hsq : 0 ≤ (s14 * x 0 + 2) ^ 2 + (s14 * x 1 + 3) ^ 2 + (s14 * x 2 + 1) ^ 2 := by
      positivity
    nlinarith [hs14_sq, hs14_pos]
  have hfd : HasFDerivAt
      (fun y : E3 ↦ nlpLagrangian prob510Obj prob510Con y (scalarDual (s14 / 2)))
      (0 : E3 →L[ℝ] ℝ) xStar := by
    have heq : (fun y : E3 ↦ nlpLagrangian prob510Obj prob510Con y (scalarDual (s14 / 2))) =
        fun y ↦ (2 * p0 y + 3 * p1 y + p2 y) +
          (s14 / 2) * ((p0 y) ^ 2 + (p1 y) ^ 2 + (p2 y) ^ 2 - 1) := by
      ext y
      simp [prob510Obj, prob510Con, PiLp.inner_apply, p0, p1, p2, mul_comm]
    rw [heq]
    refine ((((p0.hasFDerivAt.const_mul 2).add (p1.hasFDerivAt.const_mul 3)).add
      p2.hasFDerivAt).add
      (((((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).add
        (p2.hasFDerivAt.pow 2)).sub_const 1).const_mul (s14 / 2))).congr_fderiv ?_
    ext v
    simp [xStar, p0, p1, p2]
    ring_nf
    rw [show √14 ^ 2 = (14 : ℝ) from hs14_sq]
    ring
  exact ⟨hf, hh, hopt, isNLPStationaryWith_of_hasFDerivAt_zero hfd hfeas⟩

/-! ### Problem 511 -/

/-- Objective of Problem 511: $f(x_1, x_2) = x_1 + x_2$ on $\mathbb{R}^2$. -/
def prob511Obj (x : E2) : ℝ := x 0 + x 1

/-- Constraints of Problem 511: $h(x_1, x_2) = ((x_1 - 1)^2 + x_2^2 - 1,
(x_1 - 2)^2 + x_2^2 - 4)$ from $\mathbb{R}^2$ to $\mathbb{R}^2$. -/
def prob511Con (x : E2) : E2 :=
  planarPt ((x 0 - 1) ^ 2 + (x 1) ^ 2 - 1) ((x 0 - 2) ^ 2 + (x 1) ^ 2 - 4)

/-- Analytical characterization of Problem 511: $x^* = (0, 0)$ is the unique feasible point (hence
globally primal optimal), while LICQ fails at $(0, 0)$ and no KKT Lagrange multiplier exists. -/
theorem prob511_solution :
    ContDiff ℝ 2 prob511Obj ∧ ContDiff ℝ 2 prob511Con ∧
      nlpFeasibleSet prob511Con = {0} ∧
      IsPrimalOptimal prob511Obj prob511Con 0 ∧
      ¬ HasConstraintGradLICQ prob511Con 0 ∧
      ¬ IsNLPStationary prob511Obj prob511Con 0 := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf : ContDiff ℝ 2 prob511Obj := p0.contDiff.add p1.contDiff
  have hh : ContDiff ℝ 2 prob511Con := contDiff_planarPt_comp
    ((((p0.contDiff.sub contDiff_const).pow 2).add (p1.contDiff.pow 2)).sub contDiff_const)
    ((((p0.contDiff.sub contDiff_const).pow 2).add (p1.contDiff.pow 2)).sub contDiff_const)
  have hset : nlpFeasibleSet prob511Con = {0} := by
    ext x
    rw [mem_nlpFeasibleSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hc0 : (x 0 - 1) ^ 2 + (x 1) ^ 2 - 1 = 0 := by
        simpa [prob511Con] using congrArg (fun w : E2 ↦ w 0) hx
      have hc1 : (x 0 - 2) ^ 2 + (x 1) ^ 2 - 4 = 0 := by
        simpa [prob511Con] using congrArg (fun w : E2 ↦ w 1) hx
      have hx0 : x 0 = 0 := by linarith
      have hx1_sq : (x 1) ^ 2 = 0 := by nlinarith
      have hx1 : x 1 = 0 := sq_eq_zero_iff.1 hx1_sq
      ext i; fin_cases i <;> simp [hx0, hx1]
    · subst hx
      ext i
      fin_cases i
      · simp [prob511Con]
      · simp [prob511Con]; norm_num
  have hopt : IsPrimalOptimal prob511Obj prob511Con 0 := by
    rw [isPrimalOptimal_iff, hset]
    exact ⟨rfl, fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx]⟩
  have hnot_stat : ¬ IsNLPStationary prob511Obj prob511Con 0 := by
    rw [isNLPStationary_iff]
    rintro ⟨lam, hstat⟩
    obtain ⟨hgrad, _⟩ := (isNLPStationaryWith_iff _ _ _ _).1 hstat
    have hfd_L : HasFDerivAt (fun y : E2 ↦ nlpLagrangian prob511Obj prob511Con y lam)
        (((1 - 2 * lam 0 - 4 * lam 1) • p0) + p1) 0 := by
      have heq : (fun y : E2 ↦ nlpLagrangian prob511Obj prob511Con y lam) =
          fun y ↦ (p0 y + p1 y) + lam 0 * ((p0 y - 1) ^ 2 + (p1 y) ^ 2 - 1) +
            lam 1 * ((p0 y - 2) ^ 2 + (p1 y) ^ 2 - 4) := by
        ext y
        simp [prob511Obj, prob511Con, PiLp.inner_apply, Fin.sum_univ_two, p0, p1]
        ring
      rw [heq]
      refine (((p0.hasFDerivAt.add p1.hasFDerivAt).add
        ((((p0.hasFDerivAt.sub_const 1).pow 2).add (p1.hasFDerivAt.pow 2)).sub_const 1
          |>.const_mul (lam 0))).add
        ((((p0.hasFDerivAt.sub_const 2).pow 2).add (p1.hasFDerivAt.pow 2)).sub_const 4
          |>.const_mul (lam 1))).congr_fderiv ?_
      ext u
      simp [p0, p1, map_zero]
      ring
    have hf0 : fderiv ℝ (fun y : E2 ↦ nlpLagrangian prob511Obj prob511Con y lam) 0 = 0 := by
      have hsymm : (InnerProductSpace.toDual ℝ E2).symm
          (fderiv ℝ (fun y : E2 ↦ nlpLagrangian prob511Obj prob511Con y lam) 0) = 0 := hgrad
      exact (InnerProductSpace.toDual ℝ E2).symm.map_eq_zero_iff.1 hsymm
    have h10 : ((((1 - 2 * lam 0 - 4 * lam 1) • p0) + p1) (planarPt 0 1) : ℝ) = 0 := by
      rw [← hfd_L.fderiv, hf0]; rfl
    simp [p0, p1] at h10
  have hnot_licq : ¬ HasConstraintGradLICQ prob511Con 0 := by
    rw [hasConstraintGradLICQ_iff_injective_adjoint (hh.differentiable two_ne_zero 0)]
    intro hinj
    let v : E2 := planarPt (-2) 1
    have hv_ne : v ≠ 0 := fun hv ↦ by
      have : (-2 : ℝ) = 0 := by simpa [v] using congrArg (fun w : E2 ↦ w 0) hv
      norm_num at this
    have hadj0 : (fderiv ℝ prob511Con 0).adjoint v = 0 := by
      refine ext_inner_right ℝ fun d ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      have hfd_con : HasFDerivAt prob511Con
          ((((-2 : ℝ) • p0).smulRight (planarPt 1 0)) +
            (((-4 : ℝ) • p0).smulRight (planarPt 0 1))) 0 := by
        have h0_fd : HasFDerivAt (fun x : E2 ↦ (p0 x - 1) ^ 2 + (p1 x) ^ 2 - 1)
            ((-2 : ℝ) • p0) 0 := by
          refine ((((p0.hasFDerivAt.sub_const 1).pow 2).add (p1.hasFDerivAt.pow 2)).sub_const
            1).congr_fderiv ?_
          ext u; simp [p0, p1]
        have h1_fd : HasFDerivAt (fun x : E2 ↦ (p0 x - 2) ^ 2 + (p1 x) ^ 2 - 4)
            ((-4 : ℝ) • p0) 0 := by
          refine ((((p0.hasFDerivAt.sub_const 2).pow 2).add (p1.hasFDerivAt.pow 2)).sub_const
            4).congr_fderiv ?_
          ext u
          simp [p0, p1, map_zero]
          norm_num
        have heq_con : prob511Con = fun x : E2 ↦
            ((p0 x - 1) ^ 2 + (p1 x) ^ 2 - 1) • planarPt 1 0 +
              ((p0 x - 2) ^ 2 + (p1 x) ^ 2 - 4) • planarPt 0 1 := by
          ext x i; fin_cases i <;> simp [prob511Con, p0, p1]
        rw [heq_con]
        exact (h0_fd.smul_const (planarPt 1 0)).add (h1_fd.smul_const (planarPt 0 1))
      rw [hfd_con.fderiv]
      simp [v, PiLp.inner_apply, Fin.sum_univ_two, p0]
      ring
    exact hv_ne (hinj (by rw [hadj0, map_zero]))
  exact ⟨hf, hh, hset, hopt, hnot_licq, hnot_stat⟩

/-! ### Problem 512 -/

/-- Objective of Problem 512: $f(x_1, x_2) = \sin(x_1 + x_2)$ on $\mathbb{R}^2$. -/
noncomputable def prob512Obj (x : E2) : ℝ := Real.sin (x 0 + x 1)

/-- Constraint of Problem 512: $h(x_1, x_2) = x_1^2 + x_2^2 - 1$ on $\mathbb{R}^2$. -/
def prob512Con (x : E2) : E1 := scalarDual ((x 0) ^ 2 + (x 1) ^ 2 - 1)

/-- Analytical solution of Problem 512: $x^* = (-\frac{\sqrt{2}}{2}, -\frac{\sqrt{2}}{2})$ is
globally primal optimal and KKT-stationary with $\lambda^* = \frac{\sqrt{2}}{2}\cos(\sqrt{2})$,
while the initial point $x^0 = (0, 0)$ is infeasibility-stationary. -/
theorem prob512_solution :
    ContDiff ℝ 2 prob512Obj ∧ ContDiff ℝ 2 prob512Con ∧
      IsPrimalOptimal prob512Obj prob512Con
        (planarPt (-Real.sqrt 2 / 2) (-Real.sqrt 2 / 2)) ∧
      IsNLPStationaryWith prob512Obj prob512Con
        (planarPt (-Real.sqrt 2 / 2) (-Real.sqrt 2 / 2))
        (scalarDual (Real.sqrt 2 / 2 * Real.cos (Real.sqrt 2))) ∧
      IsInfeasibilityStationary prob512Con 0 := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf : ContDiff ℝ 2 prob512Obj := Real.contDiff_sin.comp (p0.contDiff.add p1.contDiff)
  have hh : ContDiff ℝ 2 prob512Con :=
    contDiff_scalarDual_comp (((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).sub contDiff_const)
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_le : s2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs2_pi : s2 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  let xStar : E2 := planarPt (-s2 / 2) (-s2 / 2)
  have hfeas : prob512Con xStar = 0 := by
    ext i
    simp only [prob512Con, xStar, scalarDual_apply, planarPt_zero, planarPt_one, PiLp.zero_apply]
    nlinarith [hs2_sq]
  have hopt : IsPrimalOptimal prob512Obj prob512Con xStar := by
    refine isPrimalOptimal_of_le hfeas fun x hx ↦ ?_
    have hc : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by
      have h0 : prob512Con x 0 = 0 := by simp [hx]
      simp only [prob512Con, scalarDual_apply] at h0; linarith
    have hsum_sq : (x 0 + x 1) ^ 2 ≤ s2 ^ 2 := by
      nlinarith [hs2_sq, sq_nonneg (x 0 - x 1)]
    have habs : |x 0 + x 1| ≤ s2 := by
      have hsq := sq_le_sq.1 hsum_sq
      rwa [abs_of_nonneg (Real.sqrt_nonneg 2)] at hsq
    simp only [prob512Obj, xStar, planarPt_zero, planarPt_one]
    rw [show -s2 / 2 + -s2 / 2 = -s2 by ring]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      ((abs_le.1 habs).2.trans hs2_pi) (abs_le.1 habs).1
  let lamStar : E1 := scalarDual (s2 / 2 * Real.cos s2)
  have hfd : HasFDerivAt (fun y : E2 ↦ nlpLagrangian prob512Obj prob512Con y lamStar)
      (0 : E2 →L[ℝ] ℝ) xStar := by
    have heq : (fun y : E2 ↦ nlpLagrangian prob512Obj prob512Con y lamStar) =
        fun y ↦ Real.sin (p0 y + p1 y) +
          (s2 / 2 * Real.cos s2) * ((p0 y) ^ 2 + (p1 y) ^ 2 - 1) := by
      ext y
      simp [prob512Obj, prob512Con, lamStar, PiLp.inner_apply, p0, p1, mul_comm]
    rw [heq]
    have hsin0 := (Real.hasDerivAt_sin (p0 xStar + p1 xStar)).comp_hasFDerivAt
      (𝕜 := ℝ) xStar ((p0.hasFDerivAt (x := xStar)).add (p1.hasFDerivAt (x := xStar)))
    have hsin : HasFDerivAt (fun y : E2 ↦ Real.sin (p0 y + p1 y))
        (Real.cos (p0 xStar + p1 xStar) • (p0 + p1)) xStar := hsin0
    have hx_sum : p0 xStar + p1 xStar = -s2 := by simp [xStar, p0, p1]
    refine (hsin.add
      ((((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).sub_const 1).const_mul
        (s2 / 2 * Real.cos s2))).congr_fderiv ?_
    rw [hx_sum, Real.cos_neg]
    ext v
    simp [xStar, p0, p1]
    ring_nf
    rw [show √2 ^ 2 = (2 : ℝ) from hs2_sq]
    ring
  have hinfeas : IsInfeasibilityStationary prob512Con 0 := by
    rw [isInfeasibilityStationary_iff]
    refine gradient_eq_zero_of_hasFDerivAt_zero ?_
    have heq : (fun y : E2 ↦ ‖prob512Con y‖ ^ 2) = fun y ↦ ((p0 y) ^ 2 + (p1 y) ^ 2 - 1) ^ 2 := by
      ext y; simp [prob512Con, EuclideanSpace.real_norm_sq_eq, p0, p1]
    rw [heq]
    refine ((((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).sub_const 1).pow 2).congr_fderiv ?_
    ext v; simp [p0, p1]
  exact ⟨hf, hh, hopt, isNLPStationaryWith_of_hasFDerivAt_zero hfd hfeas, hinfeas⟩

/-! ### Problem 513 -/

/-- Objective of Problem 513: $f(x) = -x^4$ on $\mathbb{R}^1$. -/
def prob513Obj (x : E1) : ℝ := -(x 0) ^ 4

/-- Constraint of Problem 513: $h(x) = x$ on $\mathbb{R}^1$. -/
abbrev prob513Con : E1 → E1 := scalarIdCon

/-- Analytical solution of Problem 513: $x^* = 0$ is globally primal optimal and KKT-stationary
with $\lambda^* = 0$. -/
theorem prob513_solution :
    ContDiff ℝ 2 prob513Obj ∧ ContDiff ℝ 2 prob513Con ∧
      IsPrimalOptimal prob513Obj prob513Con 0 ∧
      IsNLPStationaryWith prob513Obj prob513Con 0 0 := by
  let p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf : ContDiff ℝ 2 prob513Obj := (p0.contDiff.pow 4).neg
  have hh : ContDiff ℝ 2 prob513Con := by
    rw [prob513Con, scalarIdCon_def]
    exact contDiff_id
  have hopt : IsPrimalOptimal prob513Obj prob513Con 0 :=
    isPrimalOptimal_of_le (by simp) fun x hx ↦ by
      have hx0 : x = 0 := by simpa using hx
      rw [hx0]
  have hstat : IsNLPStationaryWith prob513Obj prob513Con 0 0 := by
    refine isNLPStationaryWith_e1_of_hasDerivAt (G := fun u ↦ (-1 : ℝ) * u ^ 4)
      (fun y ↦ by simp [prob513Obj]) ?_ (by simp)
    simpa using (hasDerivAt_pow 4 (0 : ℝ)).const_mul (-1 : ℝ)
  exact ⟨hf, hh, hopt, hstat⟩

/-! ### Problem 514 -/

/-- Objective of Problem 514: $f(x_1, x_2) = \frac{1}{2}(x_1^2 + x_2^2)$ on $\mathbb{R}^2$. -/
noncomputable abbrev prob514Obj : E2 → ℝ := planarQuadObj

/-- Constraint of Problem 514: $h(x_1, x_2) = x_1 - 1$ on $\mathbb{R}^2$. -/
noncomputable abbrev prob514Con : E2 → E1 := planarLinCon

/-- Analytical solution of Problem 514: $x^* = (1, 0)$ is globally primal optimal and
KKT-stationary with $\lambda^* = -1$. -/
theorem prob514_solution :
    ContDiff ℝ 2 prob514Obj ∧ ContDiff ℝ 2 prob514Con ∧
      IsPrimalOptimal prob514Obj prob514Con (planarPt 1 0) ∧
      IsNLPStationaryWith prob514Obj prob514Con (planarPt 1 0) (scalarDual (-1)) := by
  obtain ⟨hf, hh, _, _⟩ := planarQuad_nonempty_smoothMinimizerSet_and_dualOptimalSet
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfeas : prob514Con (planarPt 1 0) = 0 := by ext i; simp
  have hopt : IsPrimalOptimal prob514Obj prob514Con (planarPt 1 0) := by
    refine isPrimalOptimal_of_le hfeas fun x hx ↦ ?_
    have hx0 : x 0 = 1 := by
      have h0 : x 0 - 1 = 0 := by simpa using congrArg (fun w : E1 ↦ w 0) hx
      linarith
    simp only [prob514Obj, planarQuadObj_apply, planarPt_zero, planarPt_one, hx0]
    nlinarith [sq_nonneg (x 1)]
  have hfd : HasFDerivAt
      (fun y : E2 ↦ nlpLagrangian prob514Obj prob514Con y (scalarDual (-1)))
      (0 : E2 →L[ℝ] ℝ) (planarPt 1 0) := by
    have heq : (fun y : E2 ↦ nlpLagrangian prob514Obj prob514Con y (scalarDual (-1))) =
        fun y ↦ (1 / 2 : ℝ) * ((p0 y) ^ 2 + (p1 y) ^ 2) + (-1 : ℝ) * (p0 y - 1) := by
      ext y; simp [prob514Obj, prob514Con, PiLp.inner_apply, p0, p1]; ring
    rw [heq]
    refine ((((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).const_mul (1 / 2 : ℝ)).add
      ((p0.hasFDerivAt.sub_const 1).const_mul (-1 : ℝ))).congr_fderiv ?_
    ext v; simp [p0, p1]
  exact ⟨hf, hh, hopt, isNLPStationaryWith_of_hasFDerivAt_zero hfd hfeas⟩

end BenchmarkCatalog

end Papers.arxiv_2410_03050
