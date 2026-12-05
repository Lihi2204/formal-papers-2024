module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Bai, Yuxing Liu, Luo Luo, "On the
   Complexity of Finite-Sum Smooth Optimization under the Polyak-{\L}ojasiewicz Condition",
   arXiv:2402.02569v1, https://arxiv.org/abs/2402.02569v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02569.Scaling
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Yue--Fang--Lin Hard-Instance Construction and Structural Properties (`arXiv:2402.02569v1`)

This module formalizes the nonconvex Polyak--Łojasiewicz hard-instance objective $g_{T,t}$ adapted
from Yue, Fang, and Lin (COLT 2023) in Section 3.1, Appendix A, and Appendix B of
`arXiv:2402.02569v1`, under standard Lean axioms:

- **Lemma B.1**: for any $\theta > 0$, the piecewise-quadratic scalar penalty
  $\psi_\theta : \mathbb{R} \to \mathbb{R}$ is $33$-smooth and satisfies $\psi_\theta'(\theta) = 0$.
- **Quadratic chain $q_{T,t}$ and hard instance $g_{T,t}$**:
  definitions of $\mathbf{b} \in \mathbb{R}^{Tt}$, $q_{T,t}$, and $g_{T,t}$, together with global
  minimum value $g_{T,t}^* = 0$ attained at $\mathbf{b}$.
- **Lemma 3.1**:
  - **(a)** zero-chain gradient support progression;
  - **(b)** $37$-smoothness of $g_{T,t}$;
  - **(c)** $\frac{1}{aT}$-Polyak--Łojasiewicz condition with $a = 19708$;
  - **(d)** initial optimality gap bound $g_{T,t}(\mathbf{0}) - g_{T,t}^* \le 3T$;
  - **(e)** prefix lower bound $g_{T,t}(\mathbf{x}) - g_{T,t}^* > 3T\delta$ on vectors supported on
    the first $Tt/2$ coordinates under the repaired block count
    $t = 2 \lfloor \frac{1}{2} \log_{8/7}(2 / (3\delta)) \rfloor$, paired with an explicit
    counterexample at $t = 72$ ($\delta = \frac{2}{3}(7/8)^{36} < 0.01$) to the literal formula
    $t = 2 \lfloor \log_{8/7}(2 / (3\delta)) \rfloor$.

## Main declarations

- `Papers.arxiv_2402_02569.plConstA`: numerical constant $a = 19708$.
- `Papers.arxiv_2402_02569.psi`, `psiDeriv`, `lemma_psi`: scalar nonconvex bump $\psi_\theta$,
  its derivative $\psi_\theta'$, and Lemma B.1.
- `Papers.arxiv_2402_02569.hardB`, `qHardPrev`, `qHard`, `qHard_eq_sum_sq`, `gHard`,
  `optVal_gHard`: hard-instance vector and objective on $\mathbb{R}^{Tt}$.
- `Papers.arxiv_2402_02569.gHard_zero_chain`, `isSmooth_gHard`, `isPL_gHard`, `gHard_zero_le`:
  Lemma 3.1(a)--(d).
- `Papers.arxiv_2402_02569.hardTParam`, `gHard_lower_bound_repaired`,
  `gHard_counterexample_t72`: Lemma 3.1(e) repaired statement and literal-formula counterexample.

## Source correspondence

- `main.tex`, lines 294--325 and 734--758 (`\label{eq:psi}`, and Lemma 3.1
  `\label{lem:basic function}`).
- `main.tex`, lines 1008--1010 (Lemma B.1 `\label{lem:psi}`).

## Formalization Notes

- In Lemma 3.1(e) (line 322), the printed block parameter
  $t = 2 \lfloor \log_{8/7}(2 / (3\delta)) \rfloor$ omits a factor of $1/2$ inside the floor
  (equivalently, base $(8/7)^2 = 64/49$ in Yue, Fang, and Lin 2023): at
  $\delta = \frac{2}{3}(7/8)^{36} \in (0, 0.01)$, the literal formula gives $t = 72$, for which
  setting the first $36T$ coordinates to $\mathbf{b}$ and the remaining $36T$ coordinates to $0$
  yields $g_{T,72}(\mathbf{x}) \le 3T(7/8)^{72} < 3T\delta$ (`gHard_counterexample_t72`). With the
  repaired parameter `hardTParam`
  ($t = 2 \lfloor \frac{1}{2} \log_{8/7}(2 / (3\delta)) \rfloor$), the bound
  $g_{T,t}(\mathbf{x}) - g_{T,t}^* > 3T\delta$ holds for all $\delta \in (0, 0.01)$
  (`gHard_lower_bound_repaired`), leaving asymptotic $\Omega(\cdot)$ lower bounds unchanged up to a
  factor of $2$.
- Line 309 has a minor display typo $k \in \{0\} \cup [T - 1]$ for the block index range, which is
  stated correctly on line 753 as $k \in \{0\} \cup [t - 1]$.
-/

public section

namespace Papers.arxiv_2402_02569

open Filter Topology BigOperators Set
open scoped RealInnerProductSpace

/-! ### Scalar penalty $\psi_\theta$ and Lemma B.1 -/

/-- Numerical constant $a = 19708$ governing the Polyak--Łojasiewicz parameter $1 / (aT)$ of
$g_{T,t}$. -/
def plConstA : ℝ := 19708

@[simp]
theorem plConstA_def : plConstA = 19708 := by rfl

/-- Piecewise-quadratic scalar penalty $\psi_\theta : \mathbb{R} \to \mathbb{R}$ with parameter
$\theta \in \mathbb{R}$. -/
noncomputable def psi (θ x : ℝ) : ℝ :=
  if x ≤ 31 / 32 * θ then 1 / 2 * x ^ 2
  else if x ≤ θ then 1 / 2 * x ^ 2 - 16 * (x - 31 / 32 * θ) ^ 2
  else if x ≤ 33 / 32 * θ then 1 / 2 * x ^ 2 - 1 / 32 * θ ^ 2 + 16 * (x - 33 / 32 * θ) ^ 2
  else 1 / 2 * x ^ 2 - 1 / 32 * θ ^ 2

theorem psi_def (θ x : ℝ) :
    psi θ x =
      if x ≤ 31 / 32 * θ then 1 / 2 * x ^ 2
      else if x ≤ θ then 1 / 2 * x ^ 2 - 16 * (x - 31 / 32 * θ) ^ 2
      else if x ≤ 33 / 32 * θ then 1 / 2 * x ^ 2 - 1 / 32 * θ ^ 2 + 16 * (x - 33 / 32 * θ) ^ 2
      else 1 / 2 * x ^ 2 - 1 / 32 * θ ^ 2 := by rfl

/-- Derivative $\psi_\theta' : \mathbb{R} \to \mathbb{R}$ of the piecewise-quadratic scalar
function $\psi_\theta$. -/
noncomputable def psiDeriv (θ x : ℝ) : ℝ :=
  if x ≤ 31 / 32 * θ then x
  else if x ≤ θ then x - 32 * (x - 31 / 32 * θ)
  else if x ≤ 33 / 32 * θ then x + 32 * (x - 33 / 32 * θ)
  else x

theorem psiDeriv_def (θ x : ℝ) :
    psiDeriv θ x =
      if x ≤ 31 / 32 * θ then x
      else if x ≤ θ then x - 32 * (x - 31 / 32 * θ)
      else if x ≤ 33 / 32 * θ then x + 32 * (x - 33 / 32 * θ)
      else x := by rfl

/-- For $\theta \ge 0$, $\psi_\theta(x) \ge 0$ for all $x \in \mathbb{R}$. -/
theorem psi_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) : 0 ≤ psi θ x := by
  rw [psi_def]; split_ifs <;> nlinarith

@[simp]
theorem psi_zero {θ : ℝ} (hθ : 0 ≤ θ) : psi θ 0 = 0 := by
  rw [psi_def]; simp [show (0 : ℝ) ≤ 31 / 32 * θ by positivity]

/-- At $x = \theta \ge 0$, $\psi_\theta(\theta) = \frac{31}{64}\theta^2$. -/
theorem psi_self {θ : ℝ} (hθ : 0 ≤ θ) : psi θ θ = 31 / 64 * θ ^ 2 := by
  rw [psi_def]; rcases eq_or_lt_of_le hθ with rfl | hpos
  · simp
  · simp only [show ¬ (θ ≤ 31 / 32 * θ) by linarith, ↓reduceIte, le_refl]; ring

/-- On $(-\infty, \frac{31}{32}\theta]$, $\psi_\theta(x) = \frac{1}{2}x^2$. -/
theorem psi_eq_half_sq_of_le {θ x : ℝ} (hx : x ≤ 31 / 32 * θ) :
    psi θ x = 1 / 2 * x ^ 2 := by
  rw [psi_def]; simp [hx]

/-- Global quadratic upper bound $\psi_\theta(x) \le \frac{1}{2}x^2$. -/
theorem psi_le_half_sq (θ x : ℝ) : psi θ x ≤ 1 / 2 * x ^ 2 := by
  rw [psi_def]; split_ifs <;> nlinarith

theorem psiDeriv_zero {θ : ℝ} (hθ : 0 ≤ θ) : psiDeriv θ 0 = 0 := by
  rw [psiDeriv_def]; simp [show (0 : ℝ) ≤ 31 / 32 * θ by positivity]

theorem psiDeriv_self {θ : ℝ} (hθ : 0 ≤ θ) : psiDeriv θ θ = 0 := by
  rw [psiDeriv_def]; rcases eq_or_lt_of_le hθ with rfl | hpos
  · simp
  · simp only [show ¬ (θ ≤ 31 / 32 * θ) by linarith, ↓reduceIte, le_refl]; ring

/-- Outside the transition interval $(\frac{31}{32}\theta, \frac{33}{32}\theta)$,
$\psi_\theta'(x) = x$. -/
theorem psiDeriv_eq_self_of_not_mem {θ x : ℝ} (hx : ¬ (31 / 32 * θ < x ∧ x < 33 / 32 * θ)) :
    psiDeriv θ x = x := by
  rw [psiDeriv_def]; split_ifs with h1 h2 h3
  · rfl
  · exact absurd ⟨lt_of_not_ge h1, by linarith⟩ hx
  · rcases eq_or_lt_of_le h3 with rfl | hlt
    · ring
    · exact absurd ⟨lt_of_not_ge h1, hlt⟩ hx
  · rfl

/-- For $\theta \ge 0$, $\psi_\theta'(x) \ge 0$ whenever $x \ge 0$. -/
theorem psiDeriv_nonneg_of_nonneg {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    0 ≤ psiDeriv θ x := by
  rw [psiDeriv_def]; split_ifs <;> linarith

/-- For $\theta \ge 0$, $x \psi_\theta'(x) \ge 0$ for all $x \in \mathbb{R}$. -/
theorem mul_psiDeriv_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) : 0 ≤ x * psiDeriv θ x := by
  rw [psiDeriv_def]; split_ifs <;> nlinarith

private theorem hasDerivAt_psi_quad1 (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 1 / 2 * z ^ 2) x x :=
  (((hasDerivAt_id' x).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

private theorem hasDerivAt_psi_quad2 (θ x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 1 / 2 * z ^ 2 - 16 * (z - 31 / 32 * θ) ^ 2)
      (x - 32 * (x - 31 / 32 * θ)) x :=
  ((hasDerivAt_psi_quad1 x).sub
    ((((hasDerivAt_id' x).sub_const (31 / 32 * θ)).pow 2).const_mul (16 : ℝ))).congr_deriv (by ring)

private theorem hasDerivAt_psi_quad3 (θ x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 1 / 2 * z ^ 2 - 1 / 32 * θ ^ 2 + 16 * (z - 33 / 32 * θ) ^ 2)
      (x + 32 * (x - 33 / 32 * θ)) x :=
  (((hasDerivAt_psi_quad1 x).sub_const (1 / 32 * θ ^ 2)).add
    ((((hasDerivAt_id' x).sub_const (33 / 32 * θ)).pow 2).const_mul (16 : ℝ))).congr_deriv (by ring)

private theorem hasDerivAt_psi_quad4 (θ x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 1 / 2 * z ^ 2 - 1 / 32 * θ ^ 2) x x :=
  (hasDerivAt_psi_quad1 x).sub_const (1 / 32 * θ ^ 2)

private theorem psi_eq_quad2_on {θ z : ℝ} (h1 : 31 / 32 * θ ≤ z) (h2 : z ≤ θ) :
    psi θ z = 1 / 2 * z ^ 2 - 16 * (z - 31 / 32 * θ) ^ 2 := by
  rw [psi_def]; rcases eq_or_lt_of_le h1 with h_eq | hlt
  · rw [← h_eq]; simp
  · simp [not_le.mpr hlt, h2]

private theorem psi_eq_quad3_on {θ z : ℝ} (hθ : 0 < θ) (h1 : θ ≤ z) (h2 : z ≤ 33 / 32 * θ) :
    psi θ z = 1 / 2 * z ^ 2 - 1 / 32 * θ ^ 2 + 16 * (z - 33 / 32 * θ) ^ 2 := by
  rw [psi_def]; have hnot1 : ¬ (z ≤ 31 / 32 * θ) := by linarith
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp only [hnot1, ↓reduceIte, le_refl]; ring
  · simp [hnot1, not_le.mpr hlt, h2]

private theorem psi_eq_quad4_on {θ z : ℝ} (hθ : 0 < θ) (h1 : 33 / 32 * θ ≤ z) :
    psi θ z = 1 / 2 * z ^ 2 - 1 / 32 * θ ^ 2 := by
  rw [psi_def]
  rcases eq_or_lt_of_le h1 with h_eq | hlt
  · rw [← h_eq]
    simp [show ¬ (33 / 32 * θ ≤ 31 / 32 * θ) by linarith, show ¬ (33 / 32 * θ ≤ θ) by linarith]
  · simp [show ¬ (z ≤ 31 / 32 * θ) by linarith, show ¬ (z ≤ θ) by linarith, not_le.mpr hlt]

private theorem hasDerivWithinAt_psi_Iic {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivWithinAt (psi θ) (psiDeriv θ x) (Iic x) x := by
  by_cases h1 : x ≤ 31 / 32 * θ
  · rw [show psiDeriv θ x = x by rw [psiDeriv_def]; simp [h1]]
    exact (hasDerivAt_psi_quad1 x).hasDerivWithinAt.congr
      (fun z hz ↦ psi_eq_half_sq_of_le (le_trans hz h1)) (psi_eq_half_sq_of_le h1)
  · push Not at h1; by_cases h2 : x ≤ θ
    · rw [show psiDeriv θ x = x - 32 * (x - 31 / 32 * θ) by
        rw [psiDeriv_def]; simp [not_le.mpr h1, h2], ← hasDerivWithinAt_inter (Ioi_mem_nhds h1)]
      exact (hasDerivAt_psi_quad2 θ x).hasDerivWithinAt.congr
        (fun z ⟨hz1, hz2⟩ ↦ psi_eq_quad2_on (le_of_lt hz2) (le_trans hz1 h2))
        (psi_eq_quad2_on h1.le h2)
    · push Not at h2; by_cases h3 : x ≤ 33 / 32 * θ
      · rw [show psiDeriv θ x = x + 32 * (x - 33 / 32 * θ) by
          rw [psiDeriv_def]; simp [not_le.mpr h1, not_le.mpr h2, h3],
          ← hasDerivWithinAt_inter (Ioi_mem_nhds h2)]
        exact (hasDerivAt_psi_quad3 θ x).hasDerivWithinAt.congr
          (fun z ⟨hz1, hz2⟩ ↦ psi_eq_quad3_on hθ (le_of_lt hz2) (le_trans hz1 h3))
          (psi_eq_quad3_on hθ h2.le h3)
      · push Not at h3
        rw [show psiDeriv θ x = x by
          rw [psiDeriv_def]; simp [not_le.mpr h1, not_le.mpr h2, not_le.mpr h3],
          ← hasDerivWithinAt_inter (Ioi_mem_nhds h3)]
        exact (hasDerivAt_psi_quad4 θ x).hasDerivWithinAt.congr
          (fun z ⟨_, hz2⟩ ↦ psi_eq_quad4_on hθ (le_of_lt hz2)) (psi_eq_quad4_on hθ h3.le)

private theorem hasDerivWithinAt_psi_Ici {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivWithinAt (psi θ) (psiDeriv θ x) (Ici x) x := by
  by_cases h1 : x < 31 / 32 * θ
  · rw [show psiDeriv θ x = x by rw [psiDeriv_def]; simp [h1.le],
      ← hasDerivWithinAt_inter (Iio_mem_nhds h1)]
    exact (hasDerivAt_psi_quad1 x).hasDerivWithinAt.congr
      (fun z ⟨_, hz2⟩ ↦ psi_eq_half_sq_of_le (le_of_lt hz2)) (psi_eq_half_sq_of_le h1.le)
  · push Not at h1; by_cases h2 : x < θ
    · have hd : psiDeriv θ x = x - 32 * (x - 31 / 32 * θ) := by
        rw [psiDeriv_def]; rcases eq_or_lt_of_le h1 with h_eq | hlt
        · rw [← h_eq]; simp
        · simp [not_le.mpr hlt, h2.le]
      rw [hd, ← hasDerivWithinAt_inter (Iio_mem_nhds h2)]
      exact (hasDerivAt_psi_quad2 θ x).hasDerivWithinAt.congr
        (fun z ⟨hz1, hz2⟩ ↦ psi_eq_quad2_on (le_trans h1 hz1) (le_of_lt hz2))
        (psi_eq_quad2_on h1 h2.le)
    · push Not at h2; by_cases h3 : x < 33 / 32 * θ
      · have hd : psiDeriv θ x = x + 32 * (x - 33 / 32 * θ) := by
          rw [psiDeriv_def]; have hnot1 : ¬ (x ≤ 31 / 32 * θ) := by linarith
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · simp only [hnot1, ↓reduceIte, le_refl]; ring
          · simp [hnot1, not_le.mpr hlt, h3.le]
        rw [hd, ← hasDerivWithinAt_inter (Iio_mem_nhds h3)]
        exact (hasDerivAt_psi_quad3 θ x).hasDerivWithinAt.congr
          (fun z ⟨hz1, hz2⟩ ↦ psi_eq_quad3_on hθ (le_trans h2 hz1) (le_of_lt hz2))
          (psi_eq_quad3_on hθ h2 h3.le)
      · push Not at h3
        have hd : psiDeriv θ x = x := by
          rw [psiDeriv_def]; rcases eq_or_lt_of_le h3 with h_eq | hlt
          · rw [← h_eq]
            simp [show ¬ (33 / 32 * θ ≤ 31 / 32 * θ) by linarith,
              show ¬ (33 / 32 * θ ≤ θ) by linarith]
          · simp [show ¬ (x ≤ 31 / 32 * θ) by linarith, show ¬ (x ≤ θ) by linarith,
              not_le.mpr hlt]
        rw [hd]
        exact (hasDerivAt_psi_quad4 θ x).hasDerivWithinAt.congr
          (fun z hz ↦ psi_eq_quad4_on hθ (le_trans h3 hz)) (psi_eq_quad4_on hθ h3)

/-- For $\theta > 0$, $\psi_\theta$ is differentiable everywhere on $\mathbb{R}$ with derivative
`psiDeriv θ`. -/
theorem hasDerivAt_psi {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (psi θ) (psiDeriv θ x) x := by
  have h := (hasDerivWithinAt_psi_Iic hθ x).union (hasDerivWithinAt_psi_Ici hθ x)
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h

/-- Global $33$-Lipschitz bound for $\psi_\theta'$ when $\theta > 0$. -/
theorem abs_psiDeriv_sub_le {θ : ℝ} (hθ : 0 < θ) (x y : ℝ) :
    |psiDeriv θ x - psiDeriv θ y| ≤ 33 * |x - y| := by
  have hle : ∀ u v : ℝ, u ≤ v → |psiDeriv θ u - psiDeriv θ v| ≤ 33 * |u - v| := fun u v huv ↦ by
    rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, abs_le, psiDeriv_def θ u, psiDeriv_def θ v]
    constructor <;> split_ifs <;> linarith
  rcases le_total x y with hxy | hyx
  · exact hle x y hxy
  · rw [abs_sub_comm (psiDeriv θ x), abs_sub_comm x y]; exact hle y x hyx

private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private theorem hasGradientAt_psi_fin1 {θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ psi θ (z 0))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ psiDeriv θ (x 0)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasFDerivAt (psi θ) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (psiDeriv θ (x 0)))
      (coord0CLM x) :=
    (hasDerivAt_psi hθ (x 0)).hasFDerivAt
  have hcomp := hd.comp x coord0CLM.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp [coord0CLM, PiLp.inner_apply, mul_comm]

/-- For $\theta > 0$, $\psi_\theta$ is differentiable with $33$-Lipschitz derivative satisfying
$\psi_\theta'(\theta) = 0$, and its lift to $\mathbb{R}^1$ is $33$-smooth. -/
theorem lemma_psi {θ : ℝ} (hθ : 0 < θ) :
    (∀ x : ℝ, HasDerivAt (psi θ) (psiDeriv θ x) x) ∧
      (∀ x y : ℝ, |psiDeriv θ x - psiDeriv θ y| ≤ 33 * |x - y|) ∧
      deriv (psi θ) θ = 0 ∧
      IsSmooth 33 (fun x : EuclideanSpace ℝ (Fin 1) ↦ psi θ (x 0)) := by
  refine ⟨hasDerivAt_psi hθ, abs_psiDeriv_sub_le hθ, ?_, ?_⟩
  · rw [(hasDerivAt_psi hθ θ).deriv, psiDeriv_self hθ.le]
  · refine (isSmooth_of_hasGradientAt (by norm_num) (hasGradientAt_psi_fin1 hθ) ?_).1
    intro x y
    have hnorm : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := by
      intro z
      have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hnorm, hnorm]
    exact abs_psiDeriv_sub_le hθ (x 0) (y 0)

/-! ### Hard-instance vector $\mathbf{b}$, chain quadratic $q_{T,t}$, and objective $g_{T,t}$ -/

/-- Blockwise geometric scale vector $\mathbf{b} \in \mathbb{R}^{Tt}$ with entries
$b_m = (7/8)^{\lfloor m / T \rfloor}$ for $T > 0$ (and $0$ when $T = 0$). -/
noncomputable def hardB (T t : ℕ) : EuclideanSpace ℝ (Fin (T * t)) :=
  WithLp.toLp 2 fun m ↦ if 0 < T then ((7 : ℝ) / 8) ^ (m.val / T) else 0

@[simp]
theorem hardB_apply {T t : ℕ} (hT : 0 < T) (m : Fin (T * t)) :
    hardB T t m = ((7 : ℝ) / 8) ^ (m.val / T) := by
  change (if 0 < T then ((7 : ℝ) / 8) ^ (m.val / T) else 0) = ((7 : ℝ) / 8) ^ (m.val / T)
  simp [hT]

theorem hardB_pos {T t : ℕ} (hT : 0 < T) (m : Fin (T * t)) : 0 < hardB T t m := by
  rw [hardB_apply hT]; positivity

theorem hardB_nonneg {T t : ℕ} (m : Fin (T * t)) : 0 ≤ hardB T t m := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact Fin.elim0 (by simpa using m)
  · exact (hardB_pos hT m).le

private noncomputable def alphaCoeff (T m : ℕ) : ℝ :=
  if m = 0 then 0 else if m % T = 0 then 7 / 8 else 1

private theorem alphaCoeff_nonneg (T m : ℕ) : 0 ≤ alphaCoeff T m := by
  unfold alphaCoeff; split_ifs <;> norm_num

private theorem alphaCoeff_le_one (T m : ℕ) : alphaCoeff T m ≤ 1 := by
  unfold alphaCoeff; split_ifs <;> norm_num

private theorem alphaCoeff_pos_of_pos (T : ℕ) {m : ℕ} (hm : 0 < m) : 0 < alphaCoeff T m := by
  unfold alphaCoeff; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne']; split_ifs <;> norm_num

/-- Weighted predecessor coordinate $\alpha_m x_{m-1}$ appearing in the chain quadratic $q_{T,t}$,
equal to $0$ at $m = 0$, $\frac{7}{8} x_{m-1}$ at block boundaries $m \equiv 0 \pmod{T}$ ($m > 0$),
and $x_{m-1}$ within blocks. -/
noncomputable def qHardPrev (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t)))
    (m : Fin (T * t)) : ℝ :=
  if hm : m.val = 0 then 0
  else if m.val % T = 0 then (7 / 8 : ℝ) * x ⟨m.val - 1, by omega⟩
  else x ⟨m.val - 1, by omega⟩

theorem qHardPrev_def (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t)))
    (m : Fin (T * t)) :
    qHardPrev T t x m =
      if hm : m.val = 0 then 0
      else if m.val % T = 0 then (7 / 8 : ℝ) * x ⟨m.val - 1, by omega⟩
      else x ⟨m.val - 1, by omega⟩ := by rfl

private theorem qHardPrev_eq_alpha {T t : ℕ} (x : EuclideanSpace ℝ (Fin (T * t)))
    (m : Fin (T * t)) :
    qHardPrev T t x m =
      if hm : m.val = 0 then 0 else alphaCoeff T m.val * x ⟨m.val - 1, by omega⟩ := by
  unfold qHardPrev alphaCoeff; split_ifs <;> simp

/-- For $T > 0$ and any positive coordinate index $m > 0$, the geometric scale vector $\mathbf{b}$
satisfies the chain recurrence $\alpha_m b_{m-1} = b_m$. -/
theorem qHardPrev_hardB {T t : ℕ} (hT : 0 < T) {m : Fin (T * t)} (hm : 0 < m.val) :
    qHardPrev T t (hardB T t) m = hardB T t m := by
  unfold qHardPrev; rw [dite_eq_right_iff.mpr fun h0 ↦ absurd h0 hm.ne']
  split_ifs with hmod
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; omega
    have hm_div : m.val / T = k := by rw [hk, Nat.mul_div_right k hT]
    have hprev_eq : m.val - 1 = (k - 1) * T + (T - 1) := by
      have hk1 : m.val = T * ((k - 1) + 1) := by rw [hk]; congr 1; omega
      have hmul : T * ((k - 1) + 1) = (k - 1) * T + T := by ring
      omega
    have hprev_div : (m.val - 1) / T = k - 1 := by
      rw [hprev_eq, Nat.mul_comm (k - 1) T, Nat.mul_add_div hT,
        Nat.div_eq_of_lt (Nat.sub_lt hT zero_lt_one), Nat.add_zero]
    rw [hardB_apply hT, hardB_apply hT, hm_div, hprev_div]
    conv_rhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
  · have hprev_eq : m.val - 1 = T * (m.val / T) + (m.val % T - 1) := by
      have := Nat.div_add_mod m.val T; have := Nat.pos_of_ne_zero hmod; omega
    have hprev_div : (m.val - 1) / T = m.val / T := by
      rw [hprev_eq, Nat.mul_add_div hT,
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hT)), Nat.add_zero]
    rw [hardB_apply hT, hardB_apply hT, hprev_div]

/-- Chain quadratic form $q_{T,t} : \mathbb{R}^{Tt} \to \mathbb{R}$ coupling consecutive coordinates
within blocks of length $T$ and across block boundaries with weight $7/8$. -/
noncomputable def qHard (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t))) : ℝ :=
  if hT : 0 < T then
    (1 / 2 : ℝ) * ∑ i : Fin t,
      (((if i.val = 0 then (0 : ℝ)
         else (7 / 8 : ℝ) * x ⟨i.val * T - 1, by have := block_index_lt i ⟨0, hT⟩; omega⟩) -
          x ⟨i.val * T, by simpa using block_index_lt i ⟨0, hT⟩⟩) ^ 2 +
        ∑ j : Fin (T - 1),
          (x ⟨i.val * T + j.val + 1, by
              have hb := block_index_lt i (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin T)
              dsimp at hb; omega⟩ -
            x ⟨i.val * T + j.val,
              block_index_lt i (⟨j.val, by have := j.isLt; omega⟩ : Fin T)⟩) ^ 2)
  else 0

private def finBlockEquiv {T t : ℕ} (hT : 0 < T) : Fin (T * t) ≃ Fin t × Fin T where
  toFun m := (⟨m.val / T, div_lt_of_lt_mul hT m.isLt⟩, ⟨m.val % T, Nat.mod_lt _ hT⟩)
  invFun p := ⟨p.1.val * T + p.2.val, block_index_lt p.1 p.2⟩
  left_inv m := Fin.ext <| by linarith [Nat.div_add_mod m.val T, Nat.mul_comm T (m.val / T)]
  right_inv := fun ⟨i, j⟩ ↦ by
    have hdiv : (i.val * T + j.val) / T = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * T + j.val) % T = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

private theorem sum_fin_block {T t : ℕ} (hT : 0 < T) (φ : Fin (T * t) → ℝ) :
    ∑ m : Fin (T * t), φ m =
      ∑ i : Fin t, ∑ j : Fin T, φ ⟨i.val * T + j.val, block_index_lt i j⟩ := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finBlockEquiv hT) φ
    (fun p ↦ φ ⟨p.1.val * T + p.2.val, block_index_lt p.1 p.2⟩) fun m ↦
    congr_arg φ ((finBlockEquiv hT).left_inv m).symm

/-- Representation of $q_{T,t}(\mathbf{x})$ for $T > 0$ as a single sum of squared coordinate
differences $\frac{1}{2} \sum_{m} (x_m - \alpha_m x_{m-1})^2$. -/
theorem qHard_eq_sum_sq {T t : ℕ} (hT : 0 < T) (x : EuclideanSpace ℝ (Fin (T * t))) :
    qHard T t x = (1 / 2 : ℝ) * ∑ m : Fin (T * t), (x m - qHardPrev T t x m) ^ 2 := by
  unfold qHard; simp only [hT, ↓reduceDIte]; congr 1; rw [sum_fin_block hT]
  obtain ⟨T', hT'⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [Nat.succ_eq_add_one] at hT'; subst hT'
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]; congr 1
  · simp only [Fin.val_zero, Nat.add_zero]; unfold qHardPrev
    by_cases hi : i.val = 0
    · simp [hi]
    · simp only [hi, Nat.mul_ne_zero hi (Nat.succ_ne_zero T'), Nat.mul_mod_left, ↓reduceIte,
        ↓reduceDIte]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ]; unfold qHardPrev
    have hne : i.val * (T' + 1) + (j.val + 1) ≠ 0 := by omega
    have hj : j.val + 1 < T' + 1 := Nat.succ_lt_succ j.isLt
    have hmod : (i.val * (T' + 1) + (j.val + 1)) % (T' + 1) ≠ 0 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]; omega
    rw [dite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne,
      ite_eq_right_iff.mpr fun hm ↦ absurd hm hmod]
    have hlt1 : i.val * (T' + 1) + (j.val + 1) - 1 < (T' + 1) * t := by
      have hb := block_index_lt i j.succ; dsimp at hb; omega
    have hlt2 : i.val * (T' + 1) + j.val < (T' + 1) * t :=
      block_index_lt i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hlt3 : i.val * (T' + 1) + j.val + 1 < (T' + 1) * t := by
      have hb := block_index_lt i j.succ; dsimp at hb; omega
    rw [show (⟨i.val * (T' + 1) + (j.val + 1) - 1, hlt1⟩ : Fin ((T' + 1) * t)) =
          ⟨i.val * (T' + 1) + j.val, hlt2⟩ from Fin.ext (by simp),
      show (⟨i.val * (T' + 1) + (j.val + 1), block_index_lt i j.succ⟩ : Fin ((T' + 1) * t)) =
          ⟨i.val * (T' + 1) + j.val + 1, hlt3⟩ from Fin.ext (by simp; omega)]

private theorem qHard_nonneg {T t : ℕ} (x : EuclideanSpace ℝ (Fin (T * t))) :
    0 ≤ qHard T t x := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [qHard]
  · rw [qHard_eq_sum_sq hT]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem qHard_zero {T t : ℕ} : qHard T t 0 = 0 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [qHard]
  · rw [qHard_eq_sum_sq hT]
    simp [show ∀ m : Fin (T * t), qHardPrev T t 0 m = 0 from fun m ↦ by
      unfold qHardPrev; split_ifs <;> simp]

/-- Hard-instance objective $g_{T,t}(\mathbf{x}) = q_{T,t}(\mathbf{b} - \mathbf{x}) +
\sum_{m} \psi_{b_m}(b_m - x_m)$ on $\mathbb{R}^{Tt}$. -/
noncomputable def gHard (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t))) : ℝ :=
  qHard T t (hardB T t - x) +
    ∑ m : Fin (T * t), psi (hardB T t m) (hardB T t m - x m)

theorem gHard_def (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t))) :
    gHard T t x =
      qHard T t (hardB T t - x) +
        ∑ m : Fin (T * t), psi (hardB T t m) (hardB T t m - x m) := by rfl

/-- Nonnegativity $g_{T,t}(\mathbf{x}) \ge 0$ for all $\mathbf{x} \in \mathbb{R}^{Tt}$. -/
theorem gHard_nonneg {T t : ℕ} (x : EuclideanSpace ℝ (Fin (T * t))) :
    0 ≤ gHard T t x := by
  rw [gHard_def]
  exact add_nonneg (qHard_nonneg _)
    (Finset.sum_nonneg fun m _ ↦ psi_nonneg (hardB_nonneg m) _)

/-- At $\mathbf{x} = \mathbf{b}$ with $T > 0$, $g_{T,t}(\mathbf{b}) = 0$. -/
theorem gHard_hardB {T t : ℕ} (hT : 0 < T) : gHard T t (hardB T t) = 0 := by
  rw [gHard_def, sub_self, qHard_zero, zero_add]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [sub_self]
  exact psi_zero (hardB_pos hT m).le

/-- Lower boundedness of $g_{T,t}$. -/
theorem isLowerBounded_gHard (T t : ℕ) : IsLowerBounded (gHard T t) :=
  isLowerBounded_of_forall_le gHard_nonneg

/-- Global minimum value $g_{T,t}^* = \inf_{\mathbf{y} \in \mathbb{R}^{Tt}} g_{T,t}(\mathbf{y}) = 0$
for $T > 0$. -/
theorem optVal_gHard {T t : ℕ} (hT : 0 < T) : optVal (gHard T t) = 0 := by
  rw [optVal_eq_of_isMin (xStar := hardB T t) fun x ↦ by
    rw [gHard_hardB hT]
    exact gHard_nonneg x]
  exact gHard_hardB hT

/-! ### Explicit gradient and structural properties of $g_{T,t}$ -/

private noncomputable def qDiff (T t : ℕ) (u : EuclideanSpace ℝ (Fin (T * t)))
    (m : Fin (T * t)) : ℝ :=
  u m - qHardPrev T t u m

private noncomputable def qDiffCLM (T t : ℕ) (m : Fin (T * t)) :
    EuclideanSpace ℝ (Fin (T * t)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ qDiff T t u m
      map_add' := fun u v ↦ by
        simp only [qDiff, PiLp.add_apply, qHardPrev_eq_alpha]
        split_ifs <;> ring
      map_smul' := fun c u ↦ by
        simp only [qDiff, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, qHardPrev_eq_alpha]
        split_ifs <;> ring }

private noncomputable def qHardGradCoord (T t : ℕ) (u : EuclideanSpace ℝ (Fin (T * t)))
    (m : Fin (T * t)) : ℝ :=
  qDiff T t u m -
    if hm : m.val + 1 < T * t then
      alphaCoeff T (m.val + 1) * qDiff T t u ⟨m.val + 1, hm⟩
    else 0

private noncomputable def qHardGrad (T t : ℕ) (u : EuclideanSpace ℝ (Fin (T * t))) :
    EuclideanSpace ℝ (Fin (T * t)) :=
  WithLp.toLp 2 fun m ↦ qHardGradCoord T t u m

private noncomputable def gTildeGrad (T t : ℕ) (u : EuclideanSpace ℝ (Fin (T * t))) :
    EuclideanSpace ℝ (Fin (T * t)) :=
  WithLp.toLp 2 fun m ↦
    qHardGradCoord T t u m + psiDeriv (hardB T t m) (u m)

private theorem sum_shift_pred {d : ℕ} (f : (m : Fin d) → m.val ≠ 0 → ℝ) :
    ∑ m : Fin d, (if hm : m.val = 0 then 0 else f m hm) =
      ∑ r : Fin d,
        (if hr : r.val + 1 < d then f ⟨r.val + 1, hr⟩ (Nat.succ_ne_zero _) else 0) := by
  rcases d with _ | d'
  · simp
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      lt_irrefl, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : r.val + 1 < d' + 1 := Nat.succ_lt_succ r.isLt
    simp only [hr, Nat.succ_ne_zero, ↓reduceDIte]
    rfl

private theorem sum_qHardGradCoord_mul (T t : ℕ)
    (u v : EuclideanSpace ℝ (Fin (T * t))) :
    ∑ m : Fin (T * t), qHardGradCoord T t u m * v m =
      ∑ m : Fin (T * t), qDiff T t u m * qDiff T t v m := by
  have h1 : ∀ m : Fin (T * t),
      qDiff T t u m * qDiff T t v m =
        qDiff T t u m * v m -
          (if hm : m.val = 0 then 0
           else alphaCoeff T m.val * qDiff T t u m * v ⟨m.val - 1, by omega⟩) := fun m ↦ by
    simp only [qDiff, qHardPrev_eq_alpha]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib]
  rw [sum_shift_pred (d := T * t)
    (fun m hm ↦ alphaCoeff T m.val * qDiff T t u m * v ⟨m.val - 1, by omega⟩),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [qHardGradCoord]; split_ifs with hr
  · rw [show (⟨r.val + 1 - 1, by omega⟩ : Fin (T * t)) = r from Fin.ext (by simp)]; ring
  · ring

private theorem hasGradientAt_gHard_aux {T t : ℕ} (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin (T * t))) :
    HasGradientAt (gHard T t) (-gTildeGrad T t (hardB T t - x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set u := hardB T t - x
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (T * t)) ↦ hardB T t - z)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (T * t)))) x := by
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin (T * t)) ↦ hardB T t)
        (0 : EuclideanSpace ℝ (Fin (T * t)) →L[ℝ] EuclideanSpace ℝ (Fin (T * t))) x :=
      hasFDerivAt_const (hardB T t) x
    exact (h1.sub (ContinuousLinearMap.id ℝ _).hasFDerivAt).congr_fderiv (zero_sub _)
  have hq_eq : qHard T t = fun z ↦ (1 / 2 : ℝ) * ∑ m : Fin (T * t), (qDiffCLM T t m z) ^ 2 :=
    funext (qHard_eq_sum_sq hT)
  have hq_fd : HasFDerivAt (qHard T t)
      ((1 / 2 : ℝ) • ∑ m : Fin (T * t), ((2 : ℝ) * qDiffCLM T t m u) • qDiffCLM T t m) u := by
    rw [hq_eq]; refine (HasFDerivAt.fun_sum fun m _ ↦ ?_).const_mul (1 / 2 : ℝ)
    refine (((hasDerivAt_id' (qDiffCLM T t m u)).pow 2).hasFDerivAt.comp u
      (qDiffCLM T t m).hasFDerivAt).congr_fderiv ?_
    ext w; simp [mul_comm]
  have hpsi_fd : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin (T * t)) ↦ ∑ m : Fin (T * t), psi (hardB T t m) (z m))
      (∑ m : Fin (T * t), psiDeriv (hardB T t m) (u m) • EuclideanSpace.proj (𝕜 := ℝ) m) u := by
    refine HasFDerivAt.fun_sum fun m _ ↦ ?_
    refine ((hasDerivAt_psi (hardB_pos hT m) (u m)).hasFDerivAt.comp u
      (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt).congr_fderiv ?_
    ext w; simp [mul_comm]
  have hg_eq : gHard T t = fun z ↦
      (fun w ↦ qHard T t w + ∑ m : Fin (T * t), psi (hardB T t m) (w m)) (hardB T t - z) := rfl
  rw [hg_eq]
  refine ((hq_fd.add hpsi_fd).comp x hsub).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, add_apply, smul_apply, sum_apply, smul_eq_mul]
  have hq_v : (1 / 2 : ℝ) * ∑ m : Fin (T * t), 2 * qDiffCLM T t m u * qDiffCLM T t m v =
      ∑ m : Fin (T * t), qHardGradCoord T t u m * v m := by
    rw [sum_qHardGradCoord_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (1 / 2 : ℝ) * (2 * qDiff T t u m * qDiff T t v m) = qDiff T t u m * qDiff T t v m; ring
  rw [hq_v]
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, gTildeGrad]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change qHardGradCoord T t u m * v m + psiDeriv (hardB T t m) (u m) * v m =
    v m * (qHardGradCoord T t u m + psiDeriv (hardB T t m) (u m)); ring

private theorem gradient_gHard_eq {T t : ℕ} (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin (T * t))) :
    gradient (gHard T t) x = -gTildeGrad T t (hardB T t - x) :=
  (hasGradientAt_gHard_aux hT x).gradient

private theorem sum_qDiff_sq_le (T t : ℕ) (w : EuclideanSpace ℝ (Fin (T * t))) :
    ∑ m : Fin (T * t), (qDiff T t w m) ^ 2 ≤ 4 * ‖w‖ ^ 2 := by
  have hpt : ∀ m : Fin (T * t),
      (qDiff T t w m) ^ 2 ≤
        2 * (w m) ^ 2 + (if hm : m.val = 0 then 0 else 2 * (w ⟨m.val - 1, by omega⟩) ^ 2) := by
    intro m; simp only [qDiff, qHardPrev_eq_alpha]; split_ifs with hm
    · nlinarith
    · have ha2 : (alphaCoeff T m.val) ^ 2 ≤ 1 := by
        nlinarith [alphaCoeff_nonneg T m.val, alphaCoeff_le_one T m.val]
      have hsq : (alphaCoeff T m.val * w ⟨m.val - 1, by omega⟩) ^ 2 ≤
          (w ⟨m.val - 1, by omega⟩) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (w ⟨m.val - 1, by omega⟩)]
      nlinarith [sq_nonneg (w m + alphaCoeff T m.val * w ⟨m.val - 1, by omega⟩)]
  have hsum1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hpt m
  rw [Finset.sum_add_distrib,
    sum_shift_pred (d := T * t) (fun m hm ↦ 2 * (w ⟨m.val - 1, by omega⟩) ^ 2)] at hsum1
  have hsum2 : ∑ r : Fin (T * t),
      (if hr : r.val + 1 < T * t then 2 * (w ⟨r.val + 1 - 1, by omega⟩) ^ 2 else 0) ≤
      ∑ r : Fin (T * t), 2 * (w r) ^ 2 := by
    refine Finset.sum_le_sum fun r _ ↦ ?_; split_ifs with hr
    · rw [show (⟨r.val + 1 - 1, by omega⟩ : Fin (T * t)) = r from Fin.ext (by simp)]
    · positivity
  have hnorm : ‖w‖ ^ 2 = ∑ r : Fin (T * t), (w r) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  rw [hnorm]
  have hsum3 : (∑ m : Fin (T * t), 2 * (w m) ^ 2) + (∑ r : Fin (T * t), 2 * (w r) ^ 2) =
      4 * ∑ r : Fin (T * t), (w r) ^ 2 := by rw [← Finset.mul_sum]; ring
  linarith

private theorem norm_qHardGrad_le (T t : ℕ) (w : EuclideanSpace ℝ (Fin (T * t))) :
    ‖qHardGrad T t w‖ ≤ 4 * ‖w‖ := by
  set z := qHardGrad T t w
  have hz_sq : ‖z‖ ^ 2 = ∑ m : Fin (T * t), qDiff T t w m * qDiff T t z m := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
    have heq : ∑ m : Fin (T * t), (z m) ^ 2 = ∑ m : Fin (T * t), qHardGradCoord T t w m * z m :=
      Finset.sum_congr rfl fun m _ ↦ by change (z m) ^ 2 = z m * z m; ring
    rw [heq, sum_qHardGradCoord_mul]
  have hbound : ∑ m : Fin (T * t), qDiff T t w m * qDiff T t z m ≤
      2 * (∑ m : Fin (T * t), (qDiff T t w m) ^ 2) +
        (1 / 8 : ℝ) * (∑ m : Fin (T * t), (qDiff T t z m) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ by
      nlinarith [sq_nonneg (2 * qDiff T t w m - (1 / 2 : ℝ) * qDiff T t z m)]
  have h16 : ‖z‖ ^ 2 ≤ (4 * ‖w‖) ^ 2 := by
    nlinarith [sum_qDiff_sq_le T t w, sum_qDiff_sq_le T t z]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h16

/-- Zero-chain gradient property of $g_{T,t}$: for $T > 0$, if $\mathrm{supp}(\mathbf{x}) \subseteq
\{1, \dots, k\}$, then $\mathrm{supp}(\nabla g_{T,t}(\mathbf{x})) \subseteq \{1, \dots, k + 1\}$. -/
theorem gHard_zero_chain {T t : ℕ} (hT : 0 < T) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (T * t))) (hx : IsSupportedPrefix k x) :
    IsSupportedPrefix (k + 1) (gradient (gHard T t) x) := by
  rw [gradient_gHard_eq hT x, isSupportedPrefix_iff]; intro m hm
  set u := hardB T t - x
  have hu_eq : ∀ r : Fin (T * t), k ≤ r.val → u r = hardB T t r := fun r hr ↦ by
    simp [u, hx.apply_eq_zero r hr]
  have hqd0 : ∀ r : Fin (T * t), k < r.val → qDiff T t u r = 0 := fun r hr ↦ by
    have hr_pos : 0 < r.val := by omega
    have hb := qHardPrev_hardB (t := t) hT hr_pos
    simp only [qDiff, qHardPrev_eq_alpha, hu_eq r (by omega),
      dite_eq_right_iff.mpr fun h0 ↦ absurd h0 hr_pos.ne',
      hu_eq ⟨r.val - 1, by omega⟩ (by simp; omega)] at hb ⊢
    linarith
  have hdnext : (if hnext : m.val + 1 < T * t then
      alphaCoeff T (m.val + 1) * qDiff T t u ⟨m.val + 1, hnext⟩ else 0) = 0 := by
    split_ifs with hnext
    · rw [hqd0 ⟨m.val + 1, hnext⟩ (by simp; omega), mul_zero]
    · rfl
  change -(qHardGradCoord T t u m + psiDeriv (hardB T t m) (u m)) = 0
  simp only [qHardGradCoord, hqd0 m (by omega), hdnext, sub_zero, hu_eq m (by omega),
    psiDeriv_self (hardB_pos hT m).le, add_zero, neg_zero]

/-- Smoothness of the hard-instance objective: for $T > 0$, $g_{T,t}$ is $37$-smooth. -/
theorem isSmooth_gHard {T t : ℕ} (hT : 0 < T) : IsSmooth 37 (gHard T t) := by
  refine (isSmooth_of_hasGradientAt (by norm_num) (hasGradientAt_gHard_aux hT) ?_).1
  intro x y
  set u := hardB T t - x; set v := hardB T t - y
  have huv_norm : ‖u - v‖ = ‖x - y‖ := by
    rw [show u - v = -(x - y) by dsimp [u, v]; abel, norm_neg]
  let psiVec : EuclideanSpace ℝ (Fin (T * t)) → EuclideanSpace ℝ (Fin (T * t)) :=
    fun z ↦ WithLp.toLp 2 fun m ↦ psiDeriv (hardB T t m) (z m)
  have hsplit : (-gTildeGrad T t u) - (-gTildeGrad T t v) =
      -(qHardGrad T t (u - v) + (psiVec u - psiVec v)) := by
    ext m
    change -(qHardGradCoord T t u m + psiDeriv (hardB T t m) (u m)) -
        -(qHardGradCoord T t v m + psiDeriv (hardB T t m) (v m)) =
      -(qHardGradCoord T t (u - v) m +
        (psiDeriv (hardB T t m) (u m) - psiDeriv (hardB T t m) (v m)))
    have hqd : ∀ r : Fin (T * t), qDiff T t (u - v) r = qDiff T t u r - qDiff T t v r :=
      fun r ↦ map_sub (qDiffCLM T t r) u v
    have hlin : qHardGradCoord T t (u - v) m =
        qHardGradCoord T t u m - qHardGradCoord T t v m := by
      simp only [qHardGradCoord, hqd]; split_ifs <;> ring
    rw [hlin]; ring
  have hpsi_lip : ‖psiVec u - psiVec v‖ ≤ 33 * ‖u - v‖ := by
    have hsq : ‖psiVec u - psiVec v‖ ^ 2 ≤ (33 * ‖u - v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      simp only [psiVec, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      simpa [mul_pow, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_psiDeriv_sub_le (hardB_pos hT m) (u m) (v m)) 2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hsplit, norm_neg]
  calc
    ‖qHardGrad T t (u - v) + (psiVec u - psiVec v)‖
        ≤ ‖qHardGrad T t (u - v)‖ + ‖psiVec u - psiVec v‖ := norm_add_le _ _
    _ ≤ 4 * ‖u - v‖ + 33 * ‖u - v‖ := add_le_add (norm_qHardGrad_le T t (u - v)) hpsi_lip
    _ = 37 * ‖x - y‖ := by rw [huv_norm]; ring

private theorem geom_sum_49_64_le (n : ℕ) :
    ∑ i ∈ Finset.range n, ((49 : ℝ) / 64) ^ i ≤ 64 / 15 := by
  rw [geom_sum_eq (by norm_num : (49 : ℝ) / 64 ≠ 1),
    show (((49 : ℝ) / 64) ^ n - 1) / (49 / 64 - 1) = 64 / 15 * (1 - ((49 : ℝ) / 64) ^ n) by ring]
  linarith [show 0 ≤ ((49 : ℝ) / 64) ^ n by positivity]

/-- Initial suboptimality bound $g_{T,t}(\mathbf{0}) - g_{T,t}^* \le 3T$ for $T > 0$. -/
theorem gHard_zero_le {T t : ℕ} (hT : 0 < T) :
    gHard T t 0 - optVal (gHard T t) ≤ 3 * (T : ℝ) := by
  rw [optVal_gHard hT, sub_zero, gHard_def, sub_zero]
  have hq : qHard T t (hardB T t) ≤ 1 / 2 := by
    rw [qHard_eq_sum_sq hT]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · rw [Finset.sum_eq_single ⟨0, Nat.mul_pos hT ht⟩]
      · simp [qHardPrev, hardB_apply hT]
      · intro m _ hm_ne
        rw [qHardPrev_hardB hT (Nat.pos_of_ne_zero fun h0 ↦ hm_ne (Fin.ext h0)), sub_self, sq]
        ring
      · intro h0; exact absurd (Finset.mem_univ _) h0
  have hpsi : ∑ m : Fin (T * t), psi (hardB T t m) (hardB T t m - (0 : EuclideanSpace ℝ _) m) ≤
      31 / 15 * (T : ℝ) := by
    rw [sum_fin_block hT]
    have hblock : ∀ i : Fin t,
        ∑ j : Fin T,
          psi (hardB T t ⟨i.val * T + j.val, block_index_lt i j⟩)
            (hardB T t ⟨i.val * T + j.val, block_index_lt i j⟩ -
              (0 : EuclideanSpace ℝ (Fin (T * t))) ⟨i.val * T + j.val, block_index_lt i j⟩) =
          (T : ℝ) * (31 / 64 * ((49 : ℝ) / 64) ^ i.val) := fun i ↦ by
      have hterm : ∀ j : Fin T,
          psi (hardB T t ⟨i.val * T + j.val, block_index_lt i j⟩)
            (hardB T t ⟨i.val * T + j.val, block_index_lt i j⟩ -
              (0 : EuclideanSpace ℝ (Fin (T * t))) ⟨i.val * T + j.val, block_index_lt i j⟩) =
            31 / 64 * ((49 : ℝ) / 64) ^ i.val := fun j ↦ by
        simp only [PiLp.zero_apply, sub_zero]
        rw [psi_self (hardB_pos hT _).le, hardB_apply hT,
          show (i.val * T + j.val) / T = i.val by
            rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, Nat.add_zero],
          ← pow_mul, mul_comm i.val 2, pow_mul]
        norm_num
      simp_rw [hterm]; simp [Finset.sum_const]
    simp_rw [hblock, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ ((49 : ℝ) / 64) ^ k)]
    nlinarith [geom_sum_49_64_le t, Nat.cast_nonneg (α := ℝ) T]
  linarith [show (1 : ℝ) ≤ T by exact_mod_cast hT]

/-! ### Polyak--Łojasiewicz condition of $g_{T,t}$ -/

private theorem inner_gTildeGrad_eq (T t : ℕ) (u : EuclideanSpace ℝ (Fin (T * t))) :
    ⟪u, gTildeGrad T t u⟫ =
      (∑ m : Fin (T * t), (qDiff T t u m) ^ 2) +
        ∑ m : Fin (T * t), u m * psiDeriv (hardB T t m) (u m) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gTildeGrad]
  have h1 : ∑ m : Fin (T * t), (qHardGradCoord T t u m + psiDeriv (hardB T t m) (u m)) * u m =
      (∑ m : Fin (T * t), qHardGradCoord T t u m * u m) +
        ∑ m : Fin (T * t), u m * psiDeriv (hardB T t m) (u m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (qHardGradCoord T t u m + psiDeriv (hardB T t m) (u m)) * u m =
      qHardGradCoord T t u m * u m + u m * psiDeriv (hardB T t m) (u m)
    ring
  rw [h1, sum_qHardGradCoord_mul]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem sum_bump_tail_le {T t : ℕ} (hT : 0 < T) (m0 : Fin (T * t))
    (S : Finset (Fin (T * t))) (hS : ∀ m ∈ S, m0.val ≤ m.val) :
    ∑ m ∈ S, (hardB T t m) ^ 2 ≤ (64 / 15 : ℝ) * (T : ℝ) * (hardB T t m0) ^ 2 := by
  classical
  have hrew : ∑ m ∈ S, (hardB T t m) ^ 2 =
      ∑ m : Fin (T * t), if m ∈ S then (hardB T t m) ^ 2 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  rw [hrew, sum_fin_block hT]
  set k0 := m0.val / T
  have hb0_sq : (hardB T t m0) ^ 2 = ((49 : ℝ) / 64) ^ k0 := by
    rw [hardB_apply hT, ← pow_mul, mul_comm k0 2, pow_mul]; norm_num
  have hblock : ∀ i : Fin t,
      (∑ j : Fin T,
        if (⟨i.val * T + j.val, block_index_lt i j⟩ : Fin (T * t)) ∈ S then
          (hardB T t ⟨i.val * T + j.val, block_index_lt i j⟩) ^ 2
        else 0) ≤
        if k0 ≤ i.val then (T : ℝ) * (hardB T t m0) ^ 2 * ((49 : ℝ) / 64) ^ (i.val - k0)
        else 0 := by
    intro i; split_ifs with hi
    · have hle_j : ∀ j : Fin T,
          (if (⟨i.val * T + j.val, block_index_lt i j⟩ : Fin (T * t)) ∈ S then
            (hardB T t ⟨i.val * T + j.val, block_index_lt i j⟩) ^ 2
           else 0) ≤ (hardB T t m0) ^ 2 * ((49 : ℝ) / 64) ^ (i.val - k0) := by
        intro j
        have hdiv : (i.val * T + j.val) / T = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hp49 : (((7 : ℝ) / 8) ^ i.val) ^ 2 = ((49 : ℝ) / 64) ^ i.val := by
          rw [← pow_mul, mul_comm i.val 2, pow_mul]; norm_num
        have hval : (hardB T t ⟨i.val * T + j.val, block_index_lt i j⟩) ^ 2 =
            (hardB T t m0) ^ 2 * ((49 : ℝ) / 64) ^ (i.val - k0) := by
          rw [hardB_apply hT, hdiv, hp49, hb0_sq, ← pow_add, Nat.add_sub_of_le hi]
        split_ifs
        · exact hval.le
        · positivity
      refine (Finset.sum_le_sum fun j _ ↦ hle_j j).trans_eq ?_
      simp [Finset.sum_const, mul_assoc]
    · refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
      have hnot : (⟨i.val * T + j.val, block_index_lt i j⟩ : Fin (T * t)) ∉ S := by
        intro hmS
        have hdiv_le : k0 ≤ (i.val * T + j.val) / T := Nat.div_le_div_right (hS _ hmS)
        have hdiv : (i.val * T + j.val) / T = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        exact hi (hdiv ▸ hdiv_le)
      simp [hnot]
  have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hblock i
  have hsum2 : (∑ i : Fin t,
      if k0 ≤ i.val then (T : ℝ) * (hardB T t m0) ^ 2 * ((49 : ℝ) / 64) ^ (i.val - k0)
      else 0) ≤
      (T : ℝ) * (hardB T t m0) ^ 2 * ∑ r ∈ Finset.range t, ((49 : ℝ) / 64) ^ r := by
    rw [Fin.sum_univ_eq_sum_range
      (fun n ↦ if k0 ≤ n then (T : ℝ) * (hardB T t m0) ^ 2 * ((49 : ℝ) / 64) ^ (n - k0) else 0),
      ← Finset.sum_filter]
    have hsub : (Finset.range t).filter (fun n ↦ k0 ≤ n) ⊆
        (Finset.range t).image (fun r ↦ k0 + r) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hn ⊢
      exact ⟨n - k0, (Nat.sub_le n k0).trans_lt hn.1, Nat.add_sub_of_le hn.2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq ?_
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega), ← Finset.mul_sum]
    simp
  have hgeom := geom_sum_49_64_le t
  have hprod_nn : 0 ≤ (T : ℝ) * (hardB T t m0) ^ 2 := by positivity
  nlinarith

private theorem grad_lower_subcaseA {T t : ℕ} (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin (T * t))) (m0 : Fin (T * t))
    (hm0 : 31 / 32 * hardB T t m0 < u m0)
    (hmin : ∀ m : Fin (T * t), m.val < m0.val → u m ≤ 31 / 32 * hardB T t m)
    (hd0 : qDiff T t u m0 < 1 / 8 * hardB T t m0) :
    1 / 16 * hardB T t m0 ≤ ‖gTildeGrad T t u‖ := by
  have hb0_pos : 0 < hardB T t m0 := hardB_pos hT m0
  have hm0_pos : 0 < m0.val := by
    rcases Nat.eq_zero_or_pos m0.val with h0 | hp
    · exfalso; have hd_eq : qDiff T t u m0 = u m0 := by simp [qDiff, qHardPrev, h0]
      linarith
    · exact hp
  let m1 : Fin (T * t) := ⟨m0.val - 1, by omega⟩
  have hau1 : 27 / 32 * hardB T t m0 < alphaCoeff T m0.val * u m1 := by
    have hd_eq : qDiff T t u m0 = u m0 - alphaCoeff T m0.val * u m1 := by
      simp [qDiff, qHardPrev_eq_alpha, hm0_pos.ne', m1]
    linarith
  have ha_pos : 0 < alphaCoeff T m0.val := alphaCoeff_pos_of_pos T hm0_pos
  have ha_le : alphaCoeff T m0.val ≤ 1 := alphaCoeff_le_one T m0.val
  have hu1_pos : 0 < u m1 := by
    by_contra hnp; push Not at hnp
    linarith [mul_nonpos_of_nonneg_of_nonpos ha_pos.le hnp]
  have hu1_gt : 27 / 32 * hardB T t m0 < u m1 := by nlinarith
  let uTrunc : EuclideanSpace ℝ (Fin (T * t)) :=
    WithLp.toLp 2 fun r ↦ if r.val < m0.val then u r else 0
  have hq_trunc : ∀ r : Fin (T * t),
      qDiff T t u r * qDiff T t uTrunc r =
        if r.val < m0.val then (qDiff T t u r) ^ 2
        else if r = m0 then -(alphaCoeff T m0.val * u m1 * qDiff T t u m0)
        else 0 := by
    intro r
    by_cases hr_lt : r.val < m0.val
    · have hd_eq : qDiff T t uTrunc r = qDiff T t u r := by
        simp only [qDiff, qHardPrev_eq_alpha, uTrunc]
        split_ifs <;> first | omega | rfl
      simp [hr_lt, hd_eq, sq]
    · by_cases hr_eq : r = m0
      · subst hr_eq
        have hd_eq : qDiff T t uTrunc r = -(alphaCoeff T r.val * u m1) := by
          simp only [qDiff, qHardPrev_eq_alpha, uTrunc, lt_irrefl, ↓reduceIte]
          rw [dite_eq_right_iff.mpr fun h0 ↦ absurd h0 hm0_pos.ne']
          have hlt1 : r.val - 1 < r.val := by omega
          simp [hlt1, m1]
        simp only [hr_lt, ↓reduceIte, hd_eq]; ring
      · have hr_gt : m0.val < r.val :=
          lt_of_le_of_ne (Nat.le_of_not_lt hr_lt) (fun h ↦ hr_eq (Fin.ext h.symm))
        have hd_eq : qDiff T t uTrunc r = 0 := by
          simp only [qDiff, qHardPrev_eq_alpha, uTrunc, hr_lt, ↓reduceIte]
          split_ifs <;> first | omega | simp
        simp [hr_lt, hr_eq, hd_eq]
  have hinner_trunc : ⟪uTrunc, gTildeGrad T t u⟫ =
      (∑ r : Fin (T * t), if r.val < m0.val then (qDiff T t u r) ^ 2 else 0) -
        alphaCoeff T m0.val * u m1 * qDiff T t u m0 + ‖uTrunc‖ ^ 2 := by
    have hin : ⟪uTrunc, gTildeGrad T t u⟫ =
        (∑ r : Fin (T * t), qHardGradCoord T t u r * uTrunc r) +
          ∑ r : Fin (T * t), psiDeriv (hardB T t r) (u r) * uTrunc r := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gTildeGrad]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (qHardGradCoord T t u r + psiDeriv (hardB T t r) (u r)) * uTrunc r =
        qHardGradCoord T t u r * uTrunc r + psiDeriv (hardB T t r) (u r) * uTrunc r
      ring
    have hq_sum : ∑ r : Fin (T * t), qHardGradCoord T t u r * uTrunc r =
        (∑ r : Fin (T * t), if r.val < m0.val then (qDiff T t u r) ^ 2 else 0) -
          alphaCoeff T m0.val * u m1 * qDiff T t u m0 := by
      rw [sum_qHardGradCoord_mul]
      simp_rw [hq_trunc]
      have hsplit : ∀ r : Fin (T * t),
          (if r.val < m0.val then (qDiff T t u r) ^ 2
           else if r = m0 then -(alphaCoeff T m0.val * u m1 * qDiff T t u m0)
           else 0) =
          (if r.val < m0.val then (qDiff T t u r) ^ 2 else 0) +
            (if r = m0 then -(alphaCoeff T m0.val * u m1 * qDiff T t u m0) else 0) := by
        intro r; split_ifs with h1 h2
        · exfalso; subst h2; exact lt_irrefl _ h1
        · ring
        · ring
        · ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp; ring
    have hpsi_sum : ∑ r : Fin (T * t), psiDeriv (hardB T t r) (u r) * uTrunc r = ‖uTrunc‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [uTrunc, Real.norm_eq_abs, sq_abs]
      change psiDeriv (hardB T t r) (u r) * (if r.val < m0.val then u r else 0) =
        (if r.val < m0.val then u r else 0) ^ 2
      split_ifs with hr_lt
      · have hp : psiDeriv (hardB T t r) (u r) = u r := by
          rw [psiDeriv_def]; simp [hmin r hr_lt]
        rw [hp, sq]
      · ring
    rw [hin, hq_sum, hpsi_sum]
  have hm1_le_norm : (u m1) ^ 2 ≤ ‖uTrunc‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hval : ‖uTrunc m1‖ ^ 2 = (u m1) ^ 2 := by
      have hlt : m1.val < m0.val := by simp [m1]; omega
      change ‖if m1.val < m0.val then u m1 else 0‖ ^ 2 = (u m1) ^ 2
      simp [hlt, Real.norm_eq_abs]
    rw [← hval]
    exact Finset.single_le_sum (f := fun r : Fin (T * t) ↦ ‖uTrunc r‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m1)
  have hu1_le : u m1 ≤ ‖uTrunc‖ := (sq_le_sq₀ hu1_pos.le (norm_nonneg _)).mp hm1_le_norm
  have hnorm_pos : 0 < ‖uTrunc‖ := lt_of_lt_of_le hu1_pos hu1_le
  have hterm_le : alphaCoeff T m0.val * u m1 * qDiff T t u m0 ≤ 4 / 27 * ‖uTrunc‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hd0.le (by positivity : 0 ≤ alphaCoeff T m0.val * u m1)
    have h2 : alphaCoeff T m0.val * u m1 ≤ u m1 := by nlinarith
    have h3 : 1 / 8 * hardB T t m0 ≤ 4 / 27 * u m1 := by linarith
    nlinarith
  have hqd_nn : 0 ≤ ∑ r : Fin (T * t), if r.val < m0.val then (qDiff T t u r) ^ 2 else 0 :=
    Finset.sum_nonneg fun r _ ↦ by split_ifs <;> positivity
  have hcs := real_inner_le_norm uTrunc (gTildeGrad T t u)
  have h23 : 23 / 27 * ‖uTrunc‖ ≤ ‖gTildeGrad T t u‖ := by nlinarith
  linarith

private theorem grad_lower_subcaseB {T t : ℕ} (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin (T * t))) (m0 : Fin (T * t))
    (hm0 : 31 / 32 * hardB T t m0 < u m0)
    (hd0 : 1 / 8 * hardB T t m0 ≤ qDiff T t u m0) :
    1 / 16 * hardB T t m0 ≤ ‖gTildeGrad T t u‖ := by
  by_contra hlt; push Not at hlt
  have hb0_pos : 0 < hardB T t m0 := hardB_pos hT m0
  have hcoord_lt : ∀ r : Fin (T * t), |gTildeGrad T t u r| < 1 / 16 * hardB T t m0 := fun r ↦ by
    have hr_sq : |gTildeGrad T t u r| ^ 2 ≤ ‖gTildeGrad T t u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, ← Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun m : Fin (T * t) ↦ ‖gTildeGrad T t u m‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
    exact lt_of_le_of_lt ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hr_sq) hlt
  have hprop : ∀ (r : Fin (T * t)) (hr : r.val + 1 < T * t),
      1 / 8 * hardB T t m0 ≤ qDiff T t u r + psiDeriv (hardB T t r) (u r) →
      1 / 16 * hardB T t m0 < qDiff T t u ⟨r.val + 1, hr⟩ ∧
        u ⟨r.val + 1, hr⟩ = alphaCoeff T (r.val + 1) * u r + qDiff T t u ⟨r.val + 1, hr⟩ ∧
        alphaCoeff T (r.val + 1) * hardB T t r = hardB T t ⟨r.val + 1, hr⟩ := by
    intro r hr hsum
    have hgr := (abs_lt.mp (hcoord_lt r)).2
    have hge : gTildeGrad T t u r =
        qDiff T t u r - alphaCoeff T (r.val + 1) * qDiff T t u ⟨r.val + 1, hr⟩ +
          psiDeriv (hardB T t r) (u r) := by
      change qHardGradCoord T t u r + psiDeriv (hardB T t r) (u r) = _
      simp [qHardGradCoord, hr]
    have ha_pos := alphaCoeff_pos_of_pos T (Nat.succ_pos r.val)
    have ha_le := alphaCoeff_le_one T (r.val + 1)
    have had : 1 / 16 * hardB T t m0 < alphaCoeff T (r.val + 1) * qDiff T t u ⟨r.val + 1, hr⟩ := by
      linarith
    have hd_pos : 0 < qDiff T t u ⟨r.val + 1, hr⟩ := by
      by_contra hnp; push Not at hnp
      linarith [mul_nonpos_of_nonneg_of_nonpos ha_pos.le hnp]
    have hfin : (⟨r.val + 1 - 1, by omega⟩ : Fin (T * t)) = r := Fin.ext (by simp)
    have hu_eq : u ⟨r.val + 1, hr⟩ =
        alphaCoeff T (r.val + 1) * u r + qDiff T t u ⟨r.val + 1, hr⟩ := by
      simp only [qDiff, qHardPrev_eq_alpha]
      rw [dite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero _), hfin]; ring
    have hb_eq : alphaCoeff T (r.val + 1) * hardB T t r = hardB T t ⟨r.val + 1, hr⟩ := by
      have hb := qHardPrev_hardB (t := t) hT (m := ⟨r.val + 1, hr⟩) (Nat.succ_pos _)
      rwa [qHardPrev_eq_alpha,
        dite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero _), hfin] at hb
    exact ⟨by nlinarith, hu_eq, hb_eq⟩
  by_cases hlast0 : m0.val + 1 < T * t
  · have hstep0 : 1 / 16 * hardB T t m0 < qDiff T t u ⟨m0.val + 1, hlast0⟩ ∧
        33 / 32 * hardB T t ⟨m0.val + 1, hlast0⟩ < u ⟨m0.val + 1, hlast0⟩ ∧
        1 / 16 * hardB T t m0 < u ⟨m0.val + 1, hlast0⟩ := by
      have hpsi0 := psiDeriv_nonneg_of_nonneg hb0_pos.le (by linarith : 0 ≤ u m0)
      obtain ⟨hd1, hu1_eq, hb1_eq⟩ := hprop m0 hlast0 (by linarith)
      have ha_pos := alphaCoeff_pos_of_pos T (Nat.succ_pos m0.val)
      have ha_le := alphaCoeff_le_one T (m0.val + 1)
      exact ⟨hd1, by nlinarith, by nlinarith⟩
    have hind : ∀ j : ℕ, (hj : m0.val + 1 + j < T * t) →
        1 / 16 * hardB T t m0 < qDiff T t u ⟨m0.val + 1 + j, hj⟩ ∧
          33 / 32 * hardB T t ⟨m0.val + 1 + j, hj⟩ < u ⟨m0.val + 1 + j, hj⟩ ∧
          1 / 16 * hardB T t m0 < u ⟨m0.val + 1 + j, hj⟩ := by
      intro j; induction j with
      | zero => intro hj; simpa using hstep0
      | succ j ih =>
        intro hj
        have hj0 : m0.val + 1 + j < T * t := by omega
        obtain ⟨hd_prev, hu_b, hu_0⟩ := ih hj0
        let rPrev : Fin (T * t) := ⟨m0.val + 1 + j, hj0⟩
        have hr_next : rPrev.val + 1 < T * t := by simp [rPrev]; omega
        have hpsi_prev : psiDeriv (hardB T t rPrev) (u rPrev) = u rPrev :=
          psiDeriv_eq_self_of_not_mem fun ⟨_, hlt33⟩ ↦ by linarith
        obtain ⟨hd_next, hu_next_eq, hb_next_eq⟩ := hprop rPrev hr_next
          (by rw [hpsi_prev]; dsimp [rPrev]; linarith)
        have ha_pos := alphaCoeff_pos_of_pos T (Nat.succ_pos rPrev.val)
        have hr_eq : (⟨m0.val + 1 + (j + 1), hj⟩ : Fin (T * t)) = ⟨rPrev.val + 1, hr_next⟩ :=
          Fin.ext (by simp [rPrev]; omega)
        rw [hr_eq]
        exact ⟨hd_next, by dsimp [rPrev] at hu_b ⊢; nlinarith,
          by dsimp [rPrev] at hu_0 ⊢; nlinarith⟩
    let jLast := T * t - 1 - (m0.val + 1)
    have hjLast : m0.val + 1 + jLast < T * t := by omega
    obtain ⟨hd_last, _, hu_0_last⟩ := hind jLast hjLast
    let rLast : Fin (T * t) := ⟨m0.val + 1 + jLast, hjLast⟩
    have hnot_next : ¬ (rLast.val + 1 < T * t) := by simp [rLast, jLast]; omega
    have hpsi_last := psiDeriv_nonneg_of_nonneg (hardB_pos hT rLast).le
      (by dsimp [rLast]; linarith : 0 ≤ u rLast)
    have hglast_eq : gTildeGrad T t u rLast =
        qDiff T t u rLast + psiDeriv (hardB T t rLast) (u rLast) := by
      change qHardGradCoord T t u rLast + psiDeriv (hardB T t rLast) (u rLast) = _
      simp [qHardGradCoord, hnot_next]
    have hglast_lt := (abs_lt.mp (hcoord_lt rLast)).2
    dsimp [rLast] at hglast_eq hglast_lt hpsi_last
    linarith
  · have hg0_lt := (abs_lt.mp (hcoord_lt m0)).2
    have hpsi0 := psiDeriv_nonneg_of_nonneg hb0_pos.le (by linarith : 0 ≤ u m0)
    have hg0_eq : gTildeGrad T t u m0 = qDiff T t u m0 + psiDeriv (hardB T t m0) (u m0) := by
      change qHardGradCoord T t u m0 + psiDeriv (hardB T t m0) (u m0) = _
      simp [qHardGradCoord, hlast0]
    linarith

/-- Polyak--Łojasiewicz property of the hard-instance objective: for $T > 0$, $g_{T,t}$ satisfies
the $\frac{1}{aT}$-Polyak--Łojasiewicz condition with $a = 19708$. -/
theorem isPL_gHard {T t : ℕ} (hT : 0 < T) :
    IsPL (1 / (plConstA * (T : ℝ))) (gHard T t) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_one : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hmu_pos : 0 < 1 / (plConstA * (T : ℝ)) := by rw [plConstA_def]; positivity
  refine IsPL.mk hmu_pos (isLowerBounded_gHard T t) (isSmooth_gHard hT).differentiable fun x ↦ ?_
  rw [optVal_gHard hT, sub_zero, gradient_gHard_eq hT x, norm_neg]
  set u := hardB T t - x
  set G := ‖gTildeGrad T t u‖
  have hG_nn : 0 ≤ G := norm_nonneg _
  suffices hmain : 2 * gHard T t x ≤ plConstA * (T : ℝ) * G ^ 2 by
    have h2mu_pos : 0 < 2 * (1 / (plConstA * (T : ℝ))) := by positivity
    rw [le_div_iff₀' h2mu_pos]
    have hrew : 2 * (1 / (plConstA * (T : ℝ))) * gHard T t x =
        (2 * gHard T t x) / (plConstA * (T : ℝ)) := by ring
    rw [hrew, div_le_iff₀' (by rw [plConstA_def]; positivity)]
    exact hmain
  classical
  let S : Finset (Fin (T * t)) :=
    Finset.univ.filter fun m ↦ 31 / 32 * hardB T t m < u m ∧ u m < 33 / 32 * hardB T t m
  let B : ℝ := (33 / 32 : ℝ) ^ 2 * ∑ m ∈ S, (hardB T t m) ^ 2
  have hpt_u : ∀ m : Fin (T * t),
      (u m) ^ 2 ≤
        u m * psiDeriv (hardB T t m) (u m) +
          if m ∈ S then (33 / 32 : ℝ) ^ 2 * (hardB T t m) ^ 2 else 0 := by
    intro m; by_cases hmS : m ∈ S
    · simp only [hmS, ↓reduceIte]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
      nlinarith [hardB_pos hT m, mul_psiDeriv_nonneg (hardB_pos hT m).le (u m)]
    · simp only [hmS, ↓reduceIte, add_zero]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
      rw [psiDeriv_eq_self_of_not_mem hmS, sq]
  have hB_eq : (∑ m : Fin (T * t),
      if m ∈ S then (33 / 32 : ℝ) ^ 2 * (hardB T t m) ^ 2 else 0) = B := by
    simp only [B, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.mul_sum]
  have hsum_u := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hpt_u m
  rw [Finset.sum_add_distrib, hB_eq] at hsum_u
  have hqd_nn : 0 ≤ ∑ m : Fin (T * t), (qDiff T t u m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_sq_le : ‖u‖ ^ 2 ≤ ⟪u, gTildeGrad T t u⟫ + B := by
    rw [PiLp.norm_sq_eq_of_L2, inner_gTildeGrad_eq]
    simp only [Real.norm_eq_abs, sq_abs]; linarith
  have hg_le : 2 * gHard T t x ≤ 2 * ⟪u, gTildeGrad T t u⟫ + B := by
    rw [gHard_def, qHard_eq_sum_sq hT u, inner_gTildeGrad_eq]
    have hu_sub : ∀ m : Fin (T * t), hardB T t m - x m = u m := fun _ ↦ rfl
    simp_rw [hu_sub]
    have hpsi_le : ∑ m : Fin (T * t), psi (hardB T t m) (u m) ≤
        (1 / 2 : ℝ) * ∑ m : Fin (T * t), (u m) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦ psi_le_half_sq _ _
    have hmp_nn : 0 ≤ ∑ m : Fin (T * t), u m * psiDeriv (hardB T t m) (u m) :=
      Finset.sum_nonneg fun m _ ↦ mul_psiDeriv_nonneg (hardB_pos hT m).le (u m)
    change 2 * (1 / 2 * ∑ m, (qDiff T t u m) ^ 2 + ∑ m, psi (hardB T t m) (u m)) ≤ _
    linarith
  have hcs : ⟪u, gTildeGrad T t u⟫ ≤ ‖u‖ * G := real_inner_le_norm u (gTildeGrad T t u)
  have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
  by_cases hS_emp : S = ∅
  · have hB0 : B = 0 := by simp [B, hS_emp]
    have hu_le_G : ‖u‖ ≤ G := by nlinarith
    rw [plConstA_def]; nlinarith
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_emp
    let A : Finset (Fin (T * t)) := Finset.univ.filter fun m ↦ 31 / 32 * hardB T t m < u m
    have hS_sub : S ⊆ A := fun m hm ↦ by
      simp only [S, A, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm.1
    have hA_ne : A.Nonempty := hS_ne.mono hS_sub
    let m0 : Fin (T * t) := A.min' hA_ne
    have hm0_gt : 31 / 32 * hardB T t m0 < u m0 := by simpa [A] using Finset.min'_mem A hA_ne
    have hm0_min : ∀ m : Fin (T * t), m.val < m0.val → u m ≤ 31 / 32 * hardB T t m := by
      intro m hlt; by_contra hgt; push Not at hgt
      exact not_le_of_gt hlt (Finset.min'_le A m (by simp [A, hgt]))
    have hB_tail : B ≤ 5 * (T : ℝ) * (hardB T t m0) ^ 2 := by
      have htail := sum_bump_tail_le hT m0 S fun m hmS ↦ Finset.min'_le A m (hS_sub hmS)
      dsimp [B]; nlinarith [show 0 ≤ (T : ℝ) * (hardB T t m0) ^ 2 by positivity]
    have hG_lb : 1 / 16 * hardB T t m0 ≤ G := by
      rcases lt_or_ge (qDiff T t u m0) (1 / 8 * hardB T t m0) with hd_lt | hd_ge
      · exact grad_lower_subcaseA hT u m0 hm0_gt hm0_min hd_lt
      · exact grad_lower_subcaseB hT u m0 hm0_gt hd_ge
    have hb0_sq_le : (hardB T t m0) ^ 2 ≤ 256 * G ^ 2 := by
      nlinarith [(hardB_pos hT m0).le]
    have hB_le : B ≤ 1280 * (T : ℝ) * G ^ 2 := by nlinarith
    have hu_quad : ‖u‖ ^ 2 ≤ ‖u‖ * ((T : ℝ) * G) + 1280 * ((T : ℝ) * G) ^ 2 := by
      have h1 : ‖u‖ * G ≤ ‖u‖ * ((T : ℝ) * G) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG_nn hT_one) hu_nn
      have h2 : 1280 * (T : ℝ) * G ^ 2 ≤ 1280 * ((T : ℝ) * G) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hT_one) (sq_nonneg G)]
      linarith
    have hu_le_TG : ‖u‖ ≤ 37 * (T : ℝ) * G := by
      have hTG_nn : 0 ≤ (T : ℝ) * G := by positivity
      nlinarith
    rw [plConstA_def]; nlinarith

/-! ### Prefix lower bound and counterexample for the block count parameter -/

/-- Repaired block-count parameter
$t(\delta) = 2 \lfloor \frac{1}{2} \log_{8/7}(2 / (3\delta)) \rfloor$. -/
noncomputable def hardTParam (δ : ℝ) : ℕ :=
  2 * Nat.floor ((1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ)))

theorem hardTParam_def (δ : ℝ) :
    hardTParam δ = 2 * Nat.floor ((1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ))) := by rfl

/-- Upper bound $\mathrm{hardTParam}(\delta) \le \log(1 / \delta) / \log(8 / 7)$ for all
$\delta \in (0, 2 / 3]$. -/
theorem hardTParam_le {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 2 / 3) :
    (hardTParam δ : ℝ) ≤ Real.log (1 / δ) / Real.log (8 / 7) := by
  rw [hardTParam_def]
  have hbase : (1 : ℝ) < 8 / 7 := by norm_num
  have hlog_pos : 0 < Real.log (8 / 7) := Real.log_pos hbase
  have harg_ge1 : (1 : ℝ) ≤ 2 / (3 * δ) :=
    (one_le_div (by positivity)).mpr (by linarith)
  have harg_le : 2 / (3 * δ) ≤ 1 / δ :=
    (div_le_div_iff₀ (by positivity) hδ0).mpr (by linarith)
  have hlogb_nn : 0 ≤ Real.logb (8 / 7) (2 / (3 * δ)) := by
    rw [Real.logb]; exact div_nonneg (Real.log_nonneg harg_ge1) hlog_pos.le
  have hfloor : (Nat.floor ((1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ))) : ℝ) ≤
      (1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ)) :=
    Nat.floor_le (by positivity)
  calc
    ((2 * Nat.floor ((1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ))) : ℕ) : ℝ)
        = 2 * (Nat.floor ((1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ))) : ℝ) := by push_cast; rfl
    _ ≤ Real.logb (8 / 7) (2 / (3 * δ)) := by linarith
    _ = Real.log (2 / (3 * δ)) / Real.log (8 / 7) := by rw [Real.logb]
    _ ≤ Real.log (1 / δ) / Real.log (8 / 7) :=
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) harg_le) hlog_pos.le

/-- Lower bound $\frac{1}{4}\log(1 / \delta) \le \mathrm{hardTParam}(\delta)$ for all
$\delta \in (0, 0.01)$. -/
theorem hardTParam_ge_mul_log {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) :
    (1 / 4 : ℝ) * Real.log (1 / δ) ≤ (hardTParam δ : ℝ) := by
  rw [hardTParam_def]
  set L := (1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ))
  have hbase : (1 : ℝ) < 8 / 7 := by norm_num
  have hlog_base_pos : 0 < Real.log (8 / 7) := Real.log_pos hbase
  have hlog_base_le : Real.log (8 / 7) ≤ 1 / 7 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
  have harg_gt : (200 / 3 : ℝ) < 2 / (3 * δ) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have h30_le : (30 : ℝ) ≤ Real.logb (8 / 7) (2 / (3 * δ)) := by
    rw [Real.le_logb_iff_rpow_le hbase (by positivity),
      show ((8 : ℝ) / 7) ^ (30 : ℝ) = ((8 : ℝ) / 7) ^ (30 : ℕ) by norm_cast]
    linarith [show ((8 : ℝ) / 7) ^ (30 : ℕ) ≤ 200 / 3 by norm_num]
  have h2floor : 2 * L - 2 < ((2 * Nat.floor L : ℕ) : ℝ) := by
    push_cast; linarith [Nat.sub_one_lt_floor L]
  have hL_gt_log : 7 * Real.log (2 / (3 * δ)) ≤ Real.logb (8 / 7) (2 / (3 * δ)) := by
    rw [Real.logb, le_div_iff₀ hlog_base_pos]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 / (3 * δ) by linarith)]
  have hlog_23 : Real.log (2 / (3 * δ)) = Real.log (1 / δ) + Real.log (2 / 3) := by
    rw [show 2 / (3 * δ) = (1 / δ) * (2 / 3) by ring, Real.log_mul (by positivity) (by norm_num)]
  have hlog_inv_ge : (4 : ℝ) ≤ Real.log (1 / δ) := by
    have h100 : (100 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    have h4 := Real.add_one_lt_exp (by norm_num : (-1 / 4 : ℝ) ≠ 0)
    have hpos4 : (0 : ℝ) < Real.exp (-1 / 4) := Real.exp_pos _
    have hinv4 : (Real.exp (-1 / 4))⁻¹ < 4 / 3 := by
      rw [inv_lt_iff_one_lt_mul₀ hpos4]; linarith
    have he4 : Real.exp 4 < 100 := by
      rw [show Real.exp 4 = (Real.exp (-1 / 4))⁻¹ ^ 16 by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num]
      exact (pow_lt_pow_left₀ hinv4 (inv_nonneg.mpr hpos4.le) (by norm_num)).trans (by norm_num)
    exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr he4).le.trans
      (Real.log_le_log (by norm_num) h100.le)
  have hlog23_ge : -(1 : ℝ) ≤ Real.log (2 / 3) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    rw [show (3 / 2 : ℝ) = (2 / 3)⁻¹ by norm_num, Real.log_inv] at h; linarith
  have h2L : 2 * L = Real.logb (8 / 7) (2 / (3 * δ)) := by dsimp [L]; ring
  nlinarith

/-- Repaired prefix lower bound: for $T > 0$, $\delta \in (0, 0.01)$,
$t = \mathrm{hardTParam}(\delta)$, and any $\mathbf{x} \in \mathbb{R}^{Tt}$ supported on the first
$Tt / 2$ coordinates, $g_{T,t}(\mathbf{x}) - g_{T,t}^* > 3T\delta$. -/
theorem gHard_lower_bound_repaired {T t : ℕ} {δ : ℝ} (hT : 0 < T) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 100) (ht : t = hardTParam δ)
    {x : EuclideanSpace ℝ (Fin (T * t))} (hx : IsSupportedPrefix (T * t / 2) x) :
    3 * (T : ℝ) * δ < gHard T t x - optVal (gHard T t) := by
  rw [hardTParam_def] at ht
  rw [optVal_gHard hT, sub_zero]
  set L := (1 / 2 : ℝ) * Real.logb (8 / 7) (2 / (3 * δ))
  set k := Nat.floor L
  have htk : t = 2 * k := ht
  have hbase : (1 : ℝ) < 8 / 7 := by norm_num
  have harg_gt : (200 / 3 : ℝ) < 2 / (3 * δ) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have harg_pos : 0 < 2 / (3 * δ) := by positivity
  have h30_le : (30 : ℝ) ≤ Real.logb (8 / 7) (2 / (3 * δ)) := by
    rw [Real.le_logb_iff_rpow_le hbase harg_pos,
      show ((8 : ℝ) / 7) ^ (30 : ℝ) = ((8 : ℝ) / 7) ^ (30 : ℕ) by norm_cast]
    linarith [show ((8 : ℝ) / 7) ^ (30 : ℕ) ≤ 200 / 3 by norm_num]
  have hk_ge : 15 ≤ k := Nat.le_floor (by dsimp [L]; linarith)
  have hk_le_L : (k : ℝ) ≤ L := Nat.floor_le (by dsimp [L]; linarith)
  have h2k_le : ((2 * k : ℕ) : ℝ) ≤ Real.logb (8 / 7) (2 / (3 * δ)) := by
    push_cast; dsimp [L] at hk_le_L; linarith
  have hrpow_2k : ((8 : ℝ) / 7) ^ (2 * k) ≤ 2 / (3 * δ) := by
    have h1 := (Real.le_logb_iff_rpow_le hbase harg_pos).mp h2k_le
    rwa [show ((8 : ℝ) / 7) ^ ((2 * k : ℕ) : ℝ) = ((8 : ℝ) / 7) ^ (2 * k) by norm_cast] at h1
  have h49_ge : 3 / 2 * δ ≤ ((49 : ℝ) / 64) ^ k := by
    have hprod : ((8 : ℝ) / 7) ^ (2 * k) * ((49 : ℝ) / 64) ^ k = 1 := by
      rw [pow_mul, ← mul_pow]; norm_num
    have hmul := mul_le_mul_of_nonneg_right hrpow_2k (by positivity : 0 ≤ ((49 : ℝ) / 64) ^ k)
    rw [hprod, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hmul; linarith
  have hhalf : T * t / 2 = k * T := by
    rw [htk, show T * (2 * k) = 2 * (k * T) by ring, Nat.mul_div_right _ two_pos]
  have hpsi_lb : (T : ℝ) * (31 / 64 * (((49 : ℝ) / 64) ^ k *
      ∑ r ∈ Finset.range k, ((49 : ℝ) / 64) ^ r)) ≤ gHard T t x := by
    rw [gHard_def]
    have hq_nn := qHard_nonneg (hardB T t - x)
    let emb : Fin k → Fin t := fun r ↦ ⟨k + r.val, by omega⟩
    let blockSum : Fin t → ℝ := fun i ↦
      ∑ j : Fin T, psi (hardB T t ⟨i.val * T + j.val, block_index_lt i j⟩)
        (hardB T t ⟨i.val * T + j.val, block_index_lt i j⟩ -
          x ⟨i.val * T + j.val, block_index_lt i j⟩)
    have hemb_inj : ∀ r1 ∈ (Finset.univ : Finset (Fin k)), ∀ r2 ∈ (Finset.univ : Finset (Fin k)),
        emb r1 = emb r2 → r1 = r2 := fun r1 _ r2 _ h ↦
      Fin.ext (by have := congr_arg Fin.val h; dsimp [emb] at this; omega)
    have hsum_lb : (T : ℝ) * (31 / 64 * (((49 : ℝ) / 64) ^ k *
        ∑ r ∈ Finset.range k, ((49 : ℝ) / 64) ^ r)) ≤
        ∑ m : Fin (T * t), psi (hardB T t m) (hardB T t m - x m) := by
      rw [sum_fin_block hT]
      change _ ≤ ∑ i : Fin t, blockSum i
      have h1 : ∑ i ∈ Finset.univ.image emb, blockSum i ≤ ∑ i : Fin t, blockSum i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
          Finset.sum_nonneg fun j _ ↦ psi_nonneg (hardB_pos hT _).le _
      rw [Finset.sum_image hemb_inj] at h1
      have hterm_r : ∀ r : Fin k,
          blockSum (emb r) =
            (T : ℝ) * (31 / 64 * (((49 : ℝ) / 64) ^ k * ((49 : ℝ) / 64) ^ r.val)) := fun r ↦ by
        dsimp [blockSum]
        have hj_eq : ∀ j : Fin T,
            psi (hardB T t ⟨(emb r).val * T + j.val, block_index_lt (emb r) j⟩)
              (hardB T t ⟨(emb r).val * T + j.val, block_index_lt (emb r) j⟩ -
                x ⟨(emb r).val * T + j.val, block_index_lt (emb r) j⟩) =
            31 / 64 * (((49 : ℝ) / 64) ^ k * ((49 : ℝ) / 64) ^ r.val) := fun j ↦ by
          have hx0 : x ⟨(emb r).val * T + j.val, block_index_lt (emb r) j⟩ = 0 := by
            refine hx.apply_eq_zero _ ?_
            rw [hhalf]; dsimp [emb]
            have := Nat.mul_le_mul_right T (Nat.le_add_right k r.val); omega
          rw [hx0, sub_zero, psi_self (hardB_pos hT _).le, hardB_apply hT,
            show ((emb r).val * T + j.val) / T = k + r.val by
              dsimp [emb]; rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt,
                Nat.add_zero],
            ← pow_add, ← pow_mul, mul_comm (k + r.val) 2, pow_mul]; norm_num
        simp_rw [hj_eq]; simp [Finset.sum_const]
      simp_rw [hterm_r, ← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun n ↦ ((49 : ℝ) / 64) ^ n)] at h1
      exact h1
    linarith
  have hgeom_eq : ∑ r ∈ Finset.range k, ((49 : ℝ) / 64) ^ r =
      64 / 15 * (1 - ((49 : ℝ) / 64) ^ k) := by
    rw [geom_sum_eq (by norm_num : (49 : ℝ) / 64 ≠ 1)]; ring
  rw [hgeom_eq] at hpsi_lb
  have hpow_lt : ((49 : ℝ) / 64) ^ k < 1 / 31 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge) (by norm_num)
  have hscalar : 3 * δ <
      31 / 64 * (((49 : ℝ) / 64) ^ k * (64 / 15 * (1 - ((49 : ℝ) / 64) ^ k))) := by
    nlinarith [show 0 < ((49 : ℝ) / 64) ^ k by positivity]
  linarith [mul_lt_mul_of_pos_left hscalar (Nat.cast_pos.mpr hT)]

/-- Explicit counterexample at $t = 72$ ($\delta = \frac{2}{3}(7/8)^{36} \in (0, 0.01)$) to the
unhalved block-count formula $t = 2 \lfloor \log_{8/7}(2 / (3\delta)) \rfloor$: there exists a
vector supported on the first $Tt / 2$ coordinates with
$g_{T,72}(\mathbf{x}) - g_{T,72}^* < 3T\delta$. -/
theorem gHard_counterexample_t72 {T : ℕ} (hT : 0 < T) :
    ∃ (δ : ℝ) (xStar : EuclideanSpace ℝ (Fin (T * 72))),
      0 < δ ∧ δ < 1 / 100 ∧
      2 * Nat.floor (Real.logb (8 / 7) (2 / (3 * δ))) = 72 ∧
      IsSupportedPrefix (T * 72 / 2) xStar ∧
      gHard T 72 xStar - optVal (gHard T 72) < 3 * (T : ℝ) * δ := by
  let δ : ℝ := (2 / 3 : ℝ) * ((7 : ℝ) / 8) ^ 36
  let xStar : EuclideanSpace ℝ (Fin (T * 72)) :=
    WithLp.toLp 2 fun m ↦ if m.val < T * 36 then hardB T 72 m else 0
  refine ⟨δ, xStar, by positivity, by dsimp [δ]; norm_num, ?_, ?_, ?_⟩
  · rw [show 2 / (3 * δ) = ((8 : ℝ) / 7) ^ (36 : ℕ) by dsimp [δ]; norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 8 / 7)]
    norm_num
  · rw [isSupportedPrefix_iff]; intro m hm
    change (if m.val < T * 36 then hardB T 72 m else 0) = 0
    simp [show ¬ (m.val < T * 36) by omega]
  · rw [optVal_gHard hT, sub_zero, gHard_def]
    set u := hardB T 72 - xStar
    have hu_sub : ∀ m : Fin (T * 72), hardB T 72 m - xStar m = u m := fun _ ↦ rfl
    simp_rw [hu_sub]
    have hu_apply : ∀ m : Fin (T * 72),
        u m = if m.val < T * 36 then 0 else hardB T 72 m := fun m ↦ by
      change hardB T 72 m - (if m.val < T * 36 then hardB T 72 m else 0) = _
      split_ifs <;> ring
    have hq : qHard T 72 u ≤ (1 / 2 : ℝ) * ((7 : ℝ) / 8) ^ 72 := by
      rw [qHard_eq_sum_sq hT]
      have hm36 : T * 36 < T * 72 := by omega
      have hsingle : ∑ m : Fin (T * 72), (u m - qHardPrev T 72 u m) ^ 2 =
          (((7 : ℝ) / 8) ^ 36) ^ 2 := by
        rw [Finset.sum_eq_single ⟨T * 36, hm36⟩]
        · have hu_m : u ⟨T * 36, hm36⟩ = ((7 : ℝ) / 8) ^ 36 := by
            rw [hu_apply]; simp [hardB_apply hT, Nat.mul_div_right 36 hT]
          have hprev0 : qHardPrev T 72 u ⟨T * 36, hm36⟩ = 0 := by
            rw [qHardPrev_eq_alpha, dite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by simp; omega),
              hu_apply]
            simp [show T * 36 - 1 < T * 36 by omega]
          rw [hu_m, hprev0, sub_zero]
        · intro m _ hm_ne
          by_cases hlt : m.val < T * 36
          · have hu_m : u m = 0 := by rw [hu_apply]; simp [hlt]
            have hprev0 : qHardPrev T 72 u m = 0 := by
              rw [qHardPrev_eq_alpha]; split_ifs with h0
              · rfl
              · rw [hu_apply]; simp [show m.val - 1 < T * 36 by omega]
            rw [hu_m, hprev0, sub_self, sq, mul_zero]
          · have hgt : T * 36 < m.val :=
              lt_of_le_of_ne (Nat.le_of_not_lt hlt) fun h ↦ hm_ne (Fin.ext h.symm)
            have hm_pos : 0 < m.val := by omega
            have hu_m : u m = hardB T 72 m := by rw [hu_apply]; simp [hlt]
            have hu_p : u ⟨m.val - 1, by omega⟩ = hardB T 72 ⟨m.val - 1, by omega⟩ := by
              rw [hu_apply]; simp [show ¬ (m.val - 1 < T * 36) by omega]
            have hb := qHardPrev_hardB (t := 72) hT hm_pos
            rw [qHardPrev_eq_alpha, dite_eq_right_iff.mpr fun h0 ↦ absurd h0 hm_pos.ne'] at hb ⊢
            rw [hu_m, hu_p, hb, sub_self, sq, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hsingle, ← pow_mul]
    have hpsi : ∑ m : Fin (T * 72), psi (hardB T 72 m) (u m) ≤
        (31 / 15 : ℝ) * (T : ℝ) * ((7 : ℝ) / 8) ^ 72 := by
      let mStart : Fin (T * 72) := ⟨36 * T, by omega⟩
      have hterm_le : ∀ m : Fin (T * 72),
          psi (hardB T 72 m) (u m) ≤
            (31 / 64 : ℝ) * if mStart.val ≤ m.val then (hardB T 72 m) ^ 2 else 0 := fun m ↦ by
        by_cases hge : mStart.val ≤ m.val
        · have hlt : ¬ (m.val < T * 36) := by simp [mStart] at hge; omega
          rw [hu_apply]; simp [hlt, psi_self (hardB_pos hT m).le, hge]
        · have hlt : m.val < T * 36 := by simp [mStart] at hge; omega
          rw [hu_apply]; simp [hlt, psi_zero (hardB_pos hT m).le, hge]
      have hsum1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hterm_le m
      let S36 : Finset (Fin (T * 72)) := Finset.univ.filter fun m ↦ mStart.val ≤ m.val
      rw [← Finset.mul_sum, show (∑ m : Fin (T * 72),
          if mStart.val ≤ m.val then (hardB T 72 m) ^ 2 else 0) =
          ∑ m ∈ S36, (hardB T 72 m) ^ 2 by simp [S36, Finset.sum_filter]] at hsum1
      have htail := sum_bump_tail_le hT mStart S36 fun m hm ↦ by simpa [S36] using hm
      have hb_start : (hardB T 72 mStart) ^ 2 = ((7 : ℝ) / 8) ^ 72 := by
        rw [hardB_apply hT, show mStart.val / T = 36 by simp [mStart, Nat.mul_div_left 36 hT],
          ← pow_mul]
      rw [hb_start] at htail; nlinarith
    have hT_one : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have htot : qHard T 72 u + ∑ m : Fin (T * 72), psi (hardB T 72 m) (u m) ≤
        (T : ℝ) * ((3 : ℝ) * ((7 : ℝ) / 8) ^ 72) := by
      nlinarith [show 0 ≤ ((7 : ℝ) / 8) ^ 72 by positivity]
    have hlt_pow : (3 : ℝ) * ((7 : ℝ) / 8) ^ 72 < 3 * δ := by dsimp [δ]; norm_num
    have hmul_T := mul_lt_mul_of_pos_left hlt_pow (Nat.cast_pos.mpr hT)
    have hrhs : (T : ℝ) * (3 * δ) = 3 * (T : ℝ) * δ := by ring
    exact lt_of_le_of_lt htot (hrhs ▸ hmul_T)

end Papers.arxiv_2402_02569
