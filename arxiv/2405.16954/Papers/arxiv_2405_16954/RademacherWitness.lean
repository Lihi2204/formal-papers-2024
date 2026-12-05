module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2405_16954.PolynomialRates

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Calculus.Gradient

/-!
# Intended-Domain KL Witness and Section 3.1 Example (`arXiv:2405.16954`)

This module supplies concrete intended-domain stochastic witnesses and the Section 3.1
non-summable step-difference example from Junwen Qiu, Bohao Ma, and Andre Milzarek,
*Convergence of SGD with momentum in the nonconvex setting: A time window-based analysis*,
`arXiv:2405.16954` (2024):

1. **Joint intended-domain nonconvex KL + SGDM witness (`nonconvex_sgdm_witness`)**: on
   `E = EuclideanSpace ℝ (Fin 2)` with the nonconvex `1`-smooth lower-bounded objective
   `nonconvexSinQuad x = Real.sin (x 0) + 1 + (x 1)^2 / 2` satisfying `HasLojasiewiczOnCrit`,
   non-stationary initialization `!₂[0, 1]`, genuine momentum `λ = 1 / 2`, `ν = 1 / 2`, polynomial
   step sizes `polyStepSchedule (1 / 2) 1 (3 / 4)`, and i.i.d. Rademacher noise `(0, ±1)`, all
   hypotheses of `local_rate` hold jointly and `P (boundedSubseqEvent x) = 1` (hence `P R = 1`).
2. **Section 3.1 motivation example (`section3_1_non_summable_sgd`)**: for
   `f(x₁, x₂) = Real.sin x₁` and i.i.d. Rademacher noise `±[0, 1]ᵀ`, `IsSGDMNoise` holds with
   `σ = 1`, `⟪∇f(x), e^k⟫ = 0`, `‖x^{k+1} - x^k‖ ≥ α_k`, and `∑ ‖x^{k+1} - x^k‖ = ∞` everywhere
   whenever `¬ Summable α`.

## Main declarations

* `Papers.arxiv_2405_16954.nonconvexSinQuad`, `Papers.arxiv_2405_16954.sgdmSeq`: concrete
  nonconvex smooth Łojasiewicz objective and canonical pathwise `SGDM` trajectory generator.
* `Papers.arxiv_2405_16954.fairBoolMeasure`,
  `Papers.arxiv_2405_16954.isProbabilityMeasure_fairBool`: symmetric Bernoulli coin measure.
* `Papers.arxiv_2405_16954.nonconvex_sgdm_witness`: joint intended-domain consistency witness
  for `local_rate` with `P (boundedSubseqEvent x) = 1`.
* `Papers.arxiv_2405_16954.section3_1_non_summable_sgd`: Section 3.1 `f(x₁, x₂) = sin x₁`
  non-summable step difference example (`subsec:toy-example`, `sgdm.tex`, lines 444–458).

## Source correspondence

* `\label{subsec:toy-example}` (`sgdm.tex`, lines 444–458):
  `section3_1_non_summable_sgd`.
* `\label{coro:local-rate}` (`sgdm.tex`, lines 863–874):
  `nonconvex_sgdm_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section ObjectiveAndTrajectory

/-- Nonconvex `1`-smooth lower-bounded KL objective `f(x₁, x₂) = sin(x₁) + 1 + x₂^2 / 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def nonconvexSinQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) + 1 + (x 1) ^ 2 / 2

/-- Definitional unfolding of `nonconvexSinQuad`. -/
lemma nonconvexSinQuad_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonconvexSinQuad x = Real.sin (x 0) + 1 + (x 1) ^ 2 / 2 := by
  rfl

/-- `nonconvexSinQuad` is lower bounded by `0`. -/
lemma nonconvexSinQuad_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ nonconvexSinQuad x := by
  rw [nonconvexSinQuad_def]
  linarith [Real.neg_one_le_sin (x 0), sq_nonneg (x 1)]

/-- `nonconvexSinQuad` is strictly nonconvex on `Set.univ`. -/
lemma not_convexOn_nonconvexSinQuad : ¬ ConvexOn ℝ Set.univ nonconvexSinQuad := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ !₂[(0 : ℝ), 0]) (Set.mem_univ !₂[Real.pi, 0])
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : nonconvexSinQuad !₂[(0 : ℝ), 0] = 1 := by
    simp [nonconvexSinQuad_def]
  have hpi : nonconvexSinQuad !₂[Real.pi, 0] = 1 := by
    simp [nonconvexSinQuad_def, Real.sin_pi]
  have havg : (1 / 2 : ℝ) • !₂[(0 : ℝ), 0] + (1 / 2 : ℝ) • !₂[Real.pi, 0] =
      !₂[Real.pi / 2, 0] := by
    ext i
    fin_cases i <;> simp [div_eq_inv_mul, mul_comm]
  have hval : nonconvexSinQuad !₂[Real.pi / 2, 0] = 2 := by
    simp [nonconvexSinQuad_def, Real.sin_pi_div_two]
    norm_num
  rw [havg, hval, h0, hpi] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

private lemma hasFDerivAt_nonconvexSinQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt nonconvexSinQuad (innerSL ℝ !₂[Real.cos (x 0), x 1]) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hs0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0))
      (Real.cos (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hp0
  have hs1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2 / 2)
      ((x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x 1) (x 1) := by
      simpa using ((hasDerivAt_pow 2 (x 1)).div_const 2)
    simpa [Function.comp_def] using hd.comp_hasFDerivAt x hp1
  have hsum := (hs0.add_const (1 : ℝ)).add hs1
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  change Real.cos (x 0) * v 0 + x 1 * v 1 = v 0 * Real.cos (x 0) + v 1 * x 1
  ring

/-- Explicit gradient `∇f(x₁, x₂) = (cos x₁, x₂)` of `nonconvexSinQuad`. -/
lemma gradient_nonconvexSinQuad (x : EuclideanSpace ℝ (Fin 2)) :
    gradient nonconvexSinQuad x = !₂[Real.cos (x 0), x 1] := by
  have hfd := (hasFDerivAt_nonconvexSinQuad x).fderiv
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, hfd]
  rfl

/-- `nonconvexSinQuad` satisfies `IsSmoothLowerBounded 1 0`. -/
lemma isSmoothLowerBounded_nonconvexSinQuad : IsSmoothLowerBounded 1 0 nonconvexSinQuad := by
  rw [isSmoothLowerBounded_iff]
  refine ⟨zero_lt_one, nonconvexSinQuad_nonneg, zero_le_one, ?_, ?_⟩
  · intro x
    rw [gradient_nonconvexSinQuad x]
    exact hasFDerivAt_nonconvexSinQuad x
  · intro x y
    rw [gradient_nonconvexSinQuad x, gradient_nonconvexSinQuad y, one_mul,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change (Real.cos (x 0) - Real.cos (y 0)) ^ 2 + (x 1 - y 1) ^ 2 ≤
        (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
    have hcos : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
      rw [sq_le_sq]
      exact Real.abs_cos_sub_cos_le (x 0) (y 0)
    linarith [hcos]

/-- Critical set characterization for `nonconvexSinQuad`. -/
lemma mem_critSet_nonconvexSinQuad_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ critSet nonconvexSinQuad ↔ Real.cos (x 0) = 0 ∧ x 1 = 0 := by
  rw [mem_critSet_iff, gradient_nonconvexSinQuad, PiLp.ext_iff, Fin.forall_fin_two]
  simp

private lemma one_sub_cos_eq_two_mul_sin_sq (u : ℝ) :
    1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
  have h2 := Real.cos_two_mul (u / 2)
  have hsc := Real.sin_sq_add_cos_sq (u / 2)
  rw [show 2 * (u / 2) = u by ring] at h2
  linarith

/-- `nonconvexSinQuad` satisfies `HasSmoothLojasiewiczAt` with exponent `θ = 1 / 2` at every
critical point. -/
lemma hasSmoothLojasiewiczAt_nonconvexSinQuad {xStar : EuclideanSpace ℝ (Fin 2)}
    (hx : xStar ∈ critSet nonconvexSinQuad) :
    HasSmoothLojasiewiczAt nonconvexSinQuad xStar (1 / 2) := by
  obtain ⟨hcos0, hx1_0⟩ := (mem_critSet_nonconvexSinQuad_iff xStar).mp hx
  have hsin_sq : Real.sin (xStar 0) ^ 2 = 1 := by
    have h1 := Real.sin_sq_add_cos_sq (xStar 0)
    rw [hcos0] at h1
    simpa using h1
  have hsin_abs : |Real.sin (xStar 0)| = 1 := by
    rw [← sq_abs] at hsin_sq
    exact (sq_eq_one_iff.mp hsin_sq).resolve_right
      (by linarith [abs_nonneg (Real.sin (xStar 0))])
  rw [hasSmoothLojasiewiczAt_iff]
  refine ⟨⟨le_rfl, by norm_num⟩, Metric.ball xStar (1 / 2),
    Metric.ball_mem_nhds xStar (by norm_num), 1, zero_lt_one, 1, zero_lt_one, ?_⟩
  intro x hx_ball _ _
  have hx_dist : ‖x - xStar‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
  let u : ℝ := x 0 - xStar 0
  have hu_abs : |u| < 1 / 2 := by
    have hle : |x 0 - xStar 0| ≤ ‖x - xStar‖ := by
      have h1 := PiLp.norm_apply_le (x - xStar) (0 : Fin 2)
      simpa [Real.norm_eq_abs] using h1
    exact hle.trans_lt hx_dist
  have hu2_abs : |u / 2| < 1 / 4 := by
    rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two]
    linarith
  have hcos_u2 : 3 / 4 ≤ Real.cos (u / 2) := by
    have hlip : |Real.cos (u / 2) - 1| ≤ |u / 2| := by
      simpa [Real.cos_zero] using Real.abs_cos_sub_cos_le (u / 2) 0
    have hab := abs_le.mp hlip
    linarith
  have hcos_sq_ge : 1 / 2 ≤ Real.cos (u / 2) ^ 2 := by nlinarith
  have hx0_eq : x 0 = xStar 0 + u := by dsimp only [u]; ring
  have hsin_diff : Real.sin (x 0) - Real.sin (xStar 0) =
      Real.sin (xStar 0) * (Real.cos u - 1) := by
    rw [hx0_eq, Real.sin_add, hcos0, zero_mul, add_zero]; ring
  have hcos_x0 : Real.cos (x 0) = -Real.sin (xStar 0) * Real.sin u := by
    rw [hx0_eq, Real.cos_add, hcos0]
    ring
  have hdiff_bound : |nonconvexSinQuad x - nonconvexSinQuad xStar| ≤
      2 * Real.sin (u / 2) ^ 2 + (x 1) ^ 2 / 2 := by
    rw [nonconvexSinQuad_def, nonconvexSinQuad_def, hx1_0]
    have heq : Real.sin (x 0) + 1 + (x 1) ^ 2 / 2 - (Real.sin (xStar 0) + 1 + 0 ^ 2 / 2) =
        Real.sin (xStar 0) * (Real.cos u - 1) + (x 1) ^ 2 / 2 := by
      linarith [hsin_diff]
    rw [heq]
    calc |Real.sin (xStar 0) * (Real.cos u - 1) + (x 1) ^ 2 / 2|
        ≤ |Real.sin (xStar 0) * (Real.cos u - 1)| + |(x 1) ^ 2 / 2| := abs_add_le _ _
      _ = |Real.sin (xStar 0)| * |Real.cos u - 1| + (x 1) ^ 2 / 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x 1) ^ 2 / 2)]
      _ = 2 * Real.sin (u / 2) ^ 2 + (x 1) ^ 2 / 2 := by
          rw [hsin_abs, one_mul, ← abs_neg (Real.cos u - 1), neg_sub,
            one_sub_cos_eq_two_mul_sin_sq u, abs_of_nonneg (by positivity)]
  have hgrad_sq : ‖gradient nonconvexSinQuad x‖ ^ 2 =
      4 * Real.sin (u / 2) ^ 2 * Real.cos (u / 2) ^ 2 + (x 1) ^ 2 := by
    rw [gradient_nonconvexSinQuad, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change Real.cos (x 0) ^ 2 + (x 1) ^ 2 =
        4 * Real.sin (u / 2) ^ 2 * Real.cos (u / 2) ^ 2 + (x 1) ^ 2
    have hcs : Real.cos (x 0) ^ 2 = 4 * Real.sin (u / 2) ^ 2 * Real.cos (u / 2) ^ 2 := by
      have hu2 : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
        simpa [show 2 * (u / 2) = u by ring] using Real.sin_two_mul (u / 2)
      rw [hcos_x0, neg_mul, neg_sq, mul_pow, hsin_sq, one_mul, hu2]
      ring
    rw [hcs]
  have hle_sq : |nonconvexSinQuad x - nonconvexSinQuad xStar| ≤
      ‖gradient nonconvexSinQuad x‖ ^ 2 := by
    have htrig : 2 * Real.sin (u / 2) ^ 2 ≤ 4 * Real.sin (u / 2) ^ 2 * Real.cos (u / 2) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin (u / 2)), hcos_sq_ge]
    linarith [hdiff_bound, hgrad_sq, htrig, sq_nonneg (x 1)]
  rw [one_mul, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hle_sq).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- `nonconvexSinQuad` satisfies `HasLojasiewiczOnCrit`. -/
lemma hasLojasiewiczOnCrit_nonconvexSinQuad : HasLojasiewiczOnCrit nonconvexSinQuad := by
  rw [hasLojasiewiczOnCrit_iff]
  exact fun _ hx ↦ ⟨1 / 2, ⟨le_rfl, by norm_num⟩, hasSmoothLojasiewiczAt_nonconvexSinQuad hx⟩

/-- Explicit deterministic/pathwise `SGDM` trajectory generator from initial point `x₀` and error
sequence `e`. -/
def sgdmSeq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (lam nu : ℝ) (α : ℕ → ℝ) (x₀ : E) (e : ℕ → E) : ℕ → E
  | 0 => x₀
  | 1 => x₀
  | k + 2 =>
      let prev := sgdmSeq f lam nu α x₀ e (k + 1)
      let prev₂ := sgdmSeq f lam nu α x₀ e k
      prev - α (k + 1) • (gradient f (prev + nu • (prev - prev₂)) - e (k + 1)) +
        lam • (prev - prev₂)

/-- `sgdmSeq` at index `0` equals `x₀`. -/
@[simp]
lemma sgdmSeq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (lam nu : ℝ) (α : ℕ → ℝ) (x₀ : E) (e : ℕ → E) :
    sgdmSeq f lam nu α x₀ e 0 = x₀ := by
  rfl

/-- `sgdmSeq` at index `1` equals `x₀`. -/
@[simp]
lemma sgdmSeq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (lam nu : ℝ) (α : ℕ → ℝ) (x₀ : E) (e : ℕ → E) :
    sgdmSeq f lam nu α x₀ e 1 = x₀ := by
  rfl

/-- Recursive step expansion for `sgdmSeq`. -/
lemma sgdmSeq_succ_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (lam nu : ℝ) (α : ℕ → ℝ) (x₀ : E) (e : ℕ → E) (k : ℕ) :
    sgdmSeq f lam nu α x₀ e (k + 2) =
      sgdmSeq f lam nu α x₀ e (k + 1) -
        α (k + 1) • (gradient f (sgdmSeq f lam nu α x₀ e (k + 1) +
            nu • (sgdmSeq f lam nu α x₀ e (k + 1) - sgdmSeq f lam nu α x₀ e k)) - e (k + 1)) +
        lam • (sgdmSeq f lam nu α x₀ e (k + 1) - sgdmSeq f lam nu α x₀ e k) := by
  rfl

/-- Any sequence generated by `sgdmSeq` satisfies `IsSGDMSeq`. -/
lemma isSGDMSeq_sgdmSeq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (lam nu : ℝ) (α : ℕ → ℝ) (x₀ : E) (e : ℕ → E) :
    IsSGDMSeq f lam nu α (sgdmSeq f lam nu α x₀ e) e := by
  rw [isSGDMSeq_iff]
  refine ⟨by rw [sgdmSeq_one, sgdmSeq_zero], fun k hk ↦ ?_⟩
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    rw [sgdmSeq_succ_succ, sgdmGrad_def, sgdmTilde_def, Nat.add_sub_cancel]

/-- Strong adaptedness of a stochastic `sgdmSeq` trajectory when `gradient f` is continuous and
`e k` is `ℱ (k + 1)`-strongly measurable. -/
lemma stronglyAdapted_sgdmSeq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} (hf_grad : Continuous (gradient f))
    (lam nu : ℝ) (α : ℕ → ℝ) (x₀ : E) {e : ℕ → Ω → E}
    (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) :
    StronglyAdapted ℱ (fun k ω ↦ sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact stronglyMeasurable_const
    | 1 => exact stronglyMeasurable_const
    | m + 2 =>
      have hm1 : StronglyMeasurable[ℱ (m + 2)]
          (fun ω ↦ sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) (m + 1)) :=
        (ih (m + 1) (Nat.lt_succ_self _)).mono (ℱ.mono (Nat.le_succ (m + 1)))
      have hm0 : StronglyMeasurable[ℱ (m + 2)]
          (fun ω ↦ sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) m) :=
        (ih m (by omega)).mono (ℱ.mono (by omega))
      have htilde : StronglyMeasurable[ℱ (m + 2)]
          (fun ω ↦ sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) (m + 1) +
            nu • (sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) (m + 1) -
              sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) m)) :=
        hm1.add ((hm1.sub hm0).const_smul nu)
      have hgrad : StronglyMeasurable[ℱ (m + 2)]
          (fun ω ↦ gradient f (sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) (m + 1) +
            nu • (sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) (m + 1) -
              sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) m))) :=
        hf_grad.comp_stronglyMeasurable htilde
      have he_m1 : StronglyMeasurable[ℱ (m + 2)] (e (m + 1)) := he (m + 1)
      have hstep : StronglyMeasurable[ℱ (m + 2)]
          (fun ω ↦ sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) (m + 1) -
            α (m + 1) • (gradient f (sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) (m + 1) +
              nu • (sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) (m + 1) -
                sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) m)) - e (m + 1) ω) +
            lam • (sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) (m + 1) -
              sgdmSeq f lam nu α x₀ (fun j ↦ e j ω) m)) :=
        (hm1.sub ((hgrad.sub he_m1).const_smul (α (m + 1)))).add ((hm1.sub hm0).const_smul lam)
      simpa only [sgdmSeq_succ_succ] using hstep

end ObjectiveAndTrajectory

section RademacherWitnessAndToyExample

/-- Symmetric Bernoulli `(1 / 2)` probability measure on `Bool`. -/
def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨1 / 2, by norm_num, by norm_num⟩

/-- `fairBoolMeasure` is a probability measure. -/
lemma isProbabilityMeasure_fairBool : IsProbabilityMeasure fairBoolMeasure := by
  dsimp [fairBoolMeasure]
  infer_instance

/-- Definitional unfolding of `fairBoolMeasure`. -/
lemma fairBoolMeasure_def :
    fairBoolMeasure =
      ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rfl

/-- Singleton probability mass of `fairBoolMeasure`. -/
@[simp]
lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [fairBoolMeasure_def]
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
        (MeasurableSet.singleton false) (by decide) (by decide)]
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.coe_inj, ← NNReal.coe_inj]
    simp [unitInterval.coe_symm_eq]
    norm_num
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
        (MeasurableSet.singleton true) (by decide) (by decide)]
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.coe_inj, ← NNReal.coe_inj]
    simp

private def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

private def rademacherVec (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  rademacherSign b • !₂[(0 : ℝ), 1]

private lemma norm_rademacherVec (b : Bool) : ‖rademacherVec b‖ = 1 := by
  have h1 : ‖!₂[(0 : ℝ), 1]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have h2 : |rademacherSign b| = 1 := by
    cases b <;> simp [rademacherSign]
  rw [rademacherVec, norm_smul, Real.norm_eq_abs, h1, h2, mul_one]

private lemma rademacherVec_proj_zero (b : Bool) : rademacherVec b 0 = 0 := by
  cases b <;> simp [rademacherVec, rademacherSign]

private def signStream (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  rademacherSign (ω k)

private lemma stronglyMeasurable_signStream (k : ℕ) :
    StronglyMeasurable (signStream k) :=
  (Measurable.of_discrete.comp (measurable_pi_apply k)).stronglyMeasurable

private lemma isSGDMNoise_rademacher :
    let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
    let e : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun k ω ↦ signStream (k + 1) ω • !₂[(0 : ℝ), 1]
    let ℱ := Filtration.natural signStream stronglyMeasurable_signStream
    IsProbabilityMeasure P ∧ IsSGDMNoise e ℱ P 1 := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBool
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
  let e : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ signStream (k + 1) ω • !₂[(0 : ℝ), 1]
  let ℱ := Filtration.natural signStream stronglyMeasurable_signStream
  have hind : iIndepFun signStream P :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ Measurable.of_discrete
  refine ⟨inferInstance, ?_⟩
  rw [isSGDMNoise_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hsm_c : StronglyMeasurable[MeasurableSpace.comap (signStream (k + 1)) inferInstance]
        (signStream (k + 1)) :=
      (comap_measurable (signStream (k + 1))).stronglyMeasurable
    have hsm_s : StronglyMeasurable[ℱ (k + 1)] (signStream (k + 1)) :=
      hsm_c.mono (le_iSup_of_le (k + 1) (le_iSup_of_le (le_refl (k + 1)) le_rfl))
    exact (continuous_id.smul continuous_const).comp_stronglyMeasurable hsm_s
  · intro k
    have hsm : StronglyMeasurable (e k) :=
      (continuous_id.smul continuous_const).comp_stronglyMeasurable
        (stronglyMeasurable_signStream (k + 1))
    refine MemLp.of_bound hsm.aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun ω ↦ by
      change ‖rademacherVec (ω (k + 1))‖ ≤ 1
      rw [norm_rademacherVec]
  · intro k
    have hsm_c : StronglyMeasurable[MeasurableSpace.comap (signStream (k + 1)) inferInstance]
        (signStream (k + 1)) :=
      (comap_measurable (signStream (k + 1))).stronglyMeasurable
    have hsm_rad : StronglyMeasurable[MeasurableSpace.comap (signStream (k + 1)) inferInstance]
        (e k) :=
      (continuous_id.smul continuous_const).comp_stronglyMeasurable hsm_c
    have hind_k : Indep (MeasurableSpace.comap (signStream (k + 1)) inferInstance) (ℱ k) P :=
      hind.indep_comap_natural_of_lt stronglyMeasurable_signStream (Nat.lt_succ_self k)
    have hce := condExp_indep_eq (stronglyMeasurable_signStream (k + 1)).measurable.comap_le
      (ℱ.le k) hsm_rad hind_k
    have hint : ∫ ω, e k ω ∂P = 0 := by
      have hmap : P.map (fun ω : ℕ → Bool ↦ ω (k + 1)) = fairBoolMeasure :=
        Measure.infinitePi_map_eval (fun _ ↦ fairBoolMeasure) (k + 1)
      have heq : ∫ ω, e k ω ∂P =
          ∫ b, rademacherVec b ∂(P.map (fun ω : ℕ → Bool ↦ ω (k + 1))) := by
        rw [integral_map (measurable_pi_apply (k + 1)).aemeasurable
          continuous_of_discreteTopology.aestronglyMeasurable]
        rfl
      rw [heq, hmap, fairBoolMeasure,
        ProbabilityTheory.integral_bernoulliMeasure (true : Bool) false
          ⟨1 / 2, by norm_num, by norm_num⟩ rademacherVec]
      ext i
      fin_cases i <;> simp [rademacherVec, rademacherSign]
      norm_num
    refine hce.trans ?_
    simp only [hint]
    rfl
  · intro k
    have hconst : (fun ω : ℕ → Bool ↦ ‖e k ω‖ ^ 2) = fun _ ↦ (1 : ℝ) ^ 2 := by
      ext ω
      change ‖rademacherVec (ω (k + 1))‖ ^ 2 = (1 : ℝ) ^ 2
      rw [norm_rademacherVec]
    rw [hconst, condExp_const (ℱ.le k) ((1 : ℝ) ^ 2)]

private lemma abs_cos_lt_half_dist_int_pi {y : ℝ} (hy : |Real.cos y| < 1 / 2) (n : ℤ) :
    1 / 2 < |y - (n : ℝ) * Real.pi| := by
  have hlip : |Real.cos y - Real.cos ((n : ℝ) * Real.pi)| ≤ |y - (n : ℝ) * Real.pi| :=
    Real.abs_cos_sub_cos_le y ((n : ℝ) * Real.pi)
  have hcn : |Real.cos ((n : ℝ) * Real.pi)| = 1 := by
    rw [Real.cos_int_mul_pi]
    simp
  have htri : |Real.cos ((n : ℝ) * Real.pi)| ≤
      |Real.cos y - Real.cos ((n : ℝ) * Real.pi)| + |Real.cos y| := by
    calc |Real.cos ((n : ℝ) * Real.pi)|
        = |Real.cos ((n : ℝ) * Real.pi) - 0| := by rw [sub_zero]
      _ ≤ |Real.cos ((n : ℝ) * Real.pi) - Real.cos y| + |Real.cos y - 0| :=
          abs_sub_le (Real.cos ((n : ℝ) * Real.pi)) (Real.cos y) 0
      _ = |Real.cos y - Real.cos ((n : ℝ) * Real.pi)| + |Real.cos y| := by
          rw [abs_sub_comm, sub_zero]
  linarith

private lemma bounded_of_cos_tendsto_zero_of_diff_tendsto_zero {u : ℕ → ℝ}
    (hcos : Tendsto (fun k ↦ |Real.cos (u k)|) atTop (𝓝 0))
    (hdiff : Tendsto (fun k ↦ |u (k + 1) - u k|) atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ k : ℕ, |u k| ≤ M := by
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (hcos.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdiff.eventually (gt_mem_nhds one_pos))
  let K : ℕ := max K₁ K₂
  have hcos_K : ∀ k ≥ K, |Real.cos (u k)| < 1 / 2 := fun k hk ↦
    hK₁ k ((le_max_left K₁ K₂).trans hk)
  have hdiff_K : ∀ k ≥ K, |u (k + 1) - u k| < 1 := fun k hk ↦
    hK₂ k ((le_max_right K₁ K₂).trans hk)
  let n : ℤ := ⌊u K / Real.pi⌋
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : u K ≠ (n : ℝ) * Real.pi := by
    intro heq
    have hgt := abs_cos_lt_half_dist_int_pi (hcos_K K le_rfl) n
    rw [heq, sub_self, abs_zero] at hgt
    linarith
  have hfloor : (n : ℝ) * Real.pi < u K ∧ u K < ((n : ℤ) + 1 : ℝ) * Real.pi := by
    have hfl := Int.floor_le (u K / Real.pi)
    have hlt := Int.lt_floor_add_one (u K / Real.pi)
    have hle1 : (n : ℝ) * Real.pi ≤ u K := (le_div_iff₀ hpi).mp hfl
    have hlt1 : u K < ((n : ℤ) + 1 : ℝ) * Real.pi := by
      have : (u K / Real.pi) * Real.pi < ((n : ℝ) + 1) * Real.pi :=
        mul_lt_mul_of_pos_right hlt hpi
      rwa [div_mul_cancel₀ _ hpi.ne'] at this
    exact ⟨lt_of_le_of_ne hle1 hne.symm, hlt1⟩
  have hband : ∀ k ≥ K, (n : ℝ) * Real.pi < u k ∧ u k < ((n : ℤ) + 1 : ℝ) * Real.pi := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hfloor
    | succ m hm ih =>
      have hm_d := hdiff_K m hm
      have hlo_m : 1 / 2 < |u m - (n : ℝ) * Real.pi| :=
        abs_cos_lt_half_dist_int_pi (hcos_K m hm) n
      have hhi_m : 1 / 2 < |u m - ((n + 1 : ℤ) : ℝ) * Real.pi| := by
        simpa using abs_cos_lt_half_dist_int_pi (hcos_K m hm) (n + 1)
      have hlo_m1 : 1 / 2 < |u (m + 1) - (n : ℝ) * Real.pi| :=
        abs_cos_lt_half_dist_int_pi (hcos_K (m + 1) (by omega)) n
      have hhi_m1 : 1 / 2 < |u (m + 1) - ((n + 1 : ℤ) : ℝ) * Real.pi| := by
        simpa using abs_cos_lt_half_dist_int_pi (hcos_K (m + 1) (by omega)) (n + 1)
      have hlo_pos : 0 < u m - (n : ℝ) * Real.pi := sub_pos.mpr ih.1
      have hhi_neg : u m - ((n : ℤ) + 1 : ℝ) * Real.pi < 0 := sub_neg.mpr ih.2
      rw [abs_of_pos hlo_pos] at hlo_m
      have hhi_m' : 1 / 2 < ((n : ℤ) + 1 : ℝ) * Real.pi - u m := by
        have : |u m - ((n + 1 : ℤ) : ℝ) * Real.pi| = ((n : ℤ) + 1 : ℝ) * Real.pi - u m := by
          push_cast; rw [abs_of_neg (by linarith)]; ring
        linarith
      refine ⟨?_, ?_⟩
      · by_contra hle
        rw [not_lt] at hle
        have habs : |u (m + 1) - (n : ℝ) * Real.pi| = (n : ℝ) * Real.pi - u (m + 1) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have hstep := (abs_le.mp hm_d.le).1
        linarith
      · by_contra hle
        rw [not_lt] at hle
        have habs : |u (m + 1) - ((n + 1 : ℤ) : ℝ) * Real.pi| =
            u (m + 1) - ((n : ℤ) + 1 : ℝ) * Real.pi := by
          push_cast; rw [abs_of_nonneg (by linarith)]
        have hstep := (abs_le.mp hm_d.le).2
        linarith
  let M_tail : ℝ := max |(n : ℝ) * Real.pi| |((n : ℤ) + 1 : ℝ) * Real.pi|
  let M_init : ℝ := (Finset.range (K + 1)).sup' (Finset.nonempty_range_add_one) fun k ↦ |u k|
  refine ⟨max M_tail M_init, fun k ↦ ?_⟩
  rcases le_or_gt K k with hk | hk
  · have hb := hband k hk
    have ha : |u k| ≤ M_tail := by
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le _ |>.trans hb.1.le),
        le_trans hb.2.le (le_abs_self _ |>.trans (le_max_right _ _))⟩
    exact ha.trans (le_max_left _ _)
  · have hmem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)
    exact (Finset.le_sup' (fun j ↦ |u j|) hmem).trans (le_max_right _ _)

/-- **Joint intended-domain nonconvex KL + SGDM consistency witness (`coro:local-rate`)**:
exhibits a genuine probability space, nonconvex `1`-smooth lower-bounded objective
`nonconvexSinQuad` satisfying `HasLojasiewiczOnCrit`, non-stationary initial point `!₂[0, 1]`,
nonzero momentum `λ = 1 / 2`, `ν = 1 / 2`, polynomial step sizes
`polyStepSchedule (1 / 2) 1 (3 / 4)`, and i.i.d. Rademacher noise satisfying all hypotheses of
`local_rate`, with `P (boundedSubseqEvent x) = 1` and full-probability convergence event
`P R = 1`. -/
theorem nonconvex_sgdm_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f := nonconvexSinQuad
    let α := polyStepSchedule (1 / 2) 1 (3 / 4)
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_hP : IsProbabilityMeasure P) (x e : ℕ → Ω → E),
      IsSmoothLowerBounded 1 0 f ∧ ¬ ConvexOn ℝ Set.univ f ∧ HasLojasiewiczOnCrit f ∧
      (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧
      gradient f !₂[(0 : ℝ), 1] ≠ 0 ∧
      IsSGDMProcess ℱ f (1 / 2) (1 / 2) α x e ∧ IsSGDMNoise e ℱ P 1 ∧
      P (boundedSubseqEvent x) = 1 ∧
      ∃ xStar : Ω → E, StronglyMeasurable xStar ∧
        ∃ R : Set Ω, MeasurableSet R ∧ R ⊆ boundedSubseqEvent x ∧ P R = 1 ∧
          ∀ ω ∈ R, xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω)) ∧
            ∀ θ : ℝ, HasSmoothLojasiewiczAt f (xStar ω) θ → ∀ ε : ℝ, 0 < ε →
              (fun k : ℕ ↦ ‖x k ω - xStar ω‖) =o[atTop]
                (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePhi (3 / 4) θ - ε)) ∧
              (fun k : ℕ ↦ |f (x k ω) - f (xStar ω)|) =o[atTop]
                (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePsi (3 / 4) θ - ε)) ∧
              (fun k : ℕ ↦ ‖gradient f (x k ω)‖ ^ 2) =o[atTop]
                (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePsi (3 / 4) θ - ε)) := by
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
  let e : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ signStream (k + 1) ω • !₂[(0 : ℝ), 1]
  let ℱ := Filtration.natural signStream stronglyMeasurable_signStream
  obtain ⟨hP, he_noise⟩ := isSGDMNoise_rademacher
  let α := polyStepSchedule (1 / 2) 1 (3 / 4)
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  let x : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ sgdmSeq nonconvexSinQuad (1 / 2) (1 / 2) α x₀ (fun j ↦ e j ω) k
  have hf := isSmoothLowerBounded_nonconvexSinQuad
  have hkl := hasLojasiewiczOnCrit_nonconvexSinQuad
  have hgrad_x₀ : gradient nonconvexSinQuad x₀ ≠ 0 := by
    intro h0
    have hmem := (mem_critSet_nonconvexSinQuad_iff x₀).mp (mem_critSet_iff.mpr h0)
    have h1 : x₀ 1 = 0 := hmem.2
    norm_num [x₀] at h1
  have hgrad_cont : Continuous (gradient nonconvexSinQuad) :=
    hf.hasLipschitzGrad.continuous_grad
  have hx_proc : IsSGDMProcess ℱ nonconvexSinQuad (1 / 2) (1 / 2) α x e := by
    rw [isSGDMProcess_iff]
    refine ⟨⟨x₀, fun _ ↦ ⟨rfl, rfl⟩⟩, ?_, ?_⟩
    · exact stronglyAdapted_sgdmSeq hgrad_cont (1 / 2) (1 / 2) α x₀ he_noise.stronglyMeasurable_succ
    · intro ω
      exact isSGDMSeq_sgdmSeq nonconvexSinQuad (1 / 2) (1 / 2) α x₀ (fun j ↦ e j ω)
  have hbasic := isBasicStepSize_polyStepSchedule (α := 1 / 2) (β := 1) (γ := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have herr_ae : ∀ᵐ ω ∂P,
      ω ∈ errorEvent α (fun _ ↦ 1) (canonicalWindow 1 (1 / 2) (1 / 2)) e :=
    ae_mem_errorEvent he_noise hbasic.isAdmissibleStepSize
  have hbx_ae : ∀ᵐ ω ∂P, ω ∈ boundedSubseqEvent x := by
    filter_upwards [herr_ae] with ω hω
    obtain ⟨_, _, _, _, _, _, _, hxprev, hgx, _, _, _⟩ :=
      global_convergence_pathwise hf ⟨by norm_num, by norm_num⟩ (by norm_num) hbasic hx_proc
        he_noise hω
    have hcos_lim : Tendsto (fun k ↦ |Real.cos (x k ω 0)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hgx
      rw [gradient_nonconvexSinQuad]
      have h1 := PiLp.norm_apply_le (!₂[Real.cos (x k ω 0), x k ω 1]) (0 : Fin 2)
      simpa [Real.norm_eq_abs] using h1
    have hdiff0_lim : Tendsto (fun k ↦ |x (k + 1) ω 0 - x k ω 0|) atTop (𝓝 0) := by
      have hshift : Tendsto (fun k ↦ ‖x (k + 1) ω - x k ω‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.add_sub_cancel] using
          hxprev.comp (tendsto_add_atTop_nat 1)
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hshift
      have h1 := PiLp.norm_apply_le (x (k + 1) ω - x k ω) (0 : Fin 2)
      simpa [Real.norm_eq_abs] using h1
    obtain ⟨M₀, hM₀⟩ := bounded_of_cos_tendsto_zero_of_diff_tendsto_zero hcos_lim hdiff0_lim
    have hx1_lim : Tendsto (fun k ↦ |x k ω 1|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hgx
      rw [gradient_nonconvexSinQuad]
      have h1 := PiLp.norm_apply_le (!₂[Real.cos (x k ω 0), x k ω 1]) (1 : Fin 2)
      simpa [Real.norm_eq_abs] using h1
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hx1_lim.eventually (gt_mem_nhds one_pos))
    let M₁_init : ℝ := (Finset.range (K₁ + 1)).sup' Finset.nonempty_range_add_one fun k ↦ |x k ω 1|
    let M₁ : ℝ := max 1 M₁_init
    have hM₁ : ∀ k : ℕ, |x k ω 1| ≤ M₁ := fun k ↦ by
      rcases le_or_gt K₁ k with hk | hk
      · exact (hK₁ k hk).le.trans (le_max_left _ _)
      · have hmem : k ∈ Finset.range (K₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)
        exact (Finset.le_sup' (fun j ↦ |x j ω 1|) hmem).trans (le_max_right _ _)
    let M : ℕ := Nat.ceil (|M₀| + |M₁|) + 1
    refine mem_boundedSubseqEvent_iff_frequently.mpr ⟨M, ?_⟩
    refine Filter.Eventually.frequently (Eventually.of_forall fun k ↦ ?_)
    have hnorm : ‖x k ω‖ ≤ |M₀| + |M₁| := by
      have htri : ‖x k ω‖ ≤ |x k ω 0| + |x k ω 1| := by
        have hsq : ‖x k ω‖ ^ 2 = (x k ω 0) ^ 2 + (x k ω 1) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hle : ‖x k ω‖ ^ 2 ≤ (|x k ω 0| + |x k ω 1|) ^ 2 := by
          rw [hsq, add_sq, sq_abs, sq_abs]
          nlinarith [abs_nonneg (x k ω 0), abs_nonneg (x k ω 1)]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle
      have h0 : |x k ω 0| ≤ |M₀| := (hM₀ k).trans (le_abs_self M₀)
      have h1 : |x k ω 1| ≤ |M₁| := (hM₁ k).trans (le_abs_self M₁)
      linarith
    have hceil : |M₀| + |M₁| ≤ (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith [Nat.le_ceil (|M₀| + |M₁|)]
    exact hnorm.trans hceil
  have hbx_meas : MeasurableSet (boundedSubseqEvent x) :=
    measurableSet_boundedSubseqEvent fun k ↦ (hx_proc.stronglyAdapted k).mono (ℱ.le k)
  have hbx_prob : P (boundedSubseqEvent x) = 1 :=
    (mem_ae_iff_prob_eq_one hbx_meas).mp hbx_ae
  obtain ⟨xStar, hxStar, _, R, hRm, hRsub, hRp, hR⟩ :=
    local_rate hf hkl ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ hx_proc he_noise
  refine ⟨ℕ → Bool, inferInstance, ℱ, P, hP, x, e, hf, not_convexOn_nonconvexSinQuad, hkl,
    ⟨by norm_num, by norm_num⟩, by norm_num, hgrad_x₀, hx_proc, he_noise, hbx_prob, xStar, hxStar,
    R, hRm, hRsub, hRp.trans hbx_prob, fun ω hω ↦ ?_⟩
  obtain ⟨hc, hl, hlt, _⟩ := hR ω hω
  exact ⟨hc, hl, hlt (by norm_num)⟩

/-- **Section 3.1 motivation example (`subsec:toy-example`, `sgdm.tex`, lines 444–458)**:
for `f(x₁, x₂) = Real.sin x₁` on `EuclideanSpace ℝ (Fin 2)` and i.i.d. Rademacher noise
`e^k = ±[0, 1]ᵀ`, `f` is `1`-Lipschitz-smooth, `IsSGDMNoise e ℱ P 1` holds,
`⟪∇f(y), e^k(ω)⟫ = 0` for every `y, k, ω`, and for the `SGD` update (`λ = 0, ν = 0`) with
non-summable nonnegative step sizes `¬ Summable α`, we have `α k ≤ ‖x (k + 1) ω - x k ω‖` for
all `k ≥ 1` and `¬ Summable (fun k ↦ ‖x (k + 1) ω - x k ω‖)` for every `ω`. -/
theorem section3_1_non_summable_sgd {α : ℕ → ℝ} (hα_pos : ∀ k ≥ 1, 0 ≤ α k)
    (hα_ns : ¬ Summable α) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun y ↦ Real.sin (y 0)
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_hP : IsProbabilityMeasure P) (x e : ℕ → Ω → E),
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧ IsSGDMNoise e ℱ P 1 ∧
      IsSGDMProcess ℱ f 0 0 α x e ∧
      (∀ (y : E) (k : ℕ) (ω : Ω), ⟪gradient f y, e k ω⟫ = 0) ∧
      (∀ (ω : Ω) (k : ℕ), 1 ≤ k → α k ≤ ‖x (k + 1) ω - x k ω‖) ∧
      ∀ ω : Ω, ¬ Summable (fun k ↦ ‖x (k + 1) ω - x k ω‖) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun y ↦ Real.sin (y 0)
  have hf_fderiv : ∀ y : E, HasFDerivAt f (innerSL ℝ !₂[Real.cos (y 0), 0]) y := by
    intro y
    have hp0 : HasFDerivAt (fun z : E ↦ z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hs0 : HasFDerivAt f (Real.cos (y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := by
      simpa [f, Function.comp_def] using (Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y hp0
    refine hs0.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, innerSL_apply_apply,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    change Real.cos (y 0) * v 0 = v 0 * Real.cos (y 0) + v 1 * 0
    ring
  have hf_grad : ∀ y : E, gradient f y = !₂[Real.cos (y 0), 0] := by
    intro y
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, (hf_fderiv y).fderiv]
    rfl
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    refine ⟨zero_le_one, fun y ↦ ?_, fun y z ↦ ?_⟩
    · rw [hf_grad y]; exact hf_fderiv y
    · rw [hf_grad y, hf_grad z, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      change (Real.cos (y 0) - Real.cos (z 0)) ^ 2 + (0 - 0) ^ 2 ≤
          (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2
      have hcos : (Real.cos (y 0) - Real.cos (z 0)) ^ 2 ≤ (y 0 - z 0) ^ 2 := by
        rw [sq_le_sq]
        exact Real.abs_cos_sub_cos_le (y 0) (z 0)
      linarith [hcos, sq_nonneg (y 1 - z 1)]
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)
  let e : ℕ → (ℕ → Bool) → E := fun k ω ↦ signStream (k + 1) ω • !₂[(0 : ℝ), 1]
  let ℱ := Filtration.natural signStream stronglyMeasurable_signStream
  obtain ⟨hP, he_noise⟩ := isSGDMNoise_rademacher
  let x : ℕ → (ℕ → Bool) → E := fun k ω ↦ sgdmSeq f 0 0 α x₀ (fun j ↦ e j ω) k
  have hx_proc : IsSGDMProcess ℱ f 0 0 α x e := by
    rw [isSGDMProcess_iff]
    refine ⟨⟨x₀, fun _ ↦ ⟨rfl, rfl⟩⟩, ?_, ?_⟩
    · exact stronglyAdapted_sgdmSeq hf_smooth.continuous_grad 0 0 α x₀
        he_noise.stronglyMeasurable_succ
    · intro ω
      exact isSGDMSeq_sgdmSeq f 0 0 α x₀ (fun j ↦ e j ω)
  have horth : ∀ (y : E) (k : ℕ) (ω : ℕ → Bool), ⟪gradient f y, e k ω⟫ = 0 := by
    intro y k ω
    rw [hf_grad y, PiLp.inner_apply, Fin.sum_univ_two]
    rw [show e k ω = rademacherVec (ω (k + 1)) from rfl, rademacherVec_proj_zero]
    simp
  have hstep_ge : ∀ (ω : ℕ → Bool) (k : ℕ), 1 ≤ k → α k ≤ ‖x (k + 1) ω - x k ω‖ := by
    intro ω k hk
    have hupd := (hx_proc.isSGDMSeq ω).step hk
    have hdiff : x (k + 1) ω - x k ω = -(α k • (gradient f (x k ω) - e k ω)) := by
      rw [hupd, sgdmGrad_def, sgdmTilde_zero, zero_smul, add_zero]
      abel
    have he1 : ‖e k ω‖ = 1 := by
      rw [show e k ω = rademacherVec (ω (k + 1)) from rfl, norm_rademacherVec]
    have hnorm_sq : ‖gradient f (x k ω) - e k ω‖ ^ 2 =
        ‖gradient f (x k ω)‖ ^ 2 + ‖e k ω‖ ^ 2 := by
      rw [norm_sub_sq_real, horth, mul_zero, sub_zero]
    have hnorm_ge1 : 1 ≤ ‖gradient f (x k ω) - e k ω‖ := by
      rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, hnorm_sq, he1, one_pow]
      linarith [sq_nonneg ‖gradient f (x k ω)‖]
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (hα_pos k hk)]
    exact le_mul_of_one_le_right (hα_pos k hk) hnorm_ge1
  refine ⟨ℕ → Bool, inferInstance, ℱ, P, hP, x, e, hf_smooth, he_noise, hx_proc, horth,
    hstep_ge, ?_⟩
  intro ω hsum
  apply hα_ns
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ hα_pos (k + 1) (by omega))
    (fun k ↦ hstep_ge ω (k + 1) (by omega)) ?_
  exact (summable_nat_add_iff 1).mpr hsum

end RademacherWitnessAndToyExample

end Papers.arxiv_2405_16954
