module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03188.MASDynamics
public import Papers.arxiv_2409_03188.TBGStability
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Counterexamples to Compiled Paper Discrepancies (`README.md` `## Formalization Notes`)

Formal counterexamples on canonical Euclidean and graph-Laplacian carriers demonstrating the five
mathematical discrepancies in `arXiv:2409.03188` (`pre9.4.tex`) under
all standing assumptions of the paper.
-/

public section

namespace Papers.arxiv_2409_03188

open Filter Matrix _root_.SimpleGraph
open scoped Topology

/-! ### Scalar-to-`AgentVec 1` Helpers -/

/-- Canonical embedding `ℝ → AgentVec 1` (`EuclideanSpace ℝ (Fin 1)`). -/
noncomputable def errVec1 (t : ℝ) : AgentVec 1 :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ t

@[simp]
theorem errVec1_apply (t : ℝ) (i : Fin 1) : errVec1 t i = t := by
  unfold errVec1; rfl

private lemma errVec1_coord (x : AgentVec 1) : errVec1 (x 0) = x := by
  ext i; fin_cases i; simp

private lemma norm_errVec1_sub (x y : AgentVec 1) : ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs (x 0 - y 0)

private lemma norm_errVec1 (x : AgentVec 1) : ‖x‖ = |x 0| := by
  simpa using norm_errVec1_sub x 0

private lemma inner_errVec1 (x y : AgentVec 1) : inner ℝ x y = x 0 * y 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private noncomputable def proj0CLM : AgentVec 1 →L[ℝ] ℝ where
  toFun z := z 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)

private lemma proj0CLM_apply (z : AgentVec 1) : proj0CLM z = z 0 := rfl

private lemma gradient_errVec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (errVec1 s)) (g' t) t) (x : AgentVec 1) :
    gradient f x = errVec1 (g' (x 0)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hf (x 0)).hasFDerivAt.comp x proj0CLM.hasFDerivAt
  have hfun : (fun s : ℝ ↦ f (errVec1 s)) ∘ proj0CLM = f := by
    ext z; exact congrArg f (errVec1_coord z)
  have hlin : (ContinuousLinearMap.toSpanSingleton ℝ (g' (x 0))).comp proj0CLM =
      InnerProductSpace.toDual ℝ (AgentVec 1) (errVec1 (g' (x 0))) := by
    ext z; simp [inner_errVec1, proj0CLM_apply, mul_comm]
  rwa [hfun, hlin] at hcomp

private lemma differentiable_errVec1 {f : AgentVec 1 → ℝ} {g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (errVec1 s)) (g' t) t) :
    Differentiable ℝ f := by
  intro x
  have hcomp := (hf (x 0)).hasFDerivAt.comp x proj0CLM.hasFDerivAt
  have hfun : (fun s : ℝ ↦ f (errVec1 s)) ∘ proj0CLM = f := by
    ext z; exact congrArg f (errVec1_coord z)
  rw [hfun] at hcomp
  exact hcomp.differentiableAt

/-! ### Erratum 1: Strict Inequality at `z₁ = z₂` in Strong Convexity (`pre9.4.tex:221`) -/

/-- Standard `1`-strongly convex quadratic `f(x) = (1/2) ‖x‖²` on `AgentVec 1`. -/
noncomputable def quadHalf (x : AgentVec 1) : ℝ :=
  (1 / 2) * ‖x‖ ^ 2

private lemma hasDerivAt_quadHalf1D (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ quadHalf (errVec1 s)) t t := by
  have heq : (fun s : ℝ ↦ quadHalf (errVec1 s)) = fun s : ℝ ↦ (1 / 2) * s ^ 2 := by
    ext s; simp [quadHalf, norm_errVec1, sq_abs]
  rw [heq]
  have h := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
  convert h using 1; simp

theorem quadHalf_isStrongConvexGrad : IsStrongConvexGrad 1 quadHalf := by
  rw [isStrongConvexGrad_iff]
  refine ⟨by norm_num, fun z₁ z₂ ↦ ?_, differentiable_errVec1 hasDerivAt_quadHalf1D⟩
  rw [gradient_errVec1 hasDerivAt_quadHalf1D z₁, inner_errVec1, norm_errVec1_sub, sq_abs]
  simp only [quadHalf, norm_errVec1, sq_abs, errVec1_apply, PiLp.sub_apply]
  nlinarith [sq_nonneg (z₂ 0 - z₁ 0)]

/-- Counterexample to Definition 2.5 (`pre9.4.tex:221`): `quadHalf` is `1`-strongly convex, yet
the strict inequality `f z + ⟪∇f z, z - z⟫ + (1/2) ‖z - z‖² < f z` is `False` at `z = 0`. -/
theorem erratum_strongConvex_strict_at_diagonal :
    IsStrongConvexGrad 1 quadHalf ∧
      ¬ (quadHalf 0 + inner ℝ (gradient quadHalf 0) ((0 : AgentVec 1) - 0) +
        (1 / 2) * ‖(0 : AgentVec 1) - 0‖ ^ 2 < quadHalf 0) := by
  refine ⟨quadHalf_isStrongConvexGrad, ?_⟩
  simp [quadHalf]

/-! ### Erratum 2: Contraction Boundary `δ = α / D` in Theorem 4.3 (`pre9.4.tex:363`) -/

/-- Counterexample to Theorem 4.3 (`pre9.4.tex:363`): at `δ = α / D` (`α = 2`, `D = 1`, `δ = 2`),
`μ_{α - δ D, D}(t, τ) = 1` does not decay to `0` as `t → ∞`, and `V(t) = 1` solves
`V'(t) = (-2 + 2) V(t) = 0` without decaying to `0`. -/
theorem erratum_contraction_threshold_boundary :
    IsGenTBGBoundB expTBGKernel expTBG0Deriv 1 ∧
      (∀ t tau : ℝ, genTBGEnvelope expTBGKernel (2 - 1 * 2) 1 t tau = 1) ∧
      ¬ Tendsto (fun t : ℝ ↦ genTBGEnvelope expTBGKernel (2 - 1 * 2) 1 t 0) atTop (𝓝 0) ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) ((-2 + 2) * 1) t) ∧
      ¬ Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := by
  have hconst_nt : ¬ Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    intro h
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at h10
  refine ⟨isGenTBGBoundB_expTBGKernel (by norm_num), ?_, ?_, ?_, hconst_nt⟩
  · intro t tau; simp [genTBGEnvelope_apply]
  · simp only [genTBGEnvelope_apply]; norm_num
  · intro t; simpa using hasDerivAt_const t (1 : ℝ)

/-! ### Errata 3 & 4: Two-Agent Path Graph `P₂` Lyapunov Discrepancies (`pre9.4.tex:733, 864`) -/

/-- Connected undirected 2-agent path graph `P₂` (`0 - 1`). -/
def path2Graph : SimpleGraph (Fin 2) where
  Adj i j := i ≠ j
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

instance : DecidableRel path2Graph.Adj := fun i j ↦ inferInstanceAs (Decidable (i ≠ j))

/-- Graph Laplacian `L = [1, -1; -1, 1]` of `P₂` (`λ₂ = 2`, `λ_N(L²) = 4`). -/
def laplacianP2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ 1, -1; -1,  1]

private lemma laplacianP2_apply (i j : Fin 2) :
    laplacianP2 i j = if i = j then 1 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [laplacianP2]

theorem laplacianP2_eq_lapMatrix : laplacianP2 = path2Graph.lapMatrix ℝ := by
  ext i j
  rw [laplacianP2_apply]
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
    path2Graph.degree_eq_sum_if_adj (R := ℝ), Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [path2Graph]

/-- Spectral certificate `ConnectedLaplacianData` for `P₂` (`λ₂ = 2`, `λ_N(L²) = 4`). -/
theorem connectedLaplacianData_P2 : ConnectedLaplacianData laplacianP2 where
  two_le_card := by decide
  isSymm := by rw [laplacianP2_eq_lapMatrix]; exact path2Graph.isSymm_lapMatrix ℝ
  posSemidef := by rw [laplacianP2_eq_lapMatrix]; exact path2Graph.posSemidef_lapMatrix ℝ
  ker_consensus x := by
    constructor
    · intro hx i j
      have h0 := congrFun hx 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, laplacianP2_apply,
        Pi.zero_apply] at h0
      norm_num at h0; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · intro h; ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, laplacianP2_apply, Pi.zero_apply]
      fin_cases i <;> norm_num <;> linarith [h 0 1]
  exists_eigs := by
    refine ⟨2, 4, by norm_num, by norm_num, fun x hx ↦ ?_, fun x ↦ ?_⟩
    · simp only [Fin.sum_univ_two] at hx
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, laplacianP2_apply]
      norm_num; nlinarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, laplacianP2_apply]
      norm_num; nlinarith [sq_nonneg (x 0 + x 1)]

/-- Orthogonal `R₂ᵀ`-projection `δ₂ = (ẑ₀ - ẑ₁) / √2` on `P₂` (`pre9.4.tex:608`). -/
noncomputable def delta2P2 (zhat : Fin 2 → AgentVec 1) : ℝ :=
  (zhat 0 0 - zhat 1 0) / Real.sqrt 2

/-- RAP Lyapunov functional `V` (`pre9.4.tex:633`) specialized to `P₂`:
`V = (ρ/2)(‖ξ‖² + ‖η‖²) + (β/2)‖δ₂ + ω₂‖² + (γ/2)‖ξ - η‖²`. -/
noncomputable def rapLyapunovP2 (rho beta gamma : ℝ)
    (xhat yhat zhat uhat : Fin 2 → AgentVec 1) : ℝ :=
  (rho / 2) * (∑ i : Fin 2, ‖xhat i‖ ^ 2 + ∑ i : Fin 2, ‖yhat i‖ ^ 2) +
    (beta / 2) * (delta2P2 zhat + delta2P2 uhat) ^ 2 +
    (gamma / 2) * ∑ i : Fin 2, ‖xhat i - yhat i‖ ^ 2

/-- Counterexample to Theorem 6 (`\label{thth1}`, `pre9.4.tex:718, 733-742`): on `P₂`
(`λ₂ = 2`, `λ_N(L²) = 4`) with `f_i ≡ 0`, `(4.13)`-admissible weights
`ρ = 19, β = 4, γ = 2`, and `ϱ = 1`, at `x̂ = 0, ŷ = 0, ẑ = (1, -1), û = (-1, 1)`, `V = 0`
while `ẑ ≠ 0`, `L ẑ ≠ 0`, and `+ ϱ ((ρ + 2γ)/2) ‖δ₂‖² = 23 > 0`, refuting `‖ẑ‖² ≤ C V`. -/
theorem erratum_rap_lyapunov_uncontrolled_delta2 :
    let xhat : Fin 2 → AgentVec 1 := fun _ ↦ 0
    let yhat : Fin 2 → AgentVec 1 := fun _ ↦ 0
    let zhat : Fin 2 → AgentVec 1 := ![errVec1 1, errVec1 (-1)]
    let uhat : Fin 2 → AgentVec 1 := ![errVec1 (-1), errVec1 1]
    ConnectedLaplacianData laplacianP2 ∧
      (2 : ℝ) / 2 - 1 / 2 ≥ 1 / 2 ∧
      (4 : ℝ) * 2 - 3 / 2 * 4 ≥ 1 / 2 ∧
      (19 : ℝ) - 4 ^ 2 / 2 - 2 ^ 2 * 4 / 2 - 2 ^ 2 / 2 ≥ 1 / 2 ∧
      (19 : ℝ) * 2 + 2 * 2 - 1 / 2 - 4 ^ 2 ≥ 0 ∧
      rapLyapunovP2 19 4 2 xhat yhat zhat uhat = 0 ∧
      zhat ≠ 0 ∧
      (laplacianP2 *ᵥ fun i ↦ zhat i 0) ≠ 0 ∧
      1 * ((19 + 2 * 2) / 2) * delta2P2 zhat ^ 2 = 23 ∧
      (∀ C : ℝ, ¬ (∑ i : Fin 2, ‖zhat i‖ ^ 2 ≤ C * rapLyapunovP2 19 4 2 xhat yhat zhat uhat)) ∧
      (∀ C : ℝ, ¬ (delta2P2 zhat ^ 2 ≤ C * rapLyapunovP2 19 4 2 xhat yhat zhat uhat)) := by
  intro xhat yhat zhat uhat
  have hd2 : delta2P2 zhat ^ 2 = 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [delta2P2, zhat, Matrix.cons_val_zero, Matrix.cons_val_one, errVec1_apply]
    rw [div_pow, hsq]; norm_num
  have hV0 : rapLyapunovP2 19 4 2 xhat yhat zhat uhat = 0 := by
    have hdu : delta2P2 zhat + delta2P2 uhat = 0 := by
      simp only [delta2P2, zhat, uhat, Matrix.cons_val_zero, Matrix.cons_val_one, errVec1_apply]
      ring
    simp [rapLyapunovP2, xhat, yhat, hdu]
  have hznorm : ∑ i : Fin 2, ‖zhat i‖ ^ 2 = 2 := by
    simp only [Fin.sum_univ_two, zhat, norm_errVec1, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, errVec1_apply]
    norm_num
  have hzne : zhat ≠ 0 := by intro h; rw [h] at hznorm; simp at hznorm
  have hLzne : (laplacianP2 *ᵥ fun i ↦ zhat i 0) ≠ 0 := by
    intro h; have h0 := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, laplacianP2_apply, zhat,
      Matrix.cons_val_zero, Matrix.cons_val_one, errVec1_apply, Pi.zero_apply] at h0
    norm_num at h0
  refine ⟨connectedLaplacianData_P2, by norm_num, by norm_num, by norm_num, by norm_num,
    hV0, hzne, hLzne, ?_, ?_, ?_⟩
  · rw [hd2]; norm_num
  · intro C; rw [hV0, mul_zero, hznorm]; norm_num
  · intro C; rw [hV0, mul_zero, hd2]; norm_num

/-- Counterexample to Theorem 4.11 (`pre9.4.tex:864`): on `P₂` (`λ₂(L) = 2`), along the consensus
eigenvector `x̂ = (1, 1)` (`ξ₂ = 0`, `ξ₁ ≠ 0`), `-x̂ᵀ L x̂ = 0 > -2 ‖x̂‖² = -4`, refuting
`-x̂ᵀ L x̂ ≤ -λ₂(L) ξᵀ ξ`. Moreover, for `f_i ≡ 0`, any differentiable trajectory `(x, w)` of
MAS (4.11) starting at `x(0) = (1, 1)` preserves `(x₀(t) + x₁(t)) / 2 = 1` for all `t`. -/
theorem erratum_consensus_lyapunov_xi1_mode :
    let xhat : Fin 2 → AgentVec 1 := fun _ ↦ errVec1 1
    ConnectedLaplacianData laplacianP2 ∧
      -(∑ i : Fin 2, xhat i 0 * (laplacianP2 *ᵥ fun j ↦ xhat j 0) i) = 0 ∧
      -2 * ∑ i : Fin 2, ‖xhat i‖ ^ 2 = -4 ∧
      ¬ (-(∑ i : Fin 2, xhat i 0 * (laplacianP2 *ᵥ fun j ↦ xhat j 0) i) ≤
          -2 * ∑ i : Fin 2, ‖xhat i‖ ^ 2) ∧
      ∀ (A : ℝ → ℝ) (x w : ℝ → Fin 2 → AgentVec 1),
        x 0 = xhat →
        (∀ (t : ℝ) (i : Fin 2),
          HasDerivAt (fun s : ℝ ↦ x s i 0)
            (-A t * (laplacianP2 *ᵥ fun j ↦ x t j 0 + w t j 0) i) t) →
        (∀ t : ℝ, (x t 0 0 + x t 1 0) / 2 = 1) ∧
        ¬ Tendsto (fun t : ℝ ↦ ∑ i : Fin 2, ‖x t i‖ ^ 2) atTop (𝓝 0) := by
  intro xhat
  have hquad : -(∑ i : Fin 2, xhat i 0 * (laplacianP2 *ᵥ fun j ↦ xhat j 0) i) = 0 := by
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, laplacianP2_apply, xhat]
  have hnorm : -2 * ∑ i : Fin 2, ‖xhat i‖ ^ 2 = -4 := by
    simp only [Fin.sum_univ_two, xhat, norm_errVec1, sq_abs, errVec1_apply]; norm_num
  refine ⟨connectedLaplacianData_P2, hquad, hnorm, ?_, ?_⟩
  · rw [hquad, hnorm]; norm_num
  · intro A x w hx0 hode
    have hsum_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x s 0 0 + x s 1 0) 0 t := by
      intro t
      have hcancel :
          -A t * (laplacianP2 *ᵥ fun j ↦ x t j 0 + w t j 0) 0 +
            -A t * (laplacianP2 *ᵥ fun j ↦ x t j 0 + w t j 0) 1 = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, laplacianP2_apply]
        norm_num; ring
      convert (hode t 0).add (hode t 1) using 1
      exact hcancel.symm
    have hconst : ∀ t : ℝ, x t 0 0 + x t 1 0 = 2 := by
      intro t
      have hinit : x 0 0 0 + x 0 1 0 = 2 := by rw [hx0]; simp [xhat]; norm_num
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ x s 0 0 + x s 1 0)
          (fun _ ↦ 0) ht (fun s _ ↦ (hsum_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ hsum_deriv s)
        have hdiff_ne : (0 : ℝ) - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
        have hnum : (x 0 0 0 + x 0 1 0) - (x t 0 0 + x t 1 0) = 0 := by
          field_simp [hdiff_ne] at hc; linarith
        linarith
      · exact hinit
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ x s 0 0 + x s 1 0)
          (fun _ ↦ 0) ht (fun s _ ↦ (hsum_deriv s).continuousAt.continuousWithinAt)
          (fun s _ ↦ hsum_deriv s)
        have hdiff_ne : t - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
        have hnum : (x t 0 0 + x t 1 0) - (x 0 0 0 + x 0 1 0) = 0 := by
          field_simp [hdiff_ne] at hc; linarith
        linarith
    refine ⟨fun t ↦ by linarith [hconst t], fun htend ↦ ?_⟩
    have hge2 : ∀ t : ℝ, 2 ≤ ∑ i : Fin 2, ‖x t i‖ ^ 2 := by
      intro t
      simp only [Fin.sum_univ_two, norm_errVec1, sq_abs]
      nlinarith [hconst t, sq_nonneg (x t 0 0 - x t 1 0)]
    have hlim_ge : (2 : ℝ) ≤ 0 := ge_of_tendsto' htend hge2
    linarith

/-! ### Erratum 5: Non-Convex KKT Strict Maximizer (`pre9.4.tex:805, 937`) -/

/-- Smooth non-convex objective `f(x) = 1 + cos(x₀)` on `AgentVec 1`, globally minimized at
`errVec1 π` (`f = 0`) while having a strict local maximizer at the stationary point `0`. -/
noncomputable def cosPlusOneCost (x : AgentVec 1) : ℝ :=
  1 + Real.cos (x 0)

theorem cosPlusOneCost_def :
    cosPlusOneCost = fun x : AgentVec 1 ↦ 1 + Real.cos (x 0) := by
  unfold cosPlusOneCost; rfl

@[simp]
theorem cosPlusOneCost_apply (x : AgentVec 1) :
    cosPlusOneCost x = 1 + Real.cos (x 0) := by
  rw [cosPlusOneCost_def]

private lemma hasDerivAt_cosPlusOne1D (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cosPlusOneCost (errVec1 s)) (-Real.sin t) t := by
  simp only [cosPlusOneCost_apply, errVec1_apply]
  exact (Real.hasDerivAt_cos t).const_add (1 : ℝ)

/-- `cosPlusOneCost` is `1`-smooth on `AgentVec 1` (`IsMSmooth 1 cosPlusOneCost`). -/
theorem cosPlusOneCost_isMSmooth : IsMSmooth 1 cosPlusOneCost := by
  rw [isMSmooth_iff]
  refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, differentiable_errVec1 hasDerivAt_cosPlusOne1D⟩
  rw [gradient_errVec1 hasDerivAt_cosPlusOne1D z₁,
    gradient_errVec1 hasDerivAt_cosPlusOne1D z₂,
    norm_errVec1_sub, norm_errVec1_sub, errVec1_apply, errVec1_apply, one_mul]
  have hlip := Real.lipschitzWith_sin.dist_le_mul (z₁ 0) (z₂ 0)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
  rw [show -Real.sin (z₁ 0) - -Real.sin (z₂ 0) = -(Real.sin (z₁ 0) - Real.sin (z₂ 0)) by ring,
    abs_neg]
  exact hlip

/-- Counterexample to Corollary 1(5) (`\label{c14}`, `pre9.4.tex:805`) and Corollary 2(5)
(`\label{c9}`, `pre9.4.tex:937`): on `P₂` with `1`-smooth non-convex cost
`f₁(x) = f₂(x) = cosPlusOneCost x = 1 + cos(x₀)` attaining its global minimum `0` at `x = π`,
`x* = (0, 0)` is a KKT point for both RAP (`q = 0`) and consensus optimization (`∇f_i(0) = 0`),
yet `f(x) < f(0)` for every `0 < ‖x‖ < π`, so `x* = (0, 0)` is a strict local maximizer and fails
local optimality for every radius `r > 0`. -/
theorem erratum_nonconvex_kkt_strict_maximizer :
    let f : Fin 2 → AgentVec 1 → ℝ := fun _ ↦ cosPlusOneCost
    let xStar : Fin 2 → AgentVec 1 := fun _ ↦ 0
    ConnectedLaplacianData laplacianP2 ∧
      IsMSmooth 1 cosPlusOneCost ∧
      (∀ i : Fin 2, ∃ x_min : AgentVec 1, ∀ z : AgentVec 1, f i x_min ≤ f i z) ∧
      (∀ i : Fin 2, ¬ ConvexOn ℝ Set.univ (f i)) ∧
      (IsRAPFeasible (fun _ : Fin 2 ↦ (0 : AgentVec 1)) xStar ∧
        ∀ i j : Fin 2, gradient (f i) (xStar i) = gradient (f j) (xStar j)) ∧
      (IsConsensusFeasible xStar ∧ ∑ i : Fin 2, gradient (f i) (xStar i) = 0) ∧
      (∀ x : AgentVec 1, x ≠ 0 → ‖x‖ < Real.pi → cosPlusOneCost x < cosPlusOneCost 0) ∧
      (∀ r > 0, ∃ x_rap x_cons : Fin 2 → AgentVec 1,
        IsRAPFeasible (fun _ : Fin 2 ↦ (0 : AgentVec 1)) x_rap ∧
        (∀ i : Fin 2, ‖x_rap i - xStar i‖ < r) ∧
        ∑ i : Fin 2, f i (x_rap i) < ∑ i : Fin 2, f i (xStar i) ∧
        IsConsensusFeasible x_cons ∧
        (∀ i : Fin 2, ‖x_cons i - xStar i‖ < r) ∧
        ∑ i : Fin 2, f i (x_cons i) < ∑ i : Fin 2, f i (xStar i)) := by
  intro f xStar
  have hmin : ∀ i : Fin 2, ∃ x_min : AgentVec 1, ∀ z : AgentVec 1, f i x_min ≤ f i z := by
    intro _
    refine ⟨errVec1 Real.pi, fun z ↦ ?_⟩
    simp only [f, cosPlusOneCost_apply, errVec1_apply, Real.cos_pi]
    linarith [Real.neg_one_le_cos (z 0)]
  have hnotconv : ∀ i : Fin 2, ¬ ConvexOn ℝ Set.univ (f i) := by
    intro _ hconv
    have hmid := hconv.2 (Set.mem_univ (errVec1 Real.pi)) (Set.mem_univ (errVec1 (-Real.pi)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcomb : (1 / 2 : ℝ) • errVec1 Real.pi + (1 / 2 : ℝ) • errVec1 (-Real.pi) = 0 := by
      ext k; simp
    rw [hcomb] at hmid
    simp only [f, cosPlusOneCost_apply, PiLp.zero_apply, Real.cos_zero, smul_eq_mul,
      errVec1_apply, Real.cos_pi, Real.cos_neg] at hmid
    linarith
  have hgrad0 : gradient cosPlusOneCost 0 = 0 := by
    rw [gradient_errVec1 hasDerivAt_cosPlusOne1D 0]; ext k; simp
  have hmax : ∀ x : AgentVec 1, x ≠ 0 → ‖x‖ < Real.pi →
      cosPlusOneCost x < cosPlusOneCost 0 := by
    intro x hx hlt
    have hx0 : x 0 ≠ 0 := by intro h0; apply hx; ext i; fin_cases i; exact h0
    have habs_pos : 0 < |x 0| := abs_pos.mpr hx0
    have habs_lt : |x 0| < Real.pi := by simpa [norm_errVec1] using hlt
    have hcos_eq : Real.cos (x 0) = Real.cos |x 0| := by
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · rw [abs_of_neg hneg, Real.cos_neg]
      · rw [abs_of_pos hpos]
    have hcos_lt : Real.cos |x 0| < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨habs_pos.le, habs_lt.le⟩ habs_pos
    simp only [cosPlusOneCost_apply, PiLp.zero_apply, hcos_eq, Real.cos_zero] at hcos_lt ⊢
    linarith
  refine ⟨connectedLaplacianData_P2, cosPlusOneCost_isMSmooth, hmin, hnotconv,
    ⟨by rw [isRAPFeasible_iff], fun _ _ ↦ rfl⟩,
    ⟨by rw [isConsensusFeasible_iff]; intro _ _; rfl, by simp [f, xStar, hgrad0]⟩,
    hmax, fun r hr ↦ ?_⟩
  set δ := min (r / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos Real.pi_pos)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hδ_lt_pi : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
  have hne_pos : errVec1 δ ≠ (0 : AgentVec 1) := by
    intro heq; have h0 := congrFun (congrArg WithLp.ofLp heq) 0; simp at h0; linarith
  have hne_neg : errVec1 (-δ) ≠ (0 : AgentVec 1) := by
    intro heq; have h0 := congrFun (congrArg WithLp.ofLp heq) 0; simp at h0; linarith
  have hnorm_pos : ‖errVec1 δ‖ < Real.pi := by
    simpa [norm_errVec1, errVec1_apply, abs_of_pos hδ_pos] using hδ_lt_pi
  have hnorm_neg : ‖errVec1 (-δ)‖ < Real.pi := by
    simpa [norm_errVec1, errVec1_apply, abs_neg, abs_of_pos hδ_pos] using hδ_lt_pi
  refine ⟨![errVec1 δ, errVec1 (-δ)], ![errVec1 δ, errVec1 δ], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isRAPFeasible_iff]; ext k; simp [Fin.sum_univ_two]
  · intro i; fin_cases i <;>
      simp [xStar, norm_errVec1, abs_of_pos hδ_pos, hδ_lt_r]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, f, xStar]
    linarith [hmax (errVec1 δ) hne_pos hnorm_pos, hmax (errVec1 (-δ)) hne_neg hnorm_neg]
  · rw [isConsensusFeasible_iff]; intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;>
      simp [xStar, norm_errVec1, abs_of_pos hδ_pos, hδ_lt_r]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, f, xStar]
    linarith [hmax (errVec1 δ) hne_pos hnorm_pos]

/-! ### Case-1 Repair-Necessity Counterexamples (`HasLocallyLipschitzGrad`, `hgrad_sub`,
  constant `A`) -/

/-- Weighted graph Laplacian for the connected 2-agent path graph `P₂` (`0 - 1`), with weight
`1` on off-diagonal pairs and `0` on the diagonal (`errataP2Laplacian.matrix = laplacianP2`). -/
def errataP2Laplacian : WeightedGraphLaplacian (Fin 2) where
  weight i j := if i = j then 0 else 1
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  weight_diag i := by simp

private lemma errataP2Laplacian_connected : ConnectedLaplacianData errataP2Laplacian.matrix := by
  have hm : errataP2Laplacian.matrix = laplacianP2 := by
    ext i j; rw [WeightedGraphLaplacian.matrix_apply, laplacianP2_apply]
    fin_cases i <;> fin_cases j <;> simp [errataP2Laplacian]
  rw [hm]; exact connectedLaplacianData_P2

private lemma errataP2Laplacian_apply (v : Fin 2 → AgentVec 1) :
    graphLapApply errataP2Laplacian v 0 = v 0 - v 1 ∧
      graphLapApply errataP2Laplacian v 1 = v 1 - v 0 := by
  constructor <;> simp [Fin.sum_univ_two, errataP2Laplacian]

private lemma errataP2Laplacian_apply_const (c : AgentVec 1) (i : Fin 2) :
    graphLapApply errataP2Laplacian (fun _ ↦ c) i = 0 := by simp

private lemma errVec1_zero : errVec1 0 = (0 : AgentVec 1) := by ext i; simp

private lemma smul_errVec1_one (t : ℝ) : t • errVec1 1 = errVec1 t := by ext i; simp

private lemma hasDerivAt_ite_le {fL fR fL' fR' : ℝ → ℝ} {a : ℝ}
    (hdL : ∀ t, HasDerivAt fL (fL' t) t) (hdR : ∀ t, HasDerivAt fR (fR' t) t)
    (hglue : fL a = fR a) (hglue' : fL' a = fR' a) (x : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ a then fL s else fR s) (if x ≤ a then fL' x else fR' x) x := by
  let g : ℝ → ℝ := fun s ↦ if s ≤ a then fL s else fR s
  have hgL : ∀ s ∈ Set.Iic a, g s = fL s := fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hgR : ∀ s ∈ Set.Ici a, g s = fR s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hgt
    · simp only [g, le_rfl, ↓reduceIte, hglue]
    · simp only [g, not_le.mpr hgt, ↓reduceIte]
  rcases lt_trichotomy x a with hx | hxa | hx
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    exact (hdL x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun s hs ↦ hgL s (le_of_lt hs))
  · rw [hxa, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hRw : HasDerivWithinAt g (fL' a) (Set.Ici a) a := by
      rw [hglue']; exact (hdR a).hasDerivWithinAt.congr hgR (hgR a le_rfl)
    exact ((hdL a).hasDerivWithinAt.congr hgL (hgL a le_rfl) |>.union hRw).hasDerivAt
      (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]
    exact (hdR x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun s hs ↦ hgR s (le_of_lt hs))

/-! #### 1. Non-uniqueness under `IsGenSmooth` without `HasLocallyLipschitzGrad` -/

private noncomputable def nonuniqueDeriv1D (s : ℝ) : ℝ :=
  if s ≤ -1 then s + 2 else if s ≤ 0 then Real.sqrt (-s)
  else if s ≤ 1 then -Real.sqrt s else s - 2

private lemma continuous_nonuniqueDeriv1D : Continuous nonuniqueDeriv1D := by
  unfold nonuniqueDeriv1D
  refine Continuous.if_le (continuous_id.add continuous_const) ?_
    continuous_id continuous_const fun x hx ↦ ?_
  · refine Continuous.if_le (Real.continuous_sqrt.comp continuous_neg) ?_
      continuous_id continuous_const fun y hy ↦ ?_
    · exact Continuous.if_le Real.continuous_sqrt.neg (continuous_id.sub continuous_const)
        continuous_id continuous_const fun z hz ↦ by rw [hz]; norm_num
    · rw [hy]; norm_num
  · rw [hx]; norm_num

private lemma nonuniqueDeriv1D_abs_sub_le (t s : ℝ) :
    |nonuniqueDeriv1D t - nonuniqueDeriv1D s| ≤ 1 * |t - s| + 4 := by
  have hsq : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → Real.sqrt r ≤ 1 :=
    fun r _ hr ↦ Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hb : ∀ u : ℝ, |nonuniqueDeriv1D u - u| ≤ 2 := fun u ↦ by
    unfold nonuniqueDeriv1D; split_ifs with h1 h2 h3
    · norm_num
    · have h0 := Real.sqrt_nonneg (-u); have h1' := hsq (-u) (by linarith) (by linarith)
      rw [abs_le]; constructor <;> linarith
    · have h0 := Real.sqrt_nonneg u; have h1' := hsq u (by linarith) h3
      rw [abs_le]; constructor <;> linarith
    · norm_num
  have ht := abs_le.mp (hb t); have hs := abs_le.mp (hb s)
  rw [abs_le]; constructor <;> linarith [le_abs_self (t - s), neg_le_abs (t - s)]

private lemma nonuniqueDeriv1D_neg (s : ℝ) : nonuniqueDeriv1D (-s) = -nonuniqueDeriv1D s := by
  rcases lt_trichotomy s (-1) with hm1 | rfl | hm1
  · simp [nonuniqueDeriv1D, hm1.le, show ¬ -s ≤ 1 by linarith,
      show ¬ -s ≤ 0 by linarith, show ¬ -s ≤ -1 by linarith]; ring
  · norm_num [nonuniqueDeriv1D]
  · rcases lt_trichotomy s 0 with h0 | rfl | h0
    · simp [nonuniqueDeriv1D, not_le.mpr hm1, h0.le,
        show ¬ -s ≤ -1 by linarith, show ¬ -s ≤ 0 by linarith, show -s ≤ 1 by linarith]
    · norm_num [nonuniqueDeriv1D]
    · rcases lt_trichotomy s 1 with h1 | rfl | h1
      · simp [nonuniqueDeriv1D, show ¬ s ≤ -1 by linarith, show ¬ s ≤ 0 by linarith,
          h1.le, show ¬ -s ≤ -1 by linarith, show -s ≤ 0 by linarith]
      · norm_num [nonuniqueDeriv1D]
      · simp [nonuniqueDeriv1D, show ¬ s ≤ -1 by linarith, show ¬ s ≤ 0 by linarith,
          not_le.mpr h1, show -s ≤ -1 by linarith]; ring

private lemma nonunique_x2_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if s ≤ 2 then s ^ 2 / 4 else 2 - Real.exp (-(s - 2)))
      (if t ≤ 2 then t / 2 else Real.exp (-(t - 2))) t := by
  refine hasDerivAt_ite_le (a := 2) (fL := fun s ↦ s ^ 2 / 4)
    (fR := fun s ↦ 2 - Real.exp (-(s - 2))) (fL' := fun r ↦ r / 2)
    (fR' := fun r ↦ Real.exp (-(r - 2)))
    (fun r ↦ by convert (hasDerivAt_pow 2 r).div_const 4 using 1; ring) (fun r ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(s - 2)) (-1) r := by
        convert ((hasDerivAt_id r).sub_const 2).neg using 1; ext s; simp
      convert (hasDerivAt_const r 2).sub hlin.exp using 1; ring) (by norm_num) (by norm_num) t

private lemma nonunique_x2_ode_rhs {t : ℝ} (ht : 0 ≤ t) :
    (if t ≤ 2 then t / 2 else Real.exp (-(t - 2))) =
      -nonuniqueDeriv1D (if t ≤ 2 then t ^ 2 / 4 else 2 - Real.exp (-(t - 2))) := by
  by_cases ht2 : t ≤ 2
  · simp only [ht2, ↓reduceIte]; unfold nonuniqueDeriv1D; split_ifs with h1 h2 h3
    · nlinarith
    · rw [show t = 0 by nlinarith]; norm_num
    · rw [show t ^ 2 / 4 = (t / 2) ^ 2 by ring, Real.sqrt_sq (by linarith), neg_neg]
    · nlinarith
  · simp only [ht2, ↓reduceIte]
    have hexp_lt : Real.exp (-(t - 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    unfold nonuniqueDeriv1D; split_ifs with h1 h2 h3 <;> linarith

/-- Counterexample showing `HasLocallyLipschitzGrad` is necessary in generalized-smooth MAS IVP
well-posedness and convergence (`Defs.lean`, `MASTrajectories.lean`): on `errataP2Laplacian` with
`(1, 4)`-generalized-smooth 1D costs `g(x₀) = ∫₀^{x₀} g'(u) du`, `(0, 0)` is an equilibrium and
`∑ i, ∇f_i(z_i) = 0` on `{∑ i, z_i = 0}`, yet `(0, 0)` and `(x₂, 0)` solve the `(0, 0)` IVP. -/
theorem erratum_genSmooth_ivp_nonunique :
    let g' : ℝ → ℝ := fun s ↦ if s ≤ -1 then s + 2 else if s ≤ 0 then Real.sqrt (-s)
      else if s ≤ 1 then -Real.sqrt s else s - 2
    let g : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g' u
    let f : Fin 2 → AgentVec 1 → ℝ := fun _ x ↦ g (x 0)
    let x₁ : ℝ → Fin 2 → AgentVec 1 := fun _ _ ↦ 0
    let w₁ : ℝ → Fin 2 → AgentVec 1 := fun _ _ ↦ 0
    let x₂ : ℝ → Fin 2 → AgentVec 1 := fun t _ ↦
      errVec1 (if t ≤ 2 then t ^ 2 / 4 else 2 - Real.exp (-(t - 2)))
    let w₂ : ℝ → Fin 2 → AgentVec 1 := fun _ _ ↦ 0
    ConnectedLaplacianData errataP2Laplacian.matrix ∧
      (∀ i : Fin 2, IsGenSmooth 1 4 (f i)) ∧
      (∀ i : Fin 2, ¬ HasLocallyLipschitzGrad (f i)) ∧
      IsConsensusMASEquilibrium errataP2Laplacian f 1 1 0 0 ∧
      (∀ z : Fin 2 → AgentVec 1, ∑ i, (z i - 0) = 0 → ∑ i, gradient (f i) (z i) = 0) ∧
      (x₁ 0 = 0 ∧ w₁ 0 = 0) ∧ (x₂ 0 = 0 ∧ w₂ 0 = 0) ∧
      IsConsensusMASTrajectory errataP2Laplacian f (fun _ ↦ 1) 1 x₁ w₁ ∧
      IsConsensusMASTrajectory errataP2Laplacian f (fun _ ↦ 1) 1 x₂ w₂ ∧
      x₂ 1 ≠ x₁ 1 ∧ ∑ i : Fin 2, (x₂ 1 i - 0) ≠ 0 := by
  intro g' g f x₁ w₁ x₂ w₂
  have hf_deriv : ∀ (i : Fin 2) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ f i (errVec1 s)) (nonuniqueDeriv1D t) t := fun _ t ↦ by
    change HasDerivAt (fun s : ℝ ↦ g (errVec1 s 0)) (nonuniqueDeriv1D t) t
    rw [show (fun s : ℝ ↦ g (errVec1 s 0)) = fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, nonuniqueDeriv1D u from
      funext fun s ↦ by simp only [g, g', errVec1_apply]; rfl]
    exact intervalIntegral.integral_hasDerivAt_right
      (continuous_nonuniqueDeriv1D.intervalIntegrable 0 t)
      (continuous_nonuniqueDeriv1D.stronglyMeasurableAtFilter _ _)
      continuous_nonuniqueDeriv1D.continuousAt
  have hgrad : ∀ (i : Fin 2) (x : AgentVec 1), gradient (f i) x =
      errVec1 (nonuniqueDeriv1D (x 0)) := fun i x ↦ gradient_errVec1 (hf_deriv i) x
  have hgrad0 : ∀ i : Fin 2, gradient (f i) 0 = 0 := fun i ↦ by
    rw [hgrad i 0, show nonuniqueDeriv1D ((0 : AgentVec 1) 0) = 0 by simp [nonuniqueDeriv1D],
      errVec1_zero]
  have hgen : ∀ i : Fin 2, IsGenSmooth 1 4 (f i) := fun i ↦ by
    rw [isGenSmooth_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun z₁ z₂ ↦ ?_,
      differentiable_errVec1 (hf_deriv i), ?_⟩
    · rw [hgrad i z₁, hgrad i z₂, norm_errVec1_sub, norm_errVec1_sub]
      exact nonuniqueDeriv1D_abs_sub_le (z₁ 0) (z₂ 0)
    · rw [show gradient (f i) = fun z ↦ errVec1 (nonuniqueDeriv1D (proj0CLM z)) from
        funext fun z ↦ hgrad i z]
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id)).comp
        (continuous_nonuniqueDeriv1D.comp proj0CLM.continuous)
  have hnotloc : ∀ i : Fin 2, ¬ HasLocallyLipschitzGrad (f i) := fun i hloc ↦ by
    obtain ⟨K, hK⟩ := (hasLocallyLipschitzGrad_iff.mp hloc).2 1 (by norm_num)
    let K' : ℝ := max K 1; let δ : ℝ := 1 / (4 * K' ^ 2)
    have hK' : 1 ≤ K' := le_max_right K 1; have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 := by dsimp [δ]; rw [div_le_one (by positivity)]; nlinarith
    have hlip := hK (errVec1 δ) 0
      (by rw [norm_errVec1, errVec1_apply, abs_of_pos hδ_pos]; exact hδ_le) (by simp)
    rw [hgrad i (errVec1 δ), hgrad0 i, sub_zero, sub_zero, norm_errVec1, norm_errVec1,
      errVec1_apply, errVec1_apply] at hlip
    have hgδ : nonuniqueDeriv1D δ = -Real.sqrt δ := by
      unfold nonuniqueDeriv1D; rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
        ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ absurd hδ_le h)]
    rw [hgδ, abs_neg, abs_of_nonneg (Real.sqrt_nonneg δ), abs_of_pos hδ_pos,
      show Real.sqrt δ = 1 / (2 * K') by
        rw [show δ = (1 / (2 * K')) ^ 2 by dsimp [δ]; ring, Real.sqrt_sq (by positivity)]] at hlip
    linarith [mul_le_mul_of_nonneg_right (le_max_left K 1) hδ_pos.le,
      show K' * δ = 1 / (4 * K') by dsimp [δ]; field_simp [(by linarith : K' ≠ 0)],
      (one_div_lt_one_div (by positivity) (by positivity)).mpr (by linarith : 2 * K' < 4 * K')]
  have htang : ∀ z : Fin 2 → AgentVec 1, ∑ i, (z i - 0) = 0 → ∑ i, gradient (f i) (z i) = 0 := by
    intro z hz; have hz0 := congrFun (congrArg WithLp.ofLp hz) 0
    simp only [Fin.sum_univ_two, sub_zero, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_zero, Pi.zero_apply] at hz0
    have hz1 : z 1 0 = -(z 0 0) := by linarith
    ext k; fin_cases k
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, Pi.add_apply, hgrad 0 (z 0), hgrad 1 (z 1),
      errVec1_apply, hz1, nonuniqueDeriv1D_neg, WithLp.ofLp_zero, Pi.zero_apply]; ring
  have hx2_traj : IsConsensusMASTrajectory errataP2Laplacian f (fun _ ↦ 1) 1 x₂ w₂ :=
    isConsensusMASTrajectory_iff.mpr fun t ht i ↦ by
      rw [errataP2Laplacian_apply_const _ i, errataP2Laplacian_apply_const (0 : AgentVec 1) i,
        hgrad i (x₂ t i)]
      have hstep : (1 : ℝ) • (-((1 : ℝ) / 1) • errVec1 (nonuniqueDeriv1D (x₂ t i 0)) - 0 - 0) =
          errVec1 (-nonuniqueDeriv1D (x₂ t i 0)) := by ext k; simp [errVec1_apply]
      have hrhs : (1 : ℝ) • (-((1 : ℝ) / 1) • errVec1 (nonuniqueDeriv1D (x₂ t i 0)) - 0 - 0) =
          errVec1 (if t ≤ 2 then t / 2 else Real.exp (-(t - 2))) := by
        rw [hstep, show x₂ t i 0 = if t ≤ 2 then t ^ 2 / 4 else 2 - Real.exp (-(t - 2)) by
          simp [x₂, errVec1_apply], ← nonunique_x2_ode_rhs ht]
      rw [hrhs]
      have hderiv_vec := (nonunique_x2_hasDerivAt t).smul_const (errVec1 1)
      rw [smul_errVec1_one] at hderiv_vec
      refine ⟨hderiv_vec.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [smul_errVec1_one]),
        by simpa [w₂] using hasDerivAt_const t (0 : AgentVec 1)⟩
  refine ⟨errataP2Laplacian_connected, hgen, hnotloc,
    isConsensusMASEquilibrium_iff.mpr fun i ↦ by simp [hgrad0 i], htang, ⟨rfl, rfl⟩,
    ⟨by ext i k; simp [x₂, errVec1_apply], rfl⟩,
    isConsensusMASTrajectory_iff.mpr (fun t _ i ↦ by
      simpa [x₁, w₁, hgrad0 i] using
        And.intro (hasDerivAt_const t (0 : AgentVec 1)) (hasDerivAt_const t (0 : AgentVec 1))),
    hx2_traj, fun h ↦ by
      have h0 := congrArg (fun u : Fin 2 → AgentVec 1 ↦ (u 0).ofLp 0) h
      simp [x₂, x₁, show (1 : ℝ) ≤ 2 by norm_num, errVec1_apply] at h0,
    fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      simp [x₂, show (1 : ℝ) ≤ 2 by norm_num, errVec1_apply] at h0⟩

/-! #### 2. Non-invariance of the zero-mean subspace without `hgrad_sub` -/

private noncomputable def hingeQuad1D (s : ℝ) : ℝ := if s ≤ 0 then 0 else (1 / 2) * s ^ 2

private lemma hasDerivAt_hingeQuad1D (t : ℝ) : HasDerivAt hingeQuad1D (max t 0) t := by
  have h := hasDerivAt_ite_le (a := 0) (fL := fun _ ↦ (0 : ℝ)) (fR := fun s ↦ (1 / 2) * s ^ 2)
    (fL' := fun _ ↦ 0) (fR' := fun r ↦ r) (fun r ↦ hasDerivAt_const r 0)
    (fun r ↦ by convert (hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ) using 1; ring)
    (by norm_num) (by norm_num) t
  rwa [show (if t ≤ 0 then (0 : ℝ) else t) = max t 0 by
    split_ifs with ht <;>
      [exact (max_eq_right ht).symm; exact (max_eq_left (le_of_not_ge ht)).symm]] at h

private lemma hingeQuad_convexOn : ConvexOn ℝ Set.univ (fun x : AgentVec 1 ↦ hingeQuad1D (x 0)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have heq : ∀ s : ℝ, hingeQuad1D s = (1 / 2) * (max s 0) ^ 2 := fun s ↦ by
      unfold hingeQuad1D; split_ifs with hs
      · simp [max_eq_right hs]
      · rw [max_eq_left (le_of_not_ge hs)]
    simp only [smul_eq_mul, heq, PiLp.add_apply, PiLp.smul_apply]
    have hm_le : max (a * x 0 + b * y 0) 0 ≤ a * max (x 0) 0 + b * max (y 0) 0 :=
      max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    have hsq1 := pow_le_pow_left₀ (le_max_right _ _) hm_le 2
    have hdiff : (a + b) * (a * (max (x 0) 0) ^ 2 + b * (max (y 0) 0) ^ 2) -
        (a * max (x 0) 0 + b * max (y 0) 0) ^ 2 = a * b * (max (x 0) 0 - max (y 0) 0) ^ 2 := by
      ring
    rw [hab, one_mul] at hdiff
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max (x 0) 0 - max (y 0) 0))]⟩

/-- Counterexample showing `hgrad_sub` (`∑ i, (z i - xStar i) = 0 → ∑ i, ∇f_i(z_i) = 0`) is
necessary for zero-mean invariance and convergence in MAS (4.11) (`ConsensusDynamics.lean`,
`ConsensusTBGConvergence.lean`): for `f₀(x) = (1/2) max(x, 0)²`, `f₁(x) = 0`, `x* = (0, 0)` is
KKT optimal, yet `x0 = (1, -1)` yields `φ(t) = (x₀(t) + x₁(t))₀ ≤ φ(t₁) < 0` for `t ≥ t₁ > 0`. -/
theorem erratum_consensus_zeroMean_not_invariant :
    let f : Fin 2 → AgentVec 1 → ℝ := fun i x ↦
      if i = 0 then (if x 0 ≤ 0 then 0 else (1 / 2) * (x 0) ^ 2) else 0
    let xStar : Fin 2 → AgentVec 1 := fun _ ↦ 0
    let x0 : Fin 2 → AgentVec 1 := ![errVec1 1, errVec1 (-1)]
    ConnectedLaplacianData errataP2Laplacian.matrix ∧
      (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧ (∀ i : Fin 2, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin 2, ∀ z : AgentVec 1, 0 ≤ f i z) ∧
      IsConsensusKKT f xStar ∧ IsConsensusOptimal f xStar ∧
      IsConsensusMASEquilibrium errataP2Laplacian f 1 1 xStar 0 ∧
      ∑ i : Fin 2, (x0 i - xStar i) = 0 ∧
      ∀ x w : ℝ → Fin 2 → AgentVec 1, x 0 = x0 →
        IsConsensusMASTrajectory errataP2Laplacian f (fun _ ↦ 1) 1 x w →
        (∃ t : ℝ, 0 < t ∧ ∑ i : Fin 2, (x t i - xStar i) ≠ 0) ∧
          ¬ Tendsto x atTop (𝓝 xStar) := by
  intro f xStar x0
  have hf0_eq : f 0 = fun x : AgentVec 1 ↦ hingeQuad1D (x 0) := rfl
  have hf0_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f 0 (errVec1 s)) (max t 0) t := fun t ↦ by
    simpa [hf0_eq, errVec1_apply] using hasDerivAt_hingeQuad1D t
  have hf1_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f 1 (errVec1 s)) 0 t :=
    fun t ↦ hasDerivAt_const t 0
  have hgrad0 : ∀ z : AgentVec 1, gradient (f 0) z = errVec1 (max (z 0) 0) :=
    gradient_errVec1 hf0_deriv
  have hgrad1 : ∀ z : AgentVec 1, gradient (f 1) z = 0 :=
    fun z ↦ by rw [gradient_errVec1 hf1_deriv z, errVec1_zero]
  have hsmooth : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun i ↦ by
    fin_cases i
    · dsimp; rw [isMSmooth_iff]
      refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, differentiable_errVec1 hf0_deriv⟩
      rw [hgrad0 z₁, hgrad0 z₂, norm_errVec1_sub, norm_errVec1_sub, errVec1_apply, errVec1_apply,
        one_mul]
      have hlip : ∀ a b : ℝ, max a 0 - max b 0 ≤ |a - b| := fun a b ↦
        sub_le_iff_le_add'.mpr (max_le (by linarith [le_max_left b 0, le_abs_self (a - b)])
          (add_nonneg (le_max_right b 0) (abs_nonneg (a - b))))
      rw [abs_le]
      exact ⟨by linarith [hlip (z₂ 0) (z₁ 0), abs_sub_comm (z₁ 0) (z₂ 0)], hlip (z₁ 0) (z₂ 0)⟩
    · dsimp; rw [isMSmooth_iff]
      refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, differentiable_errVec1 hf1_deriv⟩
      rw [hgrad1 z₁, hgrad1 z₂, sub_self, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _)
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    fin_cases i; exacts [hingeQuad_convexOn, convexOn_const 0 convex_univ]
  have hnonneg : ∀ (i : Fin 2) (z : AgentVec 1), 0 ≤ f i z := fun i z ↦ by
    fin_cases i <;> [(dsimp [f]; split_ifs <;> positivity); simp [f]]
  have hgrad_star : ∀ i : Fin 2, gradient (f i) (xStar i) = 0 := fun i ↦ by
    fin_cases i <;> simp [xStar, hgrad0, hgrad1, errVec1_zero]
  refine ⟨errataP2Laplacian_connected, hsmooth, hconv, hnonneg,
    (isConsensusKKT_iff.mpr ⟨isConsensusFeasible_iff.mpr fun _ _ ↦ rfl,
      by simp [hgrad_star], fun i ↦ (hsmooth i).differentiable (xStar i)⟩),
    (isConsensusOptimal_iff.mpr ⟨isConsensusFeasible_iff.mpr fun _ _ ↦ rfl, fun x _ ↦ by
      rw [show ∑ i : Fin 2, f i (xStar i) = 0 by simp [f, xStar]]
      exact Finset.sum_nonneg fun i _ ↦ hnonneg i (x i)⟩),
    (isConsensusMASEquilibrium_iff.mpr fun i ↦ by
      have hi := hgrad_star i; dsimp [xStar] at hi ⊢; simp [hi]),
    by ext k; fin_cases k; simp [Fin.sum_univ_two, x0, xStar, errVec1_apply], ?_⟩
  intro x w hx0 htraj
  let φ : ℝ → ℝ := fun t ↦ (x t 0 + x t 1) 0
  have hφ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (-max (x t 0 0) 0) t := fun t ht ↦ by
    have hsum := (isConsensusMASTrajectory_iff.mp htraj t ht 0).1.add
      (isConsensusMASTrajectory_iff.mp htraj t ht 1).1
    have hL := errataP2Laplacian_apply (x t); have hLw := errataP2Laplacian_apply (w t)
    have hsum' : HasDerivAt (fun s ↦ x s 0 + x s 1) (-errVec1 (max (x t 0 0) 0)) t := by
      convert hsum using 1
      rw [hgrad0, hgrad1, hL.1, hL.2, hLw.1, hLw.2]; simp only [one_smul, neg_smul]; module
    convert proj0CLM.hasFDerivAt.comp_hasDerivAt t hsum' using 1 <;>
      [rfl; simp [proj0CLM_apply, errVec1_apply]]
  have hanti : AntitoneOn φ (Set.Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact (hφ_deriv t (le_of_lt ht)).hasDerivWithinAt)
    fun t _ ↦ neg_nonpos.mpr (le_max_right _ _)
  have htend_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * φ h) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    have hφ0_deriv : HasDerivAt φ (-1) 0 := by
      simpa [show x 0 0 0 = 1 by simp [hx0, x0, errVec1_apply]] using hφ_deriv 0 le_rfl
    have hφ0 : φ 0 = 0 := by simp [φ, hx0, x0, errVec1_apply]
    simpa [hφ0, smul_eq_mul] using
      hφ0_deriv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t₁, ht₁_pos, ht₁_slope⟩ := (hmem.and
    (htend_slope.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)))).exists
  have ht₁_neg : φ t₁ < 0 := by
    by_contra h; push Not at h
    have : 0 ≤ t₁⁻¹ * φ t₁ := mul_nonneg (inv_pos.mpr ht₁_pos).le h; linarith
  refine ⟨⟨t₁, ht₁_pos, fun hsum ↦ ?_⟩, fun htend ↦ ?_⟩
  · have h0 := congrFun (congrArg WithLp.ofLp hsum) 0
    simp only [Fin.sum_univ_two, sub_zero, WithLp.ofLp_add, Pi.add_apply, xStar,
      PiLp.zero_apply] at h0; change φ t₁ = 0 at h0; linarith
  · have h0 := (continuous_apply 0).continuousAt.tendsto.comp htend
    have h1 := (continuous_apply 1).continuousAt.tendsto.comp htend
    have hφ_tend : Tendsto φ atTop (𝓝 0) := by
      simpa [φ, proj0CLM_apply, xStar] using (proj0CLM.continuous.continuousAt.tendsto.comp h0).add
        (proj0CLM.continuous.continuousAt.tendsto.comp h1)
    linarith [le_of_tendsto hφ_tend ((eventually_ge_atTop t₁).mono fun t ht ↦
      hanti ht₁_pos.le (ht₁_pos.le.trans ht) ht)]

/-! #### 3. No constant equilibrium for time-varying TBG gains when `∇f_i(x*_i) ≠ 0` -/

private lemma erratum_timeVarying_obstruction {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (W : WeightedGraphLaplacian V) (f : V → AgentVec n → ℝ) (q : V → AgentVec n)
    (A : ℝ → ℝ) (varrho : ℝ) (xStar yStar zStar uStar wStar : V → AgentVec n) (t₁ t₂ : ℝ)
    (hA1 : A t₁ ≠ 0) (hA2 : A t₂ ≠ 0) (hAne : A t₁ ≠ A t₂) (hvar : varrho ≠ 0)
    (hgrad : ∃ i : V, gradient (f i) (xStar i) ≠ 0) :
    ¬ (IsConsensusMASEquilibrium W f (A t₁) varrho xStar wStar ∧
        IsConsensusMASEquilibrium W f (A t₂) varrho xStar wStar) ∧
      ¬ (IsRAPMASEquilibrium W f q (A t₁) varrho xStar yStar zStar uStar ∧
        IsRAPMASEquilibrium W f q (A t₂) varrho xStar yStar zStar uStar) := by
  obtain ⟨i, hgi⟩ := hgrad
  have hAeq : varrho / A t₂ = varrho / A t₁ → False := fun heq ↦ by
    have h1 : (varrho / A t₁) * (A t₁ * A t₂) = varrho * A t₂ := by field_simp
    have h2 : (varrho / A t₂) * (A t₁ * A t₂) = varrho * A t₁ := by field_simp
    rw [heq] at h2; exact hAne (mul_left_cancel₀ hvar (h1.symm.trans h2)).symm
  have hcoeff : ∀ (c₁ c₂ : ℝ), (c₁ - c₂) • gradient (f i) (xStar i) = 0 → c₁ = c₂ :=
    fun _ _ h ↦ (smul_eq_zero.mp h).elim sub_eq_zero.mp (fun hg ↦ absurd hg hgi)
  refine ⟨fun ⟨h1, h2⟩ ↦ hAeq (hcoeff _ _ ?_), fun ⟨h1, h2⟩ ↦ hAeq (hcoeff _ _ ?_)⟩
  · have hsub := congrArg₂ (· - ·)
      (isConsensusMASEquilibrium_iff.mp h1 i).1 (isConsensusMASEquilibrium_iff.mp h2 i).1
    rw [sub_zero] at hsub; convert hsub using 1; rw [sub_smul]; module
  · have hsub := congrArg₂ (· - ·)
      (isRAPMASEquilibrium_iff.mp h1 i).1 (isRAPMASEquilibrium_iff.mp h2 i).1
    rw [sub_zero] at hsub; convert hsub using 1; rw [sub_smul]; module

/-- Algebraic obstruction showing no single constant auxiliary equilibrium satisfies MAS (4.11)
or (4.10) at two distinct nonzero gains `A(t₁) ≠ A(t₂)` when some `∇f_i(x*_i) ≠ 0`, plus a
concrete `errataP2Laplacian` instance for `arctanTBG0Deriv / arctanTheta` where `x* = (0, 0)` is
KKT optimal (`IsConsensusKKT`, `IsConsensusOptimal`), admits an auxiliary equilibrium `w*₀` at
`t = 0`, yet admits no single `w*` valid at both `t = 0` and `t = 1`. -/
theorem erratum_timeVarying_tbg_no_const_equilibrium :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
      (W : WeightedGraphLaplacian V) (f : V → AgentVec n → ℝ) (q : V → AgentVec n)
      (A : ℝ → ℝ) (varrho : ℝ) (xStar yStar zStar uStar wStar : V → AgentVec n) (t₁ t₂ : ℝ),
      A t₁ ≠ 0 → A t₂ ≠ 0 → A t₁ ≠ A t₂ → varrho ≠ 0 →
      (∃ i : V, gradient (f i) (xStar i) ≠ 0) →
      ¬ (IsConsensusMASEquilibrium W f (A t₁) varrho xStar wStar ∧
          IsConsensusMASEquilibrium W f (A t₂) varrho xStar wStar) ∧
        ¬ (IsRAPMASEquilibrium W f q (A t₁) varrho xStar yStar zStar uStar ∧
          IsRAPMASEquilibrium W f q (A t₂) varrho xStar yStar zStar uStar)) ∧
      (let A : ℝ → ℝ := fun t ↦ arctanTBG0Deriv t / arctanTheta t
       let f : Fin 2 → AgentVec 1 → ℝ := fun i x ↦
         if i = 0 then (1 / 2 : ℝ) * ‖x - errVec1 1‖ ^ 2
         else (1 / 2 : ℝ) * ‖x + errVec1 1‖ ^ 2
       let xStar : Fin 2 → AgentVec 1 := fun _ ↦ 0
       ConnectedLaplacianData errataP2Laplacian.matrix ∧
         IsGenTBGBoundB arctanTBGKernel arctanTBG0Deriv 1 ∧
         (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧ A 0 ≠ A 1 ∧
         IsConsensusKKT f xStar ∧ IsConsensusOptimal f xStar ∧
         (∃ wStar0, IsConsensusMASEquilibrium errataP2Laplacian f (A 0) 1 xStar wStar0) ∧
         ∀ wStar : Fin 2 → AgentVec 1,
           ¬ (IsConsensusMASEquilibrium errataP2Laplacian f (A 0) 1 xStar wStar ∧
               IsConsensusMASEquilibrium errataP2Laplacian f (A 1) 1 xStar wStar)) := by
  refine ⟨fun W f q A varrho xStar yStar zStar uStar wStar t₁ t₂ ↦
    erratum_timeVarying_obstruction W f q A varrho xStar yStar zStar uStar wStar t₁ t₂, ?_⟩
  intro A f xStar
  have hf0_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f 0 (errVec1 s)) (t - 1) t := fun t ↦ by
    rw [show (fun s : ℝ ↦ f 0 (errVec1 s)) = fun s : ℝ ↦ (1 / 2 : ℝ) * (s - 1) ^ 2 by
      ext s; simp [f, norm_errVec1_sub, errVec1_apply, sq_abs]]
    have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    convert ((hsub.pow 2).const_mul (1 / 2 : ℝ)) using 1; ring
  have hf1_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f 1 (errVec1 s)) (t + 1) t := fun t ↦ by
    rw [show (fun s : ℝ ↦ f 1 (errVec1 s)) = fun s : ℝ ↦ (1 / 2 : ℝ) * (s + 1) ^ 2 by
      ext s; simp [f, norm_errVec1, errVec1_apply, sq_abs]]
    have hadd : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    convert ((hadd.pow 2).const_mul (1 / 2 : ℝ)) using 1; ring
  have hgrad0 : ∀ x : AgentVec 1, gradient (f 0) x = errVec1 (x 0 - 1) :=
    gradient_errVec1 hf0_deriv
  have hgrad1 : ∀ x : AgentVec 1, gradient (f 1) x = errVec1 (x 0 + 1) :=
    gradient_errVec1 hf1_deriv
  have hsmooth : ∀ i : Fin 2, IsMSmooth 1 (f i) := Fin.forall_fin_two.mpr
    ⟨by
      rw [isMSmooth_iff]
      refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, differentiable_errVec1 hf0_deriv⟩
      rw [hgrad0 z₁, hgrad0 z₂, norm_errVec1_sub, norm_errVec1_sub]
      simp only [errVec1_apply, one_mul, sub_sub_sub_cancel_right]
      exact le_rfl,
    by
      rw [isMSmooth_iff]
      refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, differentiable_errVec1 hf1_deriv⟩
      rw [hgrad1 z₁, hgrad1 z₂, norm_errVec1_sub, norm_errVec1_sub]
      simp only [errVec1_apply, one_mul, add_sub_add_right_eq_sub]
      exact le_rfl⟩
  have hA_eq : ∀ t : ℝ, A t = 1 + (1 / (1 + t ^ 2)) / (Real.pi / 2 + Real.arctan t) := fun t ↦ by
    dsimp [A]; rw [arctanTBG0Deriv_def, arctanTheta_def]
    have hpi : (2 / Real.pi) * Real.exp t ≠ 0 := by positivity [Real.pi_pos]
    have harc : Real.pi / 2 + Real.arctan t ≠ 0 :=
      (by linarith [Real.neg_pi_div_two_lt_arctan t] : 0 < Real.pi / 2 + Real.arctan t).ne'
    rw [mul_div_mul_left _ _ hpi, add_div, div_self harc]
  have hA_ne : A 0 ≠ A 1 := by
    rw [hA_eq 0, hA_eq 1, Real.arctan_zero, Real.arctan_one]
    rw [show (1 / (1 + (1 : ℝ) ^ 2)) / (Real.pi / 2 + Real.pi / 4) = 2 / (3 * Real.pi) by
      field_simp; ring, show (1 / (1 + (0 : ℝ) ^ 2)) / (Real.pi / 2 + 0) = 2 / Real.pi by
      field_simp; ring]
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) Real.pi_pos
      (by linarith [Real.pi_pos] : Real.pi < 3 * Real.pi)]
  have hA0_pos : 0 < A 0 := by linarith [one_le_arctanTBG0Deriv_div 0]
  have hA1_pos : 0 < A 1 := by linarith [one_le_arctanTBG0Deriv_div 1]
  have hkkt : IsConsensusKKT f xStar := by
    rw [isConsensusKKT_iff]
    refine ⟨isConsensusFeasible_iff.mpr fun _ _ ↦ rfl, ?_,
      fun i ↦ (hsmooth i).differentiable (xStar i)⟩
    ext k; fin_cases k
    simp [Fin.sum_univ_two, xStar, hgrad0 0, hgrad1 0, errVec1_apply]
  have hopt : IsConsensusOptimal f xStar := by
    rw [isConsensusOptimal_iff]
    refine ⟨isConsensusFeasible_iff.mpr fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
    have hx01 : x 0 = x 1 := (isConsensusFeasible_iff.mp hx) 0 1
    simp only [Fin.sum_univ_two, f, xStar, ↓reduceIte, Fin.isValue, one_ne_zero, ← hx01]
    have h0 : ‖(0 : AgentVec 1) - errVec1 1‖ ^ 2 = 1 := by
      rw [norm_errVec1_sub, sq_abs]; simp [errVec1_apply]
    have h1 : ‖(0 : AgentVec 1) + errVec1 1‖ ^ 2 = 1 := by
      rw [norm_errVec1, sq_abs]; simp [errVec1_apply]
    have hx0 : ‖x 0 - errVec1 1‖ ^ 2 = (x 0 0 - 1) ^ 2 := by
      rw [norm_errVec1_sub, sq_abs]; simp [errVec1_apply]
    have hx1 : ‖x 0 + errVec1 1‖ ^ 2 = (x 0 0 + 1) ^ 2 := by
      rw [norm_errVec1, sq_abs]; simp [errVec1_apply]
    rw [h0, h1, hx0, hx1]
    nlinarith [sq_nonneg (x 0 0)]
  have hw0 : ∃ wStar0, IsConsensusMASEquilibrium errataP2Laplacian f (A 0) 1 xStar wStar0 := by
    let wStar0 : Fin 2 → AgentVec 1 := ![errVec1 (1 / (2 * A 0)), errVec1 (-(1 / (2 * A 0)))]
    refine ⟨wStar0, isConsensusMASEquilibrium_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · refine ⟨?_, by simp [xStar]⟩
      rw [errataP2Laplacian_apply_const (0 : AgentVec 1) 0, (errataP2Laplacian_apply wStar0).1]
      ext k; fin_cases k
      simp only [xStar, hgrad0 0, wStar0, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, errVec1_apply]
      field_simp [hA0_pos.ne']; ring
    · refine ⟨?_, by simp [xStar]⟩
      rw [errataP2Laplacian_apply_const (0 : AgentVec 1) 1, (errataP2Laplacian_apply wStar0).2]
      ext k; fin_cases k
      simp only [xStar, hgrad1 0, wStar0, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, errVec1_apply]
      field_simp [hA0_pos.ne']; ring
  have hgrad_ne : ∃ i : Fin 2, gradient (f i) (xStar i) ≠ 0 := ⟨0, fun h ↦ by
    have h0 := congrArg (fun v : AgentVec 1 ↦ v 0) h
    simp [hgrad0 0, xStar, errVec1_apply] at h0⟩
  refine ⟨errataP2Laplacian_connected, isGenTBGBoundB_arctanTBGKernel one_pos, hsmooth, hA_ne,
    hkkt, hopt, hw0,
    fun wStar ↦ (erratum_timeVarying_obstruction errataP2Laplacian f 0 A 1 xStar 0 0 0 wStar 0 1
      hA0_pos.ne' hA1_pos.ne' hA_ne one_ne_zero hgrad_ne).1⟩

/-! #### 4. Divergence under the literal `-` sign in `ẇ` (`pre9.4.tex:554`) -/

private lemma hasDerivAt_errVec1_exp_mul (c r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ errVec1 (c * Real.exp (r * s)))
      (errVec1 (c * r * Real.exp (r * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ r * s) r t := by
    simpa using (hasDerivAt_id t).const_mul r
  have hexp : HasDerivAt (fun s : ℝ ↦ c * Real.exp (r * s)) (c * r * Real.exp (r * t)) t := by
    rw [show c * r * Real.exp (r * t) = c * (Real.exp (r * t) * r) by ring]
    exact hlin.exp.const_mul c
  have hvec := hexp.smul_const (errVec1 1)
  rw [smul_errVec1_one] at hvec
  exact hvec.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only; rw [smul_errVec1_one])

/-- Counterexample refuting the literal `-` sign in `pre9.4.tex:554`
(`\dot{w}_i = A(t, t_p)(-\sum_{j \in N_i} a_{ij}(x_i - x_j))`): on `errataP2Laplacian` with
`f_i ≡ 0` and `A ≡ 1`, `ϱ = 1`, the explicit mode `x(t) = (e^{rt}, -e^{rt})`,
`w(t) = (-(2/r) e^{rt}, (2/r) e^{rt})` with `r = √5 - 1 > 0` solves the literal `-`-sign ODE
for all `t ∈ ℝ` and diverges exponentially (`‖x t‖ → ∞` as `t → ∞`). -/
theorem erratum_consensus_dotW_minus_sign_divergent :
    let r : ℝ := Real.sqrt 5 - 1
    let x : ℝ → Fin 2 → AgentVec 1 :=
      fun t ↦ ![errVec1 (Real.exp (r * t)), errVec1 (-Real.exp (r * t))]
    let w : ℝ → Fin 2 → AgentVec 1 :=
      fun t ↦ ![errVec1 (-(2 / r) * Real.exp (r * t)), errVec1 ((2 / r) * Real.exp (r * t))]
    let f : Fin 2 → AgentVec 1 → ℝ := fun _ _ ↦ 0
    ConnectedLaplacianData errataP2Laplacian.matrix ∧
      (∀ i : Fin 2, IsMSmooth 1 (f i)) ∧ (∀ i : Fin 2, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin 2, ∀ z : AgentVec 1, 0 ≤ f i z) ∧
      (∀ t : ℝ, ∀ i : Fin 2,
        HasDerivAt (fun s ↦ x s i)
          ((1 : ℝ) • (-(1 / 1 : ℝ) • gradient (f i) (x t i) -
            graphLapApply errataP2Laplacian (x t) i -
            graphLapApply errataP2Laplacian (w t) i)) t ∧
        HasDerivAt (fun s ↦ w s i)
          ((1 : ℝ) • (-graphLapApply errataP2Laplacian (x t) i)) t) ∧
      Tendsto (fun t ↦ ‖x t‖) atTop atTop := by
  intro r x w f
  have hr_pos : 0 < r := by
    have hsqrt : (1 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp [r]; linarith
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 + 2 * r = 4 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [r]; linear_combination h5
  have hr_alg : 4 / r - 2 = r := by
    rw [sub_eq_iff_eq_add, div_eq_iff hr_ne]; linarith [hr_sq]
  have hf_deriv : ∀ (i : Fin 2) (t : ℝ), HasDerivAt (fun s : ℝ ↦ f i (errVec1 s)) 0 t :=
    fun _ t ↦ hasDerivAt_const t 0
  have hgrad : ∀ (i : Fin 2) (z : AgentVec 1), gradient (f i) z = 0 :=
    fun i z ↦ by rw [gradient_errVec1 (hf_deriv i) z, errVec1_zero]
  have hsmooth : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun i ↦ by
    rw [isMSmooth_iff]
    refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, differentiable_errVec1 (hf_deriv i)⟩
    rw [hgrad i z₁, hgrad i z₂, sub_self, norm_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  refine ⟨errataP2Laplacian_connected, hsmooth, fun _ ↦ convexOn_const 0 convex_univ,
    fun _ _ ↦ le_rfl, fun t ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
  · have hLx := (errataP2Laplacian_apply (x t)).1
    have hLw := (errataP2Laplacian_apply (w t)).1
    refine ⟨?_, ?_⟩
    · have hfn : (fun s ↦ x s 0) = fun s ↦ errVec1 (1 * Real.exp (r * s)) := by
        ext s; simp only [x, Matrix.cons_val_zero, one_mul]
      have hrhs : (1 : ℝ) • (-(1 / 1 : ℝ) • gradient (f 0) (x t 0) -
          graphLapApply errataP2Laplacian (x t) 0 -
          graphLapApply errataP2Laplacian (w t) 0) = errVec1 (1 * r * Real.exp (r * t)) := by
        rw [hgrad 0, hLx, hLw]
        ext k; fin_cases k
        simp only [x, w, one_smul, smul_zero, zero_sub, Matrix.cons_val_zero,
          Matrix.cons_val_one, PiLp.sub_apply, PiLp.neg_apply, errVec1_apply]
        calc -(Real.exp (r * t) - -Real.exp (r * t)) -
              (-(2 / r) * Real.exp (r * t) - (2 / r) * Real.exp (r * t))
            = (4 / r - 2) * Real.exp (r * t) := by ring
          _ = 1 * r * Real.exp (r * t) := by rw [hr_alg, one_mul]
      rw [hfn, hrhs]
      exact hasDerivAt_errVec1_exp_mul 1 r t
    · have hfn : (fun s ↦ w s 0) = fun s ↦ errVec1 (-(2 / r) * Real.exp (r * s)) := by
        ext s; simp only [w, Matrix.cons_val_zero]
      have hrhs : (1 : ℝ) • (-graphLapApply errataP2Laplacian (x t) 0) =
          errVec1 (-(2 / r) * r * Real.exp (r * t)) := by
        rw [hLx]
        ext k; fin_cases k
        simp only [x, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply,
          PiLp.sub_apply, errVec1_apply]
        field_simp [hr_ne]; ring
      rw [hfn, hrhs]
      exact hasDerivAt_errVec1_exp_mul (-(2 / r)) r t
  · have hLx := (errataP2Laplacian_apply (x t)).2
    have hLw := (errataP2Laplacian_apply (w t)).2
    refine ⟨?_, ?_⟩
    · have hfn : (fun s ↦ x s 1) = fun s ↦ errVec1 (-1 * Real.exp (r * s)) := by
        ext s; simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, neg_mul, one_mul]
      have hrhs : (1 : ℝ) • (-(1 / 1 : ℝ) • gradient (f 1) (x t 1) -
          graphLapApply errataP2Laplacian (x t) 1 -
          graphLapApply errataP2Laplacian (w t) 1) = errVec1 (-1 * r * Real.exp (r * t)) := by
        rw [hgrad 1, hLx, hLw]
        ext k; fin_cases k
        simp only [x, w, one_smul, smul_zero, zero_sub, Matrix.cons_val_zero,
          Matrix.cons_val_one, PiLp.sub_apply, PiLp.neg_apply, errVec1_apply]
        calc -(-Real.exp (r * t) - Real.exp (r * t)) -
              ((2 / r) * Real.exp (r * t) - -(2 / r) * Real.exp (r * t))
            = -(4 / r - 2) * Real.exp (r * t) := by ring
          _ = -1 * r * Real.exp (r * t) := by rw [hr_alg]; ring
      rw [hfn, hrhs]
      exact hasDerivAt_errVec1_exp_mul (-1) r t
    · have hfn : (fun s ↦ w s 1) = fun s ↦ errVec1 ((2 / r) * Real.exp (r * s)) := by
        ext s; simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hrhs : (1 : ℝ) • (-graphLapApply errataP2Laplacian (x t) 1) =
          errVec1 (2 / r * r * Real.exp (r * t)) := by
        rw [hLx]
        ext k; fin_cases k
        simp only [x, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply,
          PiLp.sub_apply, errVec1_apply]
        field_simp [hr_ne]; ring
      rw [hfn, hrhs]
      exact hasDerivAt_errVec1_exp_mul (2 / r) r t
  · have hle : ∀ t : ℝ, Real.exp (r * t) ≤ ‖x t‖ := fun t ↦ by
      calc Real.exp (r * t) = ‖x t 0‖ := by
            simp only [x, Matrix.cons_val_zero, norm_errVec1, errVec1_apply,
              abs_of_pos (Real.exp_pos (r * t))]
        _ ≤ ‖x t‖ := norm_le_pi_norm (x t) 0
    exact tendsto_atTop_mono hle (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr_pos))

end Papers.arxiv_2409_03188
