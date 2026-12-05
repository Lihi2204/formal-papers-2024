module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Lan, Tianjiao Li,
   "Auto-conditioned primal-dual hybrid gradient method and alternating direction method of
   multipliers", arXiv:2410.01979v1, https://arxiv.org/abs/2410.01979. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_01979.ADMM
public import Papers.arxiv_2410_01979.ADMMAdaptive
public import Papers.arxiv_2410_01979.AcceleratedADMM
public import Papers.arxiv_2410_01979.AcceleratedPDHG
public import Papers.arxiv_2410_01979.AveragingAndStepsize
public import Papers.arxiv_2410_01979.Basic
public import Papers.arxiv_2410_01979.PDHG
public import Papers.arxiv_2410_01979.PDHGLinearConstrained

import Papers.arxiv_2410_01979.AcceleratedPDHGAdaptive
import Papers.arxiv_2410_01979.Proximal

/-!
# Source Discrepancy Counterexamples (`arXiv:2410.01979v1`)

Formalization under standard Lean axioms of compiled-source discrepancy counterexamples on genuine
real Hilbert spaces (`ℝ` and `EuclideanSpace ℝ (Fin 2)`) with nonzero coupling operators and
valid saddle points, refuting the literal displayed inequalities for all four mathematical
statement discrepancies in Lan and Li (`arXiv:2410.01979v1`):
- `errata_unnormalized_dualTilde_counterexample`: missing factor `\mu_d` in the denominator of
  `\widetilde y_k`, refuting the literal Jensen step
  `\label{use_tilde_y_k}` and downstream displays `\label{eq:proposition_1}`, and
  `\label{eq:corollary_2_acce}`.
- `errata_unshifted_step_sum_counterexample`: unshifted stepsize weight `\sum_{t=1}^k \eta_t`
  vs. shifted weight `\sum_{t=1}^k \eta_{t+1}` in `\label{eq:proposition_1}`,
  and `\label{theorem_admm_acce}`.
- `errata_negative_bracket_adaptive_counterexample`: unguarded bracketed numerator in the
  adaptive corollaries `\label{eq:corollary_2}`, and
  `\label{constraint_violation_admm_acce}` (including negative constraint-violation radicands).
- `errata_unbounded_perturb_counterexample`: unbounded-domain primal perturbation
  `\delta_{x,k}` in `\label{Q_unbounded_feasible_region}` (and the parallel AC-APDHG remark),
  refuting both the literal formula and its sign-and-`1/\beta` adjusted upper-bound variant,
  while confirming that the repaired perturbation `acPdhgPerturbX` holds uniformly.

(The 2D intended-domain joint-satisfiability witnesses live in `NonVacuity.lean` and
`AcceleratedADMM.lean`.)
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_01979

/-! ### 1. Shared Hilbert-Space Operators and Helpers -/

section Helpers

/-- Second-coordinate continuous linear functional `(x₀, x₁) ↦ x₁` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fin2Coord1CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Defining application formula for `fin2Coord1CLM`. -/
@[simp]
theorem fin2Coord1CLM_apply (x : EuclideanSpace ℝ (Fin 2)) : fin2Coord1CLM x = x 1 := rfl

/-- Diagonal scaling operator `(x₀, x₁) ↦ (x₀, c * x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fin2DiagScaleCLM (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[x 0, c * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- Defining application formula for `fin2DiagScaleCLM`. -/
@[simp]
theorem fin2DiagScaleCLM_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fin2DiagScaleCLM c x = !₂[x 0, c * x 1] := rfl

private lemma one_sixth_le_beta_cap : (1 / 6 : ℝ) ≤ 1 - Real.sqrt 6 / 3 := by
  have hsq : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma id_real_ne_zero : ContinuousLinearMap.id ℝ ℝ ≠ 0 := by
  intro h; have h1 : ContinuousLinearMap.id ℝ ℝ 1 = 0 := by rw [h]; rfl
  norm_num at h1

private lemma adjoint_id_real :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ :=
  ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl

private lemma localOpNormEst_id_real {a b : ℝ} (hab : a ≠ b) :
    localOpNormEst (ContinuousLinearMap.id ℝ ℝ) a b = 1 := by
  rw [localOpNormEst_def, adjoint_id_real, ContinuousLinearMap.id_apply]
  exact div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hab)))

private lemma localSmoothEst_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (c : E) (xTilde : ℕ → E) (t : ℕ) :
    localSmoothEst f (fun _ ↦ c) xTilde t = 0 := by
  rw [localSmoothEst_def]; rcases t with _ | _ | n <;> simp

private lemma fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma fin2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma fin2Coord1CLM_ne_zero : fin2Coord1CLM ≠ 0 := by
  intro h; have h1 : fin2Coord1CLM !₂[0, 1] = 0 := by rw [h]; rfl
  simp at h1

private lemma fin2DiagScaleCLM_adjoint (c : ℝ) :
    ContinuousLinearMap.adjoint (fin2DiagScaleCLM c) = fin2DiagScaleCLM c :=
  ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, fin2_inner, fin2_inner]; simp; ring

private lemma fin2DiagScaleCLM_ne_zero (c : ℝ) : fin2DiagScaleCLM c ≠ 0 := by
  intro h; have h1 : fin2DiagScaleCLM c !₂[1, 0] 0 = 0 := by rw [h]; rfl
  simp at h1

private lemma localOpNormEst_diagScale_axis0 (c : ℝ) {a b : ℝ} (hab : a ≠ b) :
    localOpNormEst (fin2DiagScaleCLM c) !₂[a, 0] !₂[b, 0] = 1 := by
  rw [localOpNormEst_def, fin2DiagScaleCLM_adjoint]
  have hsub : (!₂[b, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[a, 0] = !₂[b - a, 0] := by
    ext i; fin_cases i <;> simp
  have hne : (!₂[b - a, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h; have h0 : (!₂[b - a, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by rw [h]; rfl
    change b - a = 0 at h0; exact hab (sub_eq_zero.1 h0).symm
  have hmap : fin2DiagScaleCLM c !₂[b - a, 0] = !₂[b - a, 0] := by ext i; fin_cases i <;> simp
  rw [hsub, hmap, div_self (norm_ne_zero_iff.2 hne)]

private lemma eq_of_isMinOn_linear_prox {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {η : ℝ} {v c xb x xStar : E}
    (hx : x ∈ X) (hxStar : xStar ∈ X)
    (hmin : IsMinOn (fun u ↦ η * (⟪v, u⟫_ℝ + ⟪c, u⟫_ℝ) + (1 / 2) * ‖xb - u‖ ^ 2) X x)
    (hproj : ∀ u ∈ X, 0 ≤ ⟪xStar - (xb - η • (v + c)), u - xStar⟫_ℝ) :
    x = xStar := by
  have hle : η * (⟪v, x⟫_ℝ + ⟪c, x⟫_ℝ) + (1 / 2) * ‖xb - x‖ ^ 2 ≤
      η * (⟪v, xStar⟫_ℝ + ⟪c, xStar⟫_ℝ) + (1 / 2) * ‖xb - xStar‖ ^ 2 :=
    isMinOn_iff.1 hmin xStar hxStar
  have hsq : ∀ u : E, η * (⟪v, u⟫_ℝ + ⟪c, u⟫_ℝ) + (1 / 2) * ‖xb - u‖ ^ 2 =
      (1 / 2) * ‖u - (xb - η • (v + c))‖ ^ 2 + (1 / 2) * ‖xb‖ ^ 2 -
        (1 / 2) * ‖xb - η • (v + c)‖ ^ 2 := fun u ↦ by
    have h3 : ⟪u, xb - η • (v + c)⟫_ℝ = ⟪xb, u⟫_ℝ - η * (⟪v, u⟫_ℝ + ⟪c, u⟫_ℝ) := by
      rw [inner_sub_right, real_inner_smul_right, inner_add_right,
        real_inner_comm u xb, real_inner_comm u v, real_inner_comm u c]
    rw [norm_sub_sq_real xb u, norm_sub_sq_real u (xb - η • (v + c)), h3]; ring
  rw [hsq x, hsq xStar] at hle
  have hdiff : ‖x - (xb - η • (v + c))‖ ^ 2 - ‖xStar - (xb - η • (v + c))‖ ^ 2 =
      ‖x - xStar‖ ^ 2 + 2 * ⟪xStar - (xb - η • (v + c)), x - xStar⟫_ℝ := by
    have hsp : x - (xb - η • (v + c)) = (x - xStar) + (xStar - (xb - η • (v + c))) := by abel
    rw [hsp, norm_add_sq_real, real_inner_comm (x - xStar)]; ring
  have hge := hproj x hx
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - xStar)]))

private lemma isMinOn_univ_dual_prox_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ_d τ : ℝ} (hμτ : 0 < μ_d + τ) (r yPrev z : F) :
    IsMinOn (fun u ↦ ⟪-r, u⟫_ℝ + (0 : ℝ) + (μ_d / 2) * ‖(0 : F) - u‖ ^ 2 +
      (τ / 2) * ‖yPrev - u‖ ^ 2) Set.univ z ↔ z = (μ_d + τ)⁻¹ • (r + τ • yPrev) := by
  have hfn : (fun u : F ↦ ⟪-r, u⟫_ℝ + (0 : ℝ) + (μ_d / 2) * ‖(0 : F) - u‖ ^ 2 +
      (τ / 2) * ‖yPrev - u‖ ^ 2) =
      (fun u : F ↦ ⟪-r, u⟫_ℝ + (μ_d / 2) * ‖u‖ ^ 2 + (τ / 2) * ‖yPrev - u‖ ^ 2) := by
    funext u; simp
  rw [hfn, quad_dual_prox_isMinOn_iff hμτ (-r) yPrev z]
  constructor <;> intro h <;> rw [h] <;> simp [add_comm]

private lemma isSmoothConvexOn_fin2_coord0 {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : Convex ℝ X) : IsSmoothConvexOn X 1 (fun x ↦ x 0) (fun _ ↦ !₂[1, 0]) := by
  refine ⟨hX, zero_lt_one, fun u _ v _ ↦ ?_⟩
  rw [fin2_inner]; simp

private lemma convexOn_half_sq (S : Set ℝ) (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun w : ℝ ↦ (1 / 2) * w ^ 2) := by
  refine ⟨hS, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]

private lemma acApdhgBeta_eq_acPdhgBeta (β₀ : ℝ) : acApdhgBeta β₀ = acPdhgBeta β₀ :=
  funext fun _ ↦ rfl

end Helpers

/-! ### 2. Erratum 1: Unnormalized Auxiliary Dual Vector `\widetilde y_k` -/

section Erratum1

/-- Counterexample showing that omitting the factor `\mu_d` from the denominator of the auxiliary
dual average `\widetilde y_k` strictly falsifies the Jensen inequality and every downstream
primal-dual gap inequality for AC-PDHG and AC-APDHG on a compact convex bilinear saddle-point
problem with `A = id` and saddle point `(0, 1)`. -/
theorem errata_unnormalized_dualTilde_counterexample :
    let X : Set ℝ := Set.Icc (-2) 2; let Y : Set ℝ := Set.Icc (-2) 2
    let f : ℝ → ℝ := fun x ↦ -x; let gradf : ℝ → ℝ := fun _ ↦ -1; let g : ℝ → ℝ := fun _ ↦ 0
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let μ_d : ℝ := 2; let β₀ : ℝ := 1 / 6; let α : ℝ := 1; let η₁ : ℝ := 1
    let yTilde₀ : ℝ := 1; let zStar : ℝ × ℝ := (0, 1)
    ∃ (x xBar xTilde y : ℕ → ℝ) (β η τ τTilde : ℕ → ℝ),
      let lhs := primalDualGap f g A (ergodicIterate η x 2, ergodicIterate η y 2) zStar -
        (μ_d / 2) * ‖yTilde₀ - zStar.2‖ ^ 2 + (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y 2‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterateUnnorm μ_d η τ y 2 - zStar.2‖ ^ 2
      let recRhs := ‖x 0 - zStar.1‖ ^ 2 / (2 * β₀) - ‖xBar 3 - zStar.1‖ ^ 2 / (2 * β₀) -
        (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) +
        ∑ t ∈ Finset.Icc 2 3, acPdhgDelta A η τ x xBar y t
      let mainBr := ‖x 0 - zStar.1‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2 - ‖xBar 3 - zStar.1‖ ^ 2 / (2 * β₀)
      A ≠ 0 ∧ ‖A‖ = 1 ∧ IsCompact X ∧ IsCompact Y ∧
      ConvexOn ℝ X f ∧ IsSmoothConvexOn X 1 f gradf ∧ ConvexOn ℝ Y g ∧
      IsBilinearSaddlePoint X Y f g A zStar ∧
      IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y ∧
      IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y ∧
      IsAcPdhgStepCond A μ_d β₀ β η τ y ∧
      IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y ∧
      IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y ∧
      (let M := acApdhgCombinedEst f gradf A μ_d xTilde y;
        η = adaptiveEta μ_d β₀ α η₁ M ∧ τ = adaptiveTau μ_d β₀ α η₁ M ∧
        τTilde = adaptiveTauTilde μ_d β₀ α η₁ M) ∧
      dualTildeIterate μ_d η τ y 2 = 1 ∧ dualTildeIterateUnnorm μ_d η τ y 2 = 2 ∧
      ((η 3 * (μ_d + τ 2) / 2) * ‖y 2 - zStar.2‖ ^ 2 +
          ∑ t ∈ Finset.Icc 1 1,
            ((η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1)) / 2) * ‖y t - zStar.2‖ ^ 2 <
        shiftedStepSum η 2 * (μ_d / 2) * ‖dualTildeIterateUnnorm μ_d η τ y 2 - zStar.2‖ ^ 2) ∧
      recRhs < unshiftedStepSum η 2 * lhs ∧ recRhs < shiftedStepSum η 2 * lhs ∧
      (unshiftedStepSum η 2)⁻¹ * mainBr < lhs ∧ (shiftedStepSum η 2)⁻¹ * mainBr < lhs ∧
      ((12 * acPdhgMaxOpEst A μ_d β₀ η₁ y 2 ^ 2) / (μ_d * (6 * 2 + α * 2 * (2 - 3))) *
          ((‖x 0 - zStar.1‖ ^ 2 - ‖xBar 3 - zStar.1‖ ^ 2) / β₀ +
            η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) - 1 / η₁) *
              ‖x 1 - x 0‖ ^ 2) < lhs) ∧
      (‖x 0 - zStar.1‖ ^ 2 / (2 * β₀) - ‖xBar 3 - zStar.1‖ ^ 2 / (2 * β₀) +
          ∑ t ∈ Finset.Icc 2 3, acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t <
        unshiftedStepSum η 2 * lhs +
          (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2)) ∧
      ((unshiftedStepSum η 2)⁻¹ * (‖x 0 - zStar.1‖ ^ 2 / (2 * β₀) +
          (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
            5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2 - ‖x 3 - xBar 2‖ ^ 2 / 4 - ‖xBar 3 - zStar.1‖ ^ 2 / (2 * β₀)) <
        lhs) ∧
      ((12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y 2) / (6 * 2 + α * 2 * (2 - 3)) *
          ((‖x 0 - zStar.1‖ ^ 2 - ‖xBar 3 - zStar.1‖ ^ 2) / β₀ +
            η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
              5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / η₁) * ‖x 1 - x 0‖ ^ 2) < lhs) := by
  intro X Y f gradf g A μ_d β₀ α η₁ yTilde₀ zStar
  let x : ℕ → ℝ := fun _ ↦ 0; let xBar : ℕ → ℝ := fun _ ↦ 0
  let xTilde : ℕ → ℝ := fun _ ↦ 0; let y : ℕ → ℝ := fun _ ↦ 1
  let M : ℕ → ℝ := fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d
  let β : ℕ → ℝ := acPdhgBeta β₀; let η : ℕ → ℝ := adaptiveEta μ_d β₀ α η₁ M
  let τ : ℕ → ℝ := adaptiveTau μ_d β₀ α η₁ M; let τTilde : ℕ → ℝ := adaptiveTauTilde μ_d β₀ α η₁ M
  have hSmooth : IsSmoothConvexOn X 1 f gradf := by
    refine ⟨convex_Icc (-2) 2, zero_lt_one, fun u _ v _ ↦ ?_⟩
    simp only [f, gradf, RCLike.inner_apply, conj_trivial, sub_self, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_div]
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / 2 * ‖u - v‖ ^ 2 by positivity]⟩
  have hSaddle : IsBilinearSaddlePoint X Y f g A zStar :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      fun v _ ↦ by simp [f, g, A, zStar], fun u _ ↦ by simp [f, g, A, zStar]⟩
  have hAdapt : IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y :=
    ⟨by norm_num [μ_d], by norm_num [β₀], one_sixth_le_beta_cap, by norm_num [α], le_rfl,
      by norm_num [η₁], rfl, fun t ht ↦ acPdhgBeta_of_two_le β₀ ht, rfl, rfl⟩
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  have hτ_nn := hStep.2.2.2.2.2.2.2.1
  have hη_pos := hStep.2.2.2.2.2.2.1
  have hTraj : IsAcPdhgTraj X Y f g A yTilde₀ μ_d β η τ x xBar y := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, rfl, ⟨by norm_num, by norm_num⟩⟩,
      ⟨⟨by norm_num, by norm_num⟩, isMinOn_iff.2 fun u _ ↦ ?_⟩, fun t ht ↦
        ⟨⟨⟨by norm_num, by norm_num⟩, isMinOn_iff.2 fun u _ ↦ ?_⟩, by simp [x, xBar],
          ⟨⟨by norm_num, by norm_num⟩, isMinOn_iff.2 fun u _ ↦ ?_⟩⟩⟩
    · simp only [A, g, x, y, yTilde₀, ContinuousLinearMap.id_apply, neg_zero, inner_zero_left,
        zero_add, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      dsimp only [μ_d]; positivity
    · simp only [A, adjoint_id_real, ContinuousLinearMap.id_apply, y, f, x, xBar,
        RCLike.inner_apply, conj_trivial, mul_one, add_neg_cancel, mul_zero, zero_add, sub_self,
        norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
    · have hτt := hτ_nn t ht
      simp only [A, g, x, y, yTilde₀, ContinuousLinearMap.id_apply, neg_zero, inner_zero_left,
        zero_add, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      dsimp only [μ_d]; positivity
  have hM_eq : acApdhgCombinedEst f gradf A μ_d xTilde y = M := by
    funext s; rw [acApdhgCombinedEst_def, localSmoothEst_const, add_zero]
  have hApStep : IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y := by
    have h := acApdhg_adaptive_satisfies_stepCond (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
      (xTilde := xTilde) hSmooth A (by norm_num) (by norm_num) one_sixth_le_beta_cap (by norm_num)
      le_rfl (by norm_num) (fun _ ↦ (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ X)) y
    simpa only [hM_eq, acApdhgBeta_eq_acPdhgBeta] using h
  have hApTraj : IsAcApdhgTraj X Y gradf g A yTilde₀ μ_d β η τ τTilde x xBar xTilde y := by
    refine ⟨⟨by norm_num, by norm_num⟩, rfl, rfl, ⟨by norm_num, by norm_num⟩, hTraj.2.1,
      fun t ht ↦ ⟨⟨⟨by norm_num, by norm_num⟩, isMinOn_iff.2 fun u _ ↦ ?_⟩, by simp [x, xBar],
        by simp [x, xTilde], (hTraj.2.2 t ht).2.2⟩⟩
    simp only [A, adjoint_id_real, ContinuousLinearMap.id_apply, y, gradf, x, xBar, add_neg_cancel,
      inner_zero_left, mul_zero, zero_add, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  have hS_pos : 0 < shiftedStepSum η 2 :=
    shiftedStepSum_pos (by norm_num) (fun t ht ↦ hη_pos (t + 1) (by omega))
  have hU_pos : 0 < unshiftedStepSum η 2 := by
    rw [unshiftedStepSum_def]
    exact Finset.sum_pos (fun t ht ↦ hη_pos t (Finset.mem_Icc.1 ht).1)
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by norm_num⟩⟩
  have hxHat : ergodicIterate η x 2 = 0 := by simp [ergodicIterate_def, x]
  have hyHat : ergodicIterate η y 2 = 1 := by
    rw [ergodicIterate_def]; simp only [y, smul_eq_mul, mul_one, ← shiftedStepSum_def]
    exact inv_mul_cancel₀ hS_pos.ne'
  have hyTilde : dualTildeIterate μ_d η τ y 2 = 1 := by
    rw [dualTildeIterate_def]
    have hsum : (∑ t ∈ Finset.Icc 1 (2 - 1),
        (η (t + 1) * (μ_d + τ t) - η (t + 2) * τ (t + 1))) +
        η (2 + 1) * (μ_d + τ 2) = μ_d * shiftedStepSum η 2 := by
      rw [show Finset.Icc 1 (2 - 1) = {1} by decide, shiftedStepSum_def,
        show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_singleton,
        Finset.sum_pair (by norm_num), hStep.2.2.2.1]; ring
    simp only [y, smul_eq_mul, mul_one, hsum]
    exact inv_mul_cancel₀ (mul_pos (by norm_num [μ_d]) hS_pos).ne'
  have hyTildeU : dualTildeIterateUnnorm μ_d η τ y 2 = 2 := by
    rw [dualTildeIterateUnnorm_eq_smul (by norm_num [μ_d]), hyTilde]; norm_num [μ_d]
  have hgap : primalDualGap f g A (ergodicIterate η x 2, ergodicIterate η y 2) zStar -
      (μ_d / 2) * ‖yTilde₀ - zStar.2‖ ^ 2 + (μ_d / 2) * ‖yTilde₀ - ergodicIterate η y 2‖ ^ 2 +
      (μ_d / 2) * ‖dualTildeIterateUnnorm μ_d η τ y 2 - zStar.2‖ ^ 2 = 1 := by
    rw [hxHat, hyHat, hyTildeU, primalDualGap_mk]
    dsimp only [f, g, A, μ_d, yTilde₀, zStar]; norm_num
  have hD0 : ∀ t, acPdhgDelta A η τ x xBar y t = 0 := fun t ↦ by simp [acPdhgDelta_def, x, xBar, y]
  have hAD0 : ∀ t, acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t = 0 := fun t ↦ by
    simp [acApdhgDelta_def, gradf, x, xBar, y]
  have hApAdapt :
      let M_ap := acApdhgCombinedEst f gradf A μ_d xTilde y
      η = adaptiveEta μ_d β₀ α η₁ M_ap ∧
      τ = adaptiveTau μ_d β₀ α η₁ M_ap ∧
      τTilde = adaptiveTauTilde μ_d β₀ α η₁ M_ap := by
    rw [hM_eq]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨x, xBar, xTilde, y, β, η, τ, τTilde, id_real_ne_zero, ContinuousLinearMap.norm_id,
    isCompact_Icc, isCompact_Icc, hSmooth.convexOn, hSmooth, convexOn_const 0 (convex_Icc (-2) 2),
    hSaddle, hTraj, hAdapt, hStep, hApTraj, hApStep, hApAdapt, hyTilde, hyTildeU, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyTildeU]; simp only [y, zStar, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, Finset.sum_const_zero, add_zero]
    rw [show ‖(2 : ℝ) - 1‖ ^ 2 = 1 by norm_num]; dsimp only [μ_d]; linarith
  · rw [hgap, mul_one]; simp [hD0, x, xBar, zStar, hU_pos]
  · rw [hgap, mul_one]; simp [hD0, x, xBar, zStar, hS_pos]
  · rw [hgap]; simp [x, xBar, zStar]
  · rw [hgap]; simp [x, xBar, zStar]
  · rw [hgap]; simp [x, xBar, zStar]
  · rw [hgap, mul_one]; simp [hAD0, x, xBar, zStar, hU_pos]
  · rw [hgap]; simp [x, xBar, zStar]
  · rw [hgap]; simp [x, xBar, zStar]

end Erratum1

/-! ### 3. Erratum 2: Unshifted Stepsize Sum `\sum_{t=1}^k \eta_t` vs `\sum_{t=1}^k \eta_{t+1}` -/

section Erratum2

private noncomputable def err2Eta (t : ℕ) : ℝ := if t ≤ 1 then 1000 else 1 / 1000
private def err2Tau (t : ℕ) : ℝ := if t ≤ 1 then 0 else 1

private noncomputable def err2Seq : ℕ → ℝ × ℝ × ℝ
  | 0 => (10, 10, 10)
  | n + 1 =>
    let p := err2Seq n; let t := n + 1; let u := max 0 (p.2.1 - err2Eta t)
    (u, (1 - acPdhgBeta (1 / 6) t) * p.2.1 + acPdhgBeta (1 / 6) t * u,
      (1 + err2Tau t)⁻¹ * (u + err2Tau t * p.2.2))

private lemma err2Seq_bounds (t : ℕ) :
    0 ≤ (err2Seq t).1 ∧ (err2Seq t).1 ≤ 10 ∧ 0 ≤ (err2Seq t).2.1 ∧ (err2Seq t).2.1 ≤ 10 := by
  induction t with
  | zero => simp [err2Seq]
  | succ n ih =>
    obtain ⟨_, _, hb0, hb10⟩ := ih
    have hη : 0 < err2Eta (n + 1) := by dsimp only [err2Eta]; split_ifs <;> norm_num
    have hβ : 0 ≤ acPdhgBeta (1 / 6) (n + 1) ∧ acPdhgBeta (1 / 6) (n + 1) ≤ 1 := by
      rw [acPdhgBeta_def]; split_ifs <;> norm_num
    have hu0 : 0 ≤ max 0 ((err2Seq n).2.1 - err2Eta (n + 1)) := le_max_left _ _
    have hu10 : max 0 ((err2Seq n).2.1 - err2Eta (n + 1)) ≤ 10 := max_le (by norm_num) (by linarith)
    refine ⟨hu0, hu10, ?_, ?_⟩ <;> dsimp only [err2Seq] <;> nlinarith

private lemma err2Seq_vals :
    (err2Seq 0).1 = 10 ∧ (err2Seq 1).1 = 0 ∧ (err2Seq 2).1 = 9999 / 1000 := by
  have h1 : (err2Seq 1).1 = 0 ∧ (err2Seq 1).2.1 = 10 := by
    simp only [err2Seq, err2Eta, acPdhgBeta_def]; norm_num
  have h2 : (err2Seq 2).1 = 9999 / 1000 := by simp only [err2Seq, err2Eta]; norm_num
  exact ⟨rfl, h1.1, h2⟩

/-- Counterexample showing that replacing the shifted cumulative stepsize weight
`\sum_{t=1}^k \eta_{t+1}` by the unshifted sum `\sum_{t=1}^k \eta_t` strictly falsifies the
ergodic recurrence and main convergence bounds of AC-PDHG, linearly constrained AC-PDHG, AC-ADMM,
and AC-APDHG on a compact convex problem in `EuclideanSpace ℝ (Fin 2)` with nonzero coupling
operators `A` and `B` and saddle point `(0, 0)` (with `y_t = 0` so `dualTildeIterate` and
`dualTildeIterateUnnorm` agree). -/
theorem errata_unshifted_step_sum_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (0 : ℝ) 10 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    let Y : Set ℝ := Set.univ
    let W : Set ℝ := Set.Icc (-1 : ℝ) 1
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fin2Coord1CLM
    let B : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let b : ℝ := 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let g : ℝ → ℝ := fun u ↦ ⟪b, u⟫_ℝ
    let gG : ℝ → ℝ := fun w ↦ (1 / 2) * w ^ 2
    let μ_d : ℝ := 1
    let β₀ : ℝ := 1 / 6
    let zStar : EuclideanSpace ℝ (Fin 2) × ℝ := (0, 0)
    ∃ (x xBar xTilde : ℕ → EuclideanSpace ℝ (Fin 2)) (w y : ℕ → ℝ) (β η τ τTilde : ℕ → ℝ),
      let lhsQ := primalDualGap f g A (ergodicIterate η x 2, ergodicIterate η y 2) zStar -
        (μ_d / 2) * ‖(0 : ℝ) - zStar.2‖ ^ 2 + (μ_d / 2) * ‖(0 : ℝ) - ergodicIterate η y 2‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y 2 - zStar.2‖ ^ 2
      let br := ‖x 0 - 0‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2
      A ≠ 0 ∧ B ≠ 0 ∧ ConvexOn ℝ X f ∧ IsSmoothConvexOn X 1 f gradf ∧
      ConvexOn ℝ Y g ∧ ConvexOn ℝ W gG ∧
      IsBilinearSaddlePoint X Y f g A zStar ∧
      IsLinearConstrainedSaddlePoint X f A b 0 0 ∧
      IsAdmmBilinearSaddlePoint X W f gG A B b 0 0 0 ∧
      IsAcPdhgTraj X Y f g A 0 μ_d β η τ x xBar y ∧
      IsAcPdhgStepCond A μ_d β₀ β η τ y ∧
      IsAcAdmmTraj X W f gG A B b μ_d β η τ x xBar w y ∧
      IsAcAdmmStepCond A μ_d β₀ β η τ y ∧
      IsAcApdhgTraj X Y gradf g A 0 μ_d β η τ τTilde x xBar xTilde y ∧
      IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y ∧
      IsAcAadmmTraj X W gradf gG A B b μ_d β η τ τTilde x xBar xTilde w y ∧
      dualTildeIterate μ_d η τ y 2 = 0 ∧ dualTildeIterateUnnorm μ_d η τ y 2 = 0 ∧
      (‖x 0 - zStar.1‖ ^ 2 / (2 * β₀) - ‖xBar 3 - zStar.1‖ ^ 2 / (2 * β₀) -
          (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) +
          ∑ t ∈ Finset.Icc 2 3, acPdhgDelta A η τ x xBar y t < unshiftedStepSum η 2 * lhsQ) ∧
      ((unshiftedStepSum η 2)⁻¹ * (br - ‖xBar 3 - zStar.1‖ ^ 2 / (2 * β₀)) < lhsQ) ∧
      ((unshiftedStepSum η 2)⁻¹ * br < f (ergodicIterate η x 2) - f 0) ∧
      ((unshiftedStepSum η 2)⁻¹ * br <
        f (ergodicIterate η x 2) + gG (ergodicIterate η w 2) - (f 0 + gG 0)) ∧
      (‖x 0 - zStar.1‖ ^ 2 / (2 * β₀) - ‖xBar 3 - zStar.1‖ ^ 2 / (2 * β₀) +
          ∑ t ∈ Finset.Icc 2 3, acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t <
        unshiftedStepSum η 2 * lhsQ +
          (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2)) ∧
      ((unshiftedStepSum η 2)⁻¹ * (‖x 0 - zStar.1‖ ^ 2 / (2 * β₀) +
          (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
            5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2 - ‖x 3 - xBar 2‖ ^ 2 / 4 - ‖xBar 3 - zStar.1‖ ^ 2 / (2 * β₀)) <
        lhsQ) ∧
      ((unshiftedStepSum η 2)⁻¹ * (‖x 0 - 0‖ ^ 2 / (2 * β₀) +
          (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
            5 * η 2 * localSmoothEst f gradf xTilde 1 / 4 - η 2 / (2 * η 1)) *
            ‖x 1 - x 0‖ ^ 2) <
        f (ergodicIterate η x 2) + gG (ergodicIterate η w 2) - (f 0 + gG 0)) := by
  intro X Y W A B b f gradf g gG μ_d β₀ zStar
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[(err2Seq t).1, 0]
  let xBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[(err2Seq t).2.1, 0]
  let xTilde : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[(err2Seq t).2.2, 0]
  let w : ℕ → ℝ := fun _ ↦ 0
  let y : ℕ → ℝ := fun _ ↦ 0
  let β : ℕ → ℝ := acPdhgBeta β₀
  let η : ℕ → ℝ := err2Eta
  let τ : ℕ → ℝ := err2Tau
  let τTilde : ℕ → ℝ := err2Tau
  have hX_conv : Convex ℝ X := fun u hu v hv p q hp hq hpq ↦ by
    change (p • u + q • v) 0 ∈ Set.Icc (0 : ℝ) 10 ∧ (p • u + q • v) 1 ∈ Set.Icc (-1 : ℝ) 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Set.mem_Icc]
    exact ⟨⟨by nlinarith [hu.1.1, hv.1.1], by nlinarith [hu.1.2, hv.1.2]⟩,
      ⟨by nlinarith [hu.2.1, hv.2.1], by nlinarith [hu.2.2, hv.2.2]⟩⟩
  have hSmooth : IsSmoothConvexOn X 1 f gradf := isSmoothConvexOn_fin2_coord0 hX_conv
  have hg_conv : ConvexOn ℝ Y g := by
    rw [show g = fun _ ↦ (0 : ℝ) by funext u; simp [g, b]]; exact convexOn_const 0 convex_univ
  have hgG_conv : ConvexOn ℝ W gG := convexOn_half_sq W (convex_Icc (-1) 1)
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have h0W : (0 : ℝ) ∈ W := ⟨by norm_num, by norm_num⟩
  have hSaddle : IsBilinearSaddlePoint X Y f g A zStar :=
    ⟨h0X, Set.mem_univ _, fun v _ ↦ by simp [f, g, b, A, zStar],
      fun u hu ↦ by simpa [f, g, b, zStar] using hu.1.1⟩
  have hAdmmSaddle : IsAdmmBilinearSaddlePoint X W f gG A B b 0 0 0 := by
    refine ⟨h0X, h0W, fun v ↦ by simp [f, gG, A, B, b], fun u hu v _ ↦ ?_⟩
    simp only [f, gG, b, inner_zero_right, add_zero]
    linarith [hu.1.1, show (0 : ℝ) ≤ (1 / 2) * v ^ 2 by positivity,
      show (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 by rfl,
      show (1 / 2 : ℝ) * (0 : ℝ) ^ 2 = 0 by norm_num]
  have hx_mem : ∀ t, x t ∈ X := fun t ↦ by
    change (x t) 0 ∈ Set.Icc (0 : ℝ) 10 ∧ (x t) 1 ∈ Set.Icc (-1 : ℝ) 1
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
    exact ⟨⟨(err2Seq_bounds t).1, (err2Seq_bounds t).2.1⟩, ⟨by norm_num, by norm_num⟩⟩
  have hPrimalMin : ∀ t ≥ 1,
      IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ η t * u 0 + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2)
        X (x t) := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    refine isMinOn_iff.2 fun u hu ↦ ?_
    simp only [Nat.add_sub_cancel, fin2_norm_sq, x, xBar, err2Seq, WithLp.ofLp_sub, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, zero_sub,
      neg_sq]
    set a := (err2Seq n).2.1 - η (n + 1)
    have hmain : (max 0 a - a) ^ 2 ≤ (u 0 - a) ^ 2 := by
      rcases le_or_gt 0 a with ha | ha
      · rw [max_eq_right ha, sub_self, zero_pow (by norm_num)]; positivity
      · rw [max_eq_left ha.le]; nlinarith [hu.1.1]
    have hrew : ∀ s : ℝ, η (n + 1) * s + (1 / 2) * ((err2Seq n).2.1 - s) ^ 2 =
        (1 / 2) * (s - a) ^ 2 + η (n + 1) * (err2Seq n).2.1 - (1 / 2) * (η (n + 1)) ^ 2 :=
      fun s ↦ by dsimp only [a]; ring
    have h1 := hrew (max 0 a); have h2 := hrew (u 0)
    linarith [sq_nonneg (u 1)]
  have hxBar_step : ∀ t ≥ 1, xBar t = (1 - β t) • xBar (t - 1) + β t • x t := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    ext i; fin_cases i <;> simp [x, xBar, err2Seq, β, β₀]
  have hxTilde_step : ∀ t ≥ 1,
      xTilde t = (1 + τTilde t)⁻¹ • (x t + τTilde t • xTilde (t - 1)) := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    ext i; fin_cases i <;> simp [x, xTilde, err2Seq, τTilde]; ring
  have hTraj : IsAcPdhgTraj X Y f g A 0 μ_d β η τ x xBar y := by
    refine ⟨⟨hx_mem 0, rfl, Set.mem_univ _⟩, ⟨Set.mem_univ _, isMinOn_iff.2 fun u _ ↦ ?_⟩,
      fun t ht ↦ ⟨⟨hx_mem t,
        (by simpa only [y, map_zero, inner_zero_left, zero_add, f] using hPrimalMin t ht)⟩,
        hxBar_step t ht, ⟨Set.mem_univ _, isMinOn_iff.2 fun u _ ↦ ?_⟩⟩⟩
    · simp only [A, g, b, x, y, fin2Coord1CLM_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_zero, inner_zero_left, zero_add, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero]
      dsimp only [μ_d]; positivity
    · have hτ_nn : 0 ≤ τ t := by dsimp only [τ, err2Tau]; split_ifs <;> norm_num
      simp only [A, g, b, x, y, fin2Coord1CLM_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_zero, inner_zero_left, zero_add, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero]
      dsimp only [μ_d]; positivity
  have hStep : IsAcPdhgStepCond A μ_d β₀ β η τ y := by
    refine ⟨by norm_num [μ_d], by norm_num [β₀], by norm_num [β₀], by simp [τ, err2Tau], rfl,
      fun t ht ↦ acPdhgBeta_of_two_le β₀ ht,
      fun t _ ↦ by dsimp only [η, err2Eta]; split_ifs <;> norm_num,
      fun t _ ↦ by dsimp only [τ, err2Tau]; split_ifs <;> norm_num,
      by norm_num [η, err2Eta, β₀], by simp [y, μ_d], fun t ht ↦ ?_⟩
    have hηt : η t = 1 / 1000 := by dsimp only [η, err2Eta]; rw [ite_eq_right_iff.2 (by omega)]
    have hηp : η (t - 1) = 1 / 1000 := by
      dsimp only [η, err2Eta]; rw [ite_eq_right_iff.2 (by omega)]
    have hτp : τ (t - 1) = 1 := by dsimp only [τ, err2Tau]; rw [ite_eq_right_iff.2 (by omega)]
    have hτpp : 0 ≤ τ (t - 2) := by dsimp only [τ, err2Tau]; split_ifs <;> norm_num
    exact ⟨by rw [hηt, hηp]; norm_num [β₀], by rw [hηt, hηp, hτp]; dsimp only [μ_d]; linarith,
      by simp [y, hτp]⟩
  have hAdmmTraj : IsAcAdmmTraj X W f gG A B b μ_d β η τ x xBar w y := by
    refine ⟨hx_mem 0, rfl, h0W, isMinOn_iff.2 fun u _ ↦ ?_, by simp [A, B, b, x, w, y],
      fun t ht ↦ ⟨hx_mem t,
        (by simpa only [y, map_zero, inner_zero_left, zero_add, f] using hPrimalMin t ht),
        hxBar_step t ht, h0W, isMinOn_iff.2 fun u _ ↦ ?_, by simp [A, B, b, x, w, y]⟩⟩
    · simp only [gG, A, B, b, x, w, fin2Coord1CLM_apply, ContinuousLinearMap.id_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      dsimp only [μ_d]; positivity
    · have hτ_nn : 0 ≤ τ t := by dsimp only [τ, err2Tau]; split_ifs <;> norm_num
      have hpos : 0 < τ t + μ_d := by dsimp only [μ_d]; linarith
      simp only [gG, A, B, b, x, w, y, fin2Coord1CLM_apply, ContinuousLinearMap.id_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, inner_zero_left, mul_zero, sub_self,
        norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero]
      positivity
  have hAdmmStep : IsAcAdmmStepCond A μ_d β₀ β η τ y := by
    refine ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1,
      hStep.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2.2.1,
      hStep.2.2.2.2.2.2.2.2.2.1, fun t ht ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hStep.2.2.2.2.2.2.2.2.2.2 t ht; exact ⟨h1, by linarith, h3⟩
  have hApTraj : IsAcApdhgTraj X Y gradf g A 0 μ_d β η τ τTilde x xBar xTilde y := by
    refine ⟨hx_mem 0, rfl, rfl, Set.mem_univ _, hTraj.2.1, fun t ht ↦ ⟨⟨hx_mem t, ?_⟩,
      hxBar_step t ht, hxTilde_step t ht, (hTraj.2.2 t ht).2.2⟩⟩
    have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ η t * ⟪(ContinuousLinearMap.adjoint A)
        (y (t - 1)) + gradf (xTilde (t - 1)), u⟫_ℝ + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) =
        (fun u ↦ η t * u 0 + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) := by
      funext u; simp only [y, map_zero, zero_add]; rw [fin2_inner]; simp [gradf]
    rw [hfun]; exact hPrimalMin t ht
  have hApStep : IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y := by
    refine ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
      hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2.1, fun t ht ↦ ?_, hStep.2.2.2.2.2.2.2.2.1,
      by rw [localSmoothEst_const]; simp [y], fun t ht ↦ ?_⟩
    · have hτt : err2Tau t = 1 := by dsimp only [err2Tau]; rw [ite_eq_right_iff.2 (by omega)]
      dsimp only [τ, τTilde]; rw [hτt]; exact ⟨zero_lt_one, zero_lt_one⟩
    · obtain ⟨h1, h2, _⟩ := hStep.2.2.2.2.2.2.2.2.2.2 t ht
      have hτp : err2Tau (t - 1) = 1 := by dsimp only [err2Tau]; rw [ite_eq_right_iff.2 (by omega)]
      have hdiv : η t ≤ ((err2Tau (t - 2) + 1) / err2Tau (t - 1)) * η (t - 1) := by
        dsimp only [τ, μ_d] at h2; rw [hτp] at h2 ⊢; linarith
      exact ⟨h1, hdiv, hdiv, by rw [localSmoothEst_const]; simp [y]⟩
  have hS2 : shiftedStepSum η 2 = 2 / 1000 := by
    rw [shiftedStepSum_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    norm_num [η, err2Eta]
  have hU2 : unshiftedStepSum η 2 = 1000001 / 1000 := by
    rw [unshiftedStepSum_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    norm_num [η, err2Eta]
  have hf_erg : f (ergodicIterate η x 2) = 9999 / 2000 := by
    rw [ergodicIterate_def, hS2, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by norm_num)]
    dsimp only [f]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, x,
      Matrix.cons_val_zero, err2Seq_vals.2.1, err2Seq_vals.2.2]
    norm_num [η, err2Eta]
  have hyHat0 : ergodicIterate η y 2 = 0 := by simp [ergodicIterate_def, y]
  have hwHat0 : ergodicIterate η w 2 = 0 := by simp [ergodicIterate_def, w]
  have hyTilde0 : dualTildeIterate μ_d η τ y 2 = 0 := by simp [dualTildeIterate_def, y]
  have hyTildeU0 : dualTildeIterateUnnorm μ_d η τ y 2 = 0 := by
    rw [dualTildeIterateUnnorm_eq_smul (by norm_num [μ_d]), hyTilde0, smul_zero]
  have hQ_lhs : primalDualGap f g A (ergodicIterate η x 2, ergodicIterate η y 2) zStar -
      (μ_d / 2) * ‖(0 : ℝ) - zStar.2‖ ^ 2 + (μ_d / 2) * ‖(0 : ℝ) - ergodicIterate η y 2‖ ^ 2 +
      (μ_d / 2) * ‖dualTildeIterate μ_d η τ y 2 - zStar.2‖ ^ 2 = 9999 / 2000 := by
    rw [hyHat0, hyTilde0, primalDualGap_mk, hf_erg]; simp [f, g, b, zStar]
  have hx0_norm : ‖x 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 100 := by
    rw [sub_zero, fin2_norm_sq]; simp [x, err2Seq_vals.1]; norm_num
  have hsumD : ∑ t ∈ Finset.Icc 2 3, acPdhgDelta A η τ x xBar y t ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ by
      simp only [acPdhgDelta_def, y, sub_self, map_zero, inner_zero_left, mul_zero, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), zero_sub]
      linarith [show (0 : ℝ) ≤ (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 by positivity]
  have hsumAD : ∑ t ∈ Finset.Icc 2 3, acApdhgDelta f gradf A η τ τTilde x xBar xTilde y t ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ by
      simp only [acApdhgDelta_def, gradf, y, sub_self, map_zero, inner_zero_left, mul_zero,
        norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_sub]
      linarith [show (0 : ℝ) ≤ (1 / 2) * ‖x t - xBar (t - 1)‖ ^ 2 by positivity]
  have hterm : (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) -
      η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 ≤ 0 := by
    simp only [y, localOpNormEst_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, zero_sub]
    rw [show η 1 = 1000 by norm_num [η, err2Eta], show η 2 = 1 / 1000 by norm_num [η, err2Eta]]
    nlinarith [sq_nonneg ‖x 1 - x 0‖]
  have hηr : 0 ≤ (η 2 / (2 * η 1)) * (‖x 1 - xBar 1‖ ^ 2 + ‖x 2 - x 1‖ ^ 2) := by
    rw [show η 1 = 1000 by norm_num [η, err2Eta], show η 2 = 1 / 1000 by norm_num [η, err2Eta]]
    positivity
  have hbr : (1000001 / 1000 : ℝ)⁻¹ * (‖x 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β₀) +
      (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) - η 2 / (2 * η 1)) *
        ‖x 1 - x 0‖ ^ 2) ≤ (1000001 / 1000 : ℝ)⁻¹ * 300 := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num); rw [hx0_norm]; dsimp only [β₀]; linarith
  have hxb3 : 0 ≤ ‖xBar 3 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β₀) := by
    dsimp only [β₀]; positivity
  have hAadmmTraj : IsAcAadmmTraj X W gradf gG A B b μ_d β η τ τTilde x xBar xTilde w y :=
    ⟨hx_mem 0, rfl, rfl, ⟨hAdmmTraj.2.2.1, hAdmmTraj.2.2.2.1⟩, hAdmmTraj.2.2.2.2.1, fun t ht ↦
      ⟨(hApTraj.2.2.2.2.2 t ht).1, hxBar_step t ht, hxTilde_step t ht,
        ⟨(hAdmmTraj.2.2.2.2.2 t ht).2.2.2.1, (hAdmmTraj.2.2.2.2.2 t ht).2.2.2.2.1⟩,
        (hAdmmTraj.2.2.2.2.2 t ht).2.2.2.2.2⟩⟩
  refine ⟨x, xBar, xTilde, w, y, β, η, τ, τTilde, fin2Coord1CLM_ne_zero, id_real_ne_zero,
    hSmooth.convexOn, hSmooth, hg_conv, hgG_conv, hSaddle,
    (isLinearConstrainedSaddlePoint_iff_isBilinearSaddlePoint).2 hSaddle, hAdmmSaddle, hTraj,
    hStep, hAdmmTraj, hAdmmStep, hApTraj, hApStep, hAadmmTraj, hyTilde0, hyTildeU0, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hQ_lhs, hU2]; dsimp only [zStar]; rw [hx0_norm]; dsimp only [β₀] at hxb3 ⊢; linarith
  · rw [hQ_lhs, hU2]; dsimp only [zStar]; rw [mul_sub]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ (1000001 / 1000)⁻¹) hxb3]
  · rw [hf_erg, hU2]; change _ < 9999 / 2000 - 0; linarith
  · rw [hf_erg, hwHat0, hU2]; change _ < 9999 / 2000 + (1 / 2) * (0 : ℝ) ^ 2 -
      (0 + (1 / 2) * 0 ^ 2); linarith
  · rw [hQ_lhs, hU2]; dsimp only [zStar]; rw [hx0_norm]; dsimp only [β₀] at hxb3 ⊢; linarith
  · rw [hQ_lhs, hU2, localSmoothEst_const]; dsimp only [zStar]
    have hnn : 0 ≤ (1000001 / 1000 : ℝ)⁻¹ * (‖x 3 - xBar 2‖ ^ 2 / 4 +
        ‖xBar 3 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β₀)) := by
      dsimp only [β₀]; positivity
    have heq : (1000001 / 1000 : ℝ)⁻¹ * (‖x 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * 0 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 -
        ‖x 3 - xBar 2‖ ^ 2 / 4 - ‖xBar 3 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β₀)) =
      (1000001 / 1000 : ℝ)⁻¹ * (‖x 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2) -
      (1000001 / 1000 : ℝ)⁻¹ * (‖x 3 - xBar 2‖ ^ 2 / 4 +
        ‖xBar 3 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β₀)) := by ring
    rw [heq]; linarith
  · rw [hf_erg, hwHat0, hU2, localSmoothEst_const]
    have h0n : ‖x 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) +
          5 * η 2 * 0 / 4 - η 2 / (2 * η 1)) * ‖x 1 - x 0‖ ^ 2 =
        ‖x 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / (2 * β₀) +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (4 * μ_d) - η 2 / (2 * η 1)) *
          ‖x 1 - x 0‖ ^ 2 := by ring
    rw [h0n]; change _ < 9999 / 2000 + (1 / 2) * (0 : ℝ) ^ 2 - (0 + (1 / 2) * 0 ^ 2); linarith

end Erratum2

/-! ### 4. Erratum 3: Unguarded Negative Bracket in Adaptive Corollaries -/

section Erratum3

private noncomputable def err3XTilde (τTilde : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => x 0
  | n + 1 => (1 + τTilde (n + 1))⁻¹ • (x (n + 1) + τTilde (n + 1) • err3XTilde τTilde x n)

private lemma err3_rollout_vals
    {x xBar y : ℕ → EuclideanSpace ℝ (Fin 2)} {η τ : ℕ → ℝ} (hx0 : x 0 = 0)
    (hTraj : IsAcPdhgTraj {u : EuclideanSpace ℝ (Fin 2) | -(1 / 10 : ℝ) ≤ u 0 + u 1}
      Set.univ (fun u ↦ u 0) (fun u ↦ ⟪(0 : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ)
      (fin2DiagScaleCLM 1000) 0 1 (acPdhgBeta (1 / 6)) η τ x xBar y)
    (hAdapt : IsAcPdhgAdaptiveParam (fin2DiagScaleCLM 1000) 1 (1 / 6) 1 (1 / 10)
      (acPdhgBeta (1 / 6)) η τ y) :
    y 0 = 0 ∧ x 1 = !₂[-1 / 10, 0] ∧ x 2 = !₂[-3 / 40, 0] ∧ x 3 = !₂[-17 / 192, 0] ∧
      x 4 = !₂[-19571 / 172800, 2291 / 172800] ∧ η 2 = 1 / 12 ∧
      localOpNormEst (fin2DiagScaleCLM 1000) (y 0) (y 1) = 1 ∧
      (500000 : ℝ) ≤ localOpNormEst (fin2DiagScaleCLM 1000) (y 3) (y 4) ^ 2 := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {u | -(1 / 10 : ℝ) ≤ u 0 + u 1}
  let M : ℕ → ℝ := fun s ↦ localOpNormEst (fin2DiagScaleCLM 1000) (y (s - 1)) (y s) ^ 2 / 1
  have hη_eq : η = adaptiveEta 1 (1 / 6) 1 (1 / 10) M := hAdapt.2.2.2.2.2.2.2.2.1
  have hτ_eq : τ = adaptiveTau 1 (1 / 6) 1 (1 / 10) M := hAdapt.2.2.2.2.2.2.2.2.2
  have hτ_nn : ∀ t ≥ 1, 0 ≤ τ t := (acPdhgAdaptiveParam_toStepCond hAdapt).2.2.2.2.2.2.2.1
  have hdual : ∀ t ≥ 1,
      y t = (1 + τ t)⁻¹ • (fin2DiagScaleCLM 1000 (x t) + τ t • y (t - 1)) := fun t ht ↦ by
    have hmin := hTraj.y_isMinOn ht; simp only [inner_zero_left] at hmin
    exact (isMinOn_univ_dual_prox_iff (by linarith [hτ_nn t ht])
      (fin2DiagScaleCLM 1000 (x t)) (y (t - 1)) (y t)).1 hmin
  have hy0 : y 0 = 0 := by
    have hmin := hTraj.y_zero_isMinOn; simp only [hx0, map_zero, inner_zero_left] at hmin
    have h := (isMinOn_univ_dual_prox_iff (μ_d := 1) (τ := 0) (by norm_num)
      (0 : EuclideanSpace ℝ (Fin 2)) 0 (y 0)).1 (by simpa using hmin)
    simpa using h
  have hx_step : ∀ {t : ℕ} (ht : 1 ≤ t) {p : EuclideanSpace ℝ (Fin 2)}, p ∈ X →
      (∀ u ∈ X, 0 ≤ ⟪p - (xBar (t - 1) - η t • (fin2DiagScaleCLM 1000 (y (t - 1)) + !₂[1, 0])),
        u - p⟫_ℝ) → x t = p := fun {t} ht {p} hp hproj ↦ by
    have hmin := hTraj.x_isMinOn ht
    have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦
        η t * (⟪(ContinuousLinearMap.adjoint (fin2DiagScaleCLM 1000)) (y (t - 1)), u⟫_ℝ + u 0) +
          (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) =
        (fun u ↦ η t * (⟪fin2DiagScaleCLM 1000 (y (t - 1)), u⟫_ℝ +
          ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ) + (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) := by
      funext u
      rw [fin2DiagScaleCLM_adjoint 1000,
        show ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ = u 0 by rw [fin2_inner]; simp]
    rw [hfun] at hmin; exact eq_of_isMinOn_linear_prox (hTraj.x_mem t) hp hmin hproj
  have hx_int : ∀ {t : ℕ} (ht : 1 ≤ t) {p : EuclideanSpace ℝ (Fin 2)}, p ∈ X →
      p = xBar (t - 1) - η t • (fin2DiagScaleCLM 1000 (y (t - 1)) + !₂[1, 0]) → x t = p :=
    fun {_} ht {_} hp heq ↦ hx_step ht hp fun u _ ↦ by rw [heq, sub_self, inner_zero_left]
  have hxBar0 : xBar 0 = 0 := hTraj.xBar_zero_eq.trans hx0
  have hη1 : η 1 = 1 / 10 := by rw [hη_eq, adaptiveEta_one]
  have hτ1 : τ 1 = 0 := by rw [hτ_eq, adaptiveTau_one]
  have hx1 : x 1 = !₂[-1 / 10, 0] := hx_int le_rfl (by change -(1 / 10 : ℝ) ≤ -1 / 10 + 0; norm_num)
    (by rw [hxBar0, hy0, hη1]; ext i; fin_cases i <;> simp; norm_num)
  have hxBar1 : xBar 1 = 0 := by rw [hTraj.xBar_eq le_rfl, hxBar0]; simp [acPdhgBeta_def]
  have hy1 : y 1 = !₂[-1 / 10, 0] := by
    rw [hdual 1 le_rfl, hτ1, hx1]; ext i; fin_cases i <;> simp
  have hL1 : localOpNormEst (fin2DiagScaleCLM 1000) (y 0) (y 1) = 1 := by
    rw [show y 0 = !₂[0, 0] by rw [hy0]; ext i; fin_cases i <;> simp, hy1]
    exact localOpNormEst_diagScale_axis0 1000 (by norm_num)
  have hM1 : M 1 = 1 := by simp [M, hL1]
  have hη2 : η 2 = 1 / 12 := by
    rw [hη_eq, adaptiveEta_two, hM1, capByInvFour_def, capByRatioFour_of_ne_zero (by norm_num)]
    norm_num
  have hτ2 : τ 2 = 1 := by rw [hτ_eq, adaptiveTau_two]
  have hx2 : x 2 = !₂[-3 / 40, 0] := hx_int (by norm_num)
    (by change -(1 / 10 : ℝ) ≤ -3 / 40 + 0; norm_num)
    (by rw [hxBar1, hy1, hη2]; ext i; fin_cases i <;> simp; norm_num)
  have hxBar2 : xBar 2 = !₂[-1 / 80, 0] := by
    rw [hTraj.xBar_eq (by norm_num), hxBar1, hx2, acPdhgBeta_of_two_le (1 / 6) le_rfl]
    ext i; fin_cases i <;> simp; norm_num
  have hy2 : y 2 = !₂[-7 / 80, 0] := by
    rw [hdual 2 (by norm_num), hτ2, hx2, hy1]; ext i; fin_cases i <;> simp; norm_num
  have hL2 : localOpNormEst (fin2DiagScaleCLM 1000) (y 1) (y 2) = 1 := by
    rw [hy1, hy2]; exact localOpNormEst_diagScale_axis0 1000 (by norm_num)
  have hM2 : M 2 = 1 := by simp [M, hL2]
  have hη3 : η 3 = 1 / 12 := by
    rw [hη_eq, adaptiveEta_add_three _ _ _ _ _ 0]
    simp only [← hη_eq, ← hτ_eq, hη2, hτ2, hτ1, hM2]
    rw [capByRatioFour_of_ne_zero (by norm_num : (1 : ℝ) ≠ 0)]; norm_num
  have hτ3 : τ 3 = 3 / 2 := by
    rw [hτ_eq, adaptiveTau_add_three _ _ _ _ _ 0]; simp only [← hτ_eq, hτ2]; norm_num
  have hx3 : x 3 = !₂[-17 / 192, 0] := hx_int (by norm_num)
    (by change -(1 / 10 : ℝ) ≤ -17 / 192 + 0; norm_num)
    (by rw [hxBar2, hy2, hη3]; ext i; fin_cases i <;> simp; norm_num)
  have hxBar3 : xBar 3 = !₂[-29 / 1152, 0] := by
    rw [hTraj.xBar_eq (by norm_num), hxBar2, hx3, acPdhgBeta_of_two_le (1 / 6) (by norm_num)]
    ext i; fin_cases i <;> simp; norm_num
  have hy3 : y 3 = !₂[-211 / 2400, 0] := by
    rw [hdual 3 (by norm_num), hτ3, hx3, hy2]; ext i; fin_cases i <;> simp; norm_num
  have hL3 : localOpNormEst (fin2DiagScaleCLM 1000) (y 2) (y 3) = 1 := by
    rw [hy2, hy3]; exact localOpNormEst_diagScale_axis0 1000 (by norm_num)
  have hM3 : M 3 = 1 := by simp [M, hL3]
  have hη4 : η 4 = 1 / 9 := by
    rw [hη_eq, adaptiveEta_add_three _ _ _ _ _ 1]
    simp only [← hη_eq, ← hτ_eq, hη3, hτ3, hτ2, hM3]
    rw [capByRatioFour_of_ne_zero (by norm_num : (1 : ℝ) ≠ 0)]; norm_num
  have hτ4 : τ 4 = 2 := by
    rw [hτ_eq, adaptiveTau_add_three _ _ _ _ _ 1]; simp only [← hτ_eq, hτ3]; norm_num
  have hx4 : x 4 = !₂[-19571 / 172800, 2291 / 172800] := by
    refine hx_step (by norm_num)
      (by change -(1 / 10 : ℝ) ≤ -19571 / 172800 + 2291 / 172800; norm_num) fun u hu ↦ ?_
    have hd : (!₂[-19571 / 172800, 2291 / 172800] : EuclideanSpace ℝ (Fin 2)) -
        (xBar 3 - η 4 • (fin2DiagScaleCLM 1000 (y 3) + !₂[1, 0])) =
        !₂[2291 / 172800, 2291 / 172800] := by
      rw [hxBar3, hy3, hη4]; ext i; fin_cases i <;> simp; norm_num
    rw [hd, fin2_inner]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [show -(1 / 10 : ℝ) ≤ u 0 + u 1 from hu]
  have hy4 : y 4 = !₂[-9991 / 103680, 11455 / 2592] := by
    rw [hdual 4 (by norm_num), hτ4, hx4, hy3]; ext i; fin_cases i <;> simp <;> norm_num
  have hL4 : (500000 : ℝ) ≤ localOpNormEst (fin2DiagScaleCLM 1000) (y 3) (y 4) ^ 2 := by
    rw [localOpNormEst_def, fin2DiagScaleCLM_adjoint 1000, hy3, hy4]
    have hdy : (!₂[-9991 / 103680, 11455 / 2592] : EuclideanSpace ℝ (Fin 2)) - !₂[-211 / 2400, 0] =
        !₂[-4379 / 518400, 11455 / 2592] := by ext i; fin_cases i <;> simp; norm_num
    have hne : (!₂[-4379 / 518400, 11455 / 2592] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      intro h; have h1 : (!₂[-4379 / 518400, 11455 / 2592] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
        rw [h]; rfl
      norm_num at h1
    rw [hdy, div_pow, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hne)), fin2DiagScaleCLM_apply,
      fin2_norm_sq, fin2_norm_sq]; norm_num
  exact ⟨hy0, hx1, hx2, hx3, hx4, hη2, hL1, hL4⟩

/-- Counterexample showing that the unguarded bracketed numerator in the adaptive corollaries of
AC-PDHG, linearly constrained AC-PDHG, AC-ADMM, AC-APDHG, and linearly constrained AC-APDHG can
become strictly negative while the running local operator-norm estimator jumps, strictly
falsifying the unguarded inequalities and making the constraint-violation radicands negative on
a genuine closed convex halfspace problem in `EuclideanSpace ℝ (Fin 2)`. -/
theorem errata_negative_bracket_adaptive_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | -(1 / 10 : ℝ) ≤ x 0 + x 1}
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let W : Set (EuclideanSpace ℝ (Fin 2)) := {(0 : EuclideanSpace ℝ (Fin 2))}
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fin2DiagScaleCLM 1000
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ⟪b, u⟫_ℝ
    let gG : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let μ_d : ℝ := 1; let β₀ : ℝ := 1 / 6; let α : ℝ := 1; let η₁ : ℝ := 1 / 10
    let yStar : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let zStar : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, yStar)
    ∃ (x xBar xTilde w y : ℕ → EuclideanSpace ℝ (Fin 2)) (β η τ τTilde : ℕ → ℝ),
      let lhsQ := primalDualGap f g A (ergodicIterate η x 4, ergodicIterate η y 4) zStar -
        (μ_d / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - zStar.2‖ ^ 2 +
        (μ_d / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - ergodicIterate η y 4‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y 4 - zStar.2‖ ^ 2
      let den := 6 * (4 : ℝ) + α * 4 * (4 - 3)
      let B_paper := ‖x 0 - 0‖ ^ 2 / β₀ +
        (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2
      A ≠ 0 ∧ B ≠ 0 ∧ IsClosed X ∧ ConvexOn ℝ X f ∧ IsSmoothConvexOn X 1 f gradf ∧
      ConvexOn ℝ Y g ∧ ConvexOn ℝ W gG ∧
      IsBilinearSaddlePoint X Y f g A zStar ∧
      IsLinearConstrainedSaddlePoint X f A b 0 yStar ∧
      IsAdmmBilinearSaddlePoint X W f gG A B b 0 0 yStar ∧
      IsAcPdhgTraj X Y f g A 0 μ_d β η τ x xBar y ∧
      IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y ∧
      IsAcAdmmTraj X W f gG A B b μ_d β η τ x xBar w y ∧
      IsAcAdmmAdaptiveParam A μ_d β₀ α η₁ β η τ y ∧
      IsAcApdhgTraj X Y gradf g A 0 μ_d β η τ τTilde x xBar xTilde y ∧
      IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y ∧
      (let M := acApdhgCombinedEst f gradf A μ_d xTilde y;
        η = adaptiveEta μ_d β₀ α η₁ M ∧ τ = adaptiveTau μ_d β₀ α η₁ M ∧
        τTilde = adaptiveTauTilde μ_d β₀ α η₁ M) ∧
      IsAcAadmmTraj X W gradf gG A B b μ_d β η τ τTilde x xBar xTilde w y ∧
      ((12 * acPdhgMaxOpEst A μ_d β₀ η₁ y 4 ^ 2) / (μ_d * den) *
          ((‖x 0 - zStar.1‖ ^ 2 - ‖xBar 5 - zStar.1‖ ^ 2) / β₀ +
            η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) - 1 / η₁) *
              ‖x 1 - x 0‖ ^ 2) < lhsQ) ∧
      ((12 * acPdhgMaxOpEst A μ_d β₀ η₁ y 4 ^ 2) / (μ_d * den) * B_paper <
        f (ergodicIterate η x 4) - f 0) ∧
      ((12 * acPdhgMaxOpEst A μ_d β₀ η₁ y 4 ^ 2) / den * B_paper < 0) ∧
      ((12 * acAdmmMaxOpEst A μ_d β₀ η₁ y 4 ^ 2) / (μ_d * den) *
          (‖x 0 - 0‖ ^ 2 / β₀ +
            η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) - 1 / (2 * η₁)) *
              ‖x 1 - x 0‖ ^ 2) <
        f (ergodicIterate η x 4) + gG (ergodicIterate η w 4) - (f 0 + gG 0)) ∧
      ((12 * acAdmmMaxOpEst A μ_d β₀ η₁ y 4 ^ 2) / den *
          (‖x 0 - 0‖ ^ 2 / β₀ +
            η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) - 1 / (2 * η₁)) *
              ‖x 1 - x 0‖ ^ 2) < 0) ∧
      ((12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y 4) / den *
          ((‖x 0 - zStar.1‖ ^ 2 - ‖xBar 5 - zStar.1‖ ^ 2) / β₀ +
            η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
              5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / η₁) * ‖x 1 - x 0‖ ^ 2) < lhsQ) ∧
      ((12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y 4) / den *
          (‖x 0 - 0‖ ^ 2 / β₀ +
            (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
              5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / (2 * η₁)) *
              ‖x 1 - x 0‖ ^ 2) < f (ergodicIterate η x 4) - f 0) ∧
      ((12 * μ_d * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y 4) / den *
          (‖x 0 - 0‖ ^ 2 / β₀ +
            (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
              5 * η 2 * localSmoothEst f gradf xTilde 1 / 2 - η 2 / (2 * η₁)) *
              ‖x 1 - x 0‖ ^ 2) < 0) ∧
      ((12 * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y 4) / den *
          (‖x 0 - 0‖ ^ 2 / β₀ +
            η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
              5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2) <
        f (ergodicIterate η x 4) + gG (ergodicIterate η w 4) - (f 0 + gG 0)) ∧
      ((12 * μ_d * acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y 4) / den *
          (‖x 0 - 0‖ ^ 2 / β₀ +
            η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) +
              5 * localSmoothEst f gradf xTilde 1 / 2 - 1 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2) < 0) := by
  intro X Y W A B b f gradf g gG μ_d β₀ α η₁ yStar zStar
  have hX_closed : IsClosed X :=
    isClosed_le continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hX_conv : Convex ℝ X := fun u hu v hv p q hp hq hpq ↦ by
    change -(1 / 10 : ℝ) ≤ (p • u + q • v) 0 + (p • u + q • v) 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [show -(1 / 10 : ℝ) ≤ u 0 + u 1 from hu, show -(1 / 10 : ℝ) ≤ v 0 + v 1 from hv]
  have hSmooth : IsSmoothConvexOn X 1 f gradf := isSmoothConvexOn_fin2_coord0 hX_conv
  have hf_lsc : LowerSemicontinuousOn f X :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn.lowerSemicontinuousOn
  have hg_zero : g = fun _ ↦ (0 : ℝ) := by funext u; simp [g, b]
  have hg_conv : ConvexOn ℝ Y g := by rw [hg_zero]; exact convexOn_const 0 convex_univ
  have hg_lsc : LowerSemicontinuousOn g Y := by
    rw [hg_zero]; exact continuousOn_const.lowerSemicontinuousOn
  have hB_ne : B ≠ 0 := by
    intro h; have h1 : B !₂[1, 0] 0 = 0 := by rw [h]; rfl
    simp [B] at h1
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := by
    change -(1 / 10 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 2)) 0 + (0 : EuclideanSpace ℝ (Fin 2)) 1
    norm_num
  have hSaddle : IsBilinearSaddlePoint X Y f g A zStar := by
    refine ⟨h0X, Set.mem_univ _, fun v _ ↦ ?_, fun u _ ↦ ?_⟩
    · simp only [f, g, b, A, zStar, yStar, fin2DiagScaleCLM_apply, fin2_inner, inner_zero_left,
        PiLp.zero_apply, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, le_refl]
    · simp only [f, g, b, A, zStar, yStar, fin2DiagScaleCLM_apply, fin2_inner, inner_zero_left,
        PiLp.zero_apply, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero]
      linarith
  have hAdmmSaddle : IsAdmmBilinearSaddlePoint X W f gG A B b 0 0 yStar := by
    refine ⟨h0X, Set.mem_singleton 0, fun v ↦ ?_, fun u _ v hv ↦ ?_⟩
    · simp only [f, gG, A, B, b, yStar, fin2DiagScaleCLM_apply, ContinuousLinearMap.id_apply,
        fin2_inner, PiLp.zero_apply, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_zero, add_zero, zero_mul, le_refl]
    · rw [Set.mem_singleton_iff.1 hv]
      simp only [f, gG, A, B, b, yStar, fin2DiagScaleCLM_apply, ContinuousLinearMap.id_apply,
        fin2_inner, PiLp.zero_apply, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_zero, add_zero, zero_mul]
      linarith
  obtain ⟨⟨x, xBar, y, η, τ⟩, ⟨hx0, hTraj, hAdapt⟩, _⟩ :=
    acPdhg_existsUnique_adaptive_traj (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
      hX_closed isClosed_univ hSmooth.convexOn hf_lsc hg_conv
      hg_lsc A h0X (Set.mem_univ 0) (by norm_num [μ_d]) (by norm_num [β₀]) one_sixth_le_beta_cap
      (by norm_num [α]) le_rfl (by norm_num [η₁])
  dsimp only at hx0 hTraj hAdapt
  let β : ℕ → ℝ := acPdhgBeta β₀
  let M : ℕ → ℝ := fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d
  have hη_eq : η = adaptiveEta μ_d β₀ α η₁ M := hAdapt.2.2.2.2.2.2.2.2.1
  have hτ_eq : τ = adaptiveTau μ_d β₀ α η₁ M := hAdapt.2.2.2.2.2.2.2.2.2
  have hStep := acPdhgAdaptiveParam_toStepCond hAdapt
  have hτ_nn := hStep.2.2.2.2.2.2.2.1
  have hη_pos := hStep.2.2.2.2.2.2.1
  obtain ⟨hy0, hx1, hx2, hx3, hx4, hη2, hL1, hL4⟩ := err3_rollout_vals hx0 hTraj hAdapt
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let τTilde : ℕ → ℝ := adaptiveTauTilde μ_d β₀ α η₁ M
  let xTilde : ℕ → EuclideanSpace ℝ (Fin 2) := err3XTilde τTilde x
  have hdual : ∀ t ≥ 1, y t = (μ_d + τ t)⁻¹ • (A (x t) + τ t • y (t - 1)) := fun t ht ↦ by
    have hmin := hTraj.y_isMinOn ht; rw [hg_zero] at hmin
    exact (isMinOn_univ_dual_prox_iff (by dsimp only [μ_d]; linarith [hτ_nn t ht])
      (A (x t)) (y (t - 1)) (y t)).1 hmin
  have hAdmmTraj : IsAcAdmmTraj X W f gG A B b μ_d β η τ x xBar w y := by
    refine ⟨hx0 ▸ h0X, hTraj.xBar_zero_eq, Set.mem_singleton 0,
      isMinOn_iff.2 fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu],
      (by rw [hy0, hx0]; ext i; fin_cases i <;> simp [A, B, b, w]), fun t ht ↦
        ⟨hTraj.x_mem t, hTraj.x_isMinOn ht, hTraj.xBar_eq ht, Set.mem_singleton 0,
          isMinOn_iff.2 fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu], ?_⟩⟩
    rw [hdual t ht, add_comm (τ t) μ_d]; simp [B, b, w, add_comm]
  have hAdmmAdapt : IsAcAdmmAdaptiveParam A μ_d β₀ α η₁ β η τ y :=
    ⟨hAdapt.1, hAdapt.2.1, hAdapt.2.2.1, hAdapt.2.2.2.1, hAdapt.2.2.2.2.1, hAdapt.2.2.2.2.2.1,
      hAdapt.2.2.2.2.2.2.1, hAdapt.2.2.2.2.2.2.2.1, hη_eq, hτ_eq⟩
  have hM_ap : acApdhgCombinedEst f gradf A μ_d xTilde y = M := by
    funext s; rw [acApdhgCombinedEst_def, localSmoothEst_const, add_zero]
  have hApTraj : IsAcApdhgTraj X Y gradf g A 0 μ_d β η τ τTilde x xBar xTilde y := by
    refine ⟨hTraj.x_mem 0, hTraj.xBar_zero_eq, rfl, Set.mem_univ _, hTraj.2.1, fun t ht ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    refine ⟨⟨hTraj.x_mem (n + 1), ?_⟩, hTraj.xBar_eq (Nat.le_add_left 1 n), rfl,
      (hTraj.2.2 (n + 1) (Nat.le_add_left 1 n)).2.2⟩
    have hmin := hTraj.x_isMinOn (Nat.le_add_left 1 n)
    have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ η (n + 1) * ⟪(ContinuousLinearMap.adjoint A)
        (y n) + gradf (xTilde n), u⟫_ℝ + (1 / 2) * ‖xBar n - u‖ ^ 2) =
        (fun u ↦ η (n + 1) * (⟪(ContinuousLinearMap.adjoint A) (y n), u⟫_ℝ + f u) +
          (1 / 2) * ‖xBar n - u‖ ^ 2) := by
      funext u; rw [inner_add_left]
      rw [show ⟪gradf (xTilde n), u⟫_ℝ = f u by rw [fin2_inner]; simp [gradf, f]]
    simpa only [Nat.add_sub_cancel, hfun] using hmin
  have hApStep : IsAcApdhgStepCond f gradf A μ_d β₀ β η τ τTilde xTilde y := by
    have hτT : ∀ t ≥ 1, 0 ≤ τTilde t := fun t ht ↦
      div_nonneg (hτ_eq ▸ hτ_nn t ht) (by norm_num [μ_d])
    have h := acApdhg_adaptive_satisfies_stepCond (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
      hSmooth A (by norm_num) (by norm_num) one_sixth_le_beta_cap (by norm_num) le_rfl (by norm_num)
      (hApTraj.xTilde_mem hX_conv hτT) y
    simpa only [hM_ap, ← hη_eq, ← hτ_eq, acApdhgBeta_eq_acPdhgBeta] using h
  have hMax_sq : (500000 : ℝ) ≤ acPdhgMaxOpEst A μ_d β₀ η₁ y 4 ^ 2 := by
    rw [acPdhgMaxOpEst_sq (by norm_num [μ_d]) (by norm_num [β₀]) (by norm_num [η₁])]
    have hle := le_adaptiveMaxEst β₀ η₁ M (i := 4) (t := 4) (by norm_num) le_rfl
    dsimp only [M, μ_d] at hle ⊢; linarith
  have hAdmmMax : acAdmmMaxOpEst A μ_d β₀ η₁ y 4 ^ 2 = acPdhgMaxOpEst A μ_d β₀ η₁ y 4 ^ 2 := by
    rw [acAdmmMaxOpEst_sq (by norm_num [μ_d]) (by norm_num [β₀]) (by norm_num [η₁]),
      acPdhgMaxOpEst_sq (by norm_num [μ_d]) (by norm_num [β₀]) (by norm_num [η₁])]; rfl
  have hApMax : acApdhgMaxEst f gradf A μ_d β₀ η₁ xTilde y 4 =
      acPdhgMaxOpEst A μ_d β₀ η₁ y 4 ^ 2 := by
    rw [acApdhgMaxEst_def, hM_ap,
      acPdhgMaxOpEst_sq (by norm_num [μ_d]) (by norm_num [β₀]) (by norm_num [η₁])]; simp [M, μ_d]
  have hx1_norm : ‖x 1 - x 0‖ ^ 2 = 1 / 100 := by rw [hx1, hx0, sub_zero, fin2_norm_sq]; norm_num
  have hB_paper : ‖x 0 - 0‖ ^ 2 / β₀ +
      (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) - η 2 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2 =
      -(1 / 480) := by rw [hx1_norm, hx0, hη2, hL1]; dsimp only [μ_d, η₁, β₀]; norm_num
  have hB_sharp : (‖x 0 - zStar.1‖ ^ 2 - ‖xBar 5 - zStar.1‖ ^ 2) / β₀ +
      η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) - 1 / η₁) * ‖x 1 - x 0‖ ^ 2 ≤
      -(1 / 160) := by
    dsimp only [zStar]; rw [hx1_norm, hx0, hη2, hL1]
    have hnn : 0 ≤ ‖xBar 5 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / β₀ := by
      dsimp only [β₀]; positivity
    dsimp only [μ_d, η₁, β₀] at hnn ⊢
    simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub, neg_div]; linarith
  have hS4 : 0 < shiftedStepSum η 4 :=
    shiftedStepSum_pos (by norm_num) (fun t ht ↦ hη_pos (t + 1) (by omega))
  have hf_erg_ge : -(1 : ℝ) ≤ f (ergodicIterate η x 4) := by
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    have hsum : -(1 : ℝ) * shiftedStepSum η 4 ≤ ∑ t ∈ Finset.Icc 1 4, η (t + 1) * (x t) 0 := by
      rw [shiftedStepSum_def, Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      have hηt := (hη_pos (t + 1) (by omega)).le
      have hxt : -(1 : ℝ) ≤ (x t) 0 := by
        rw [hIcc] at ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · rw [hx1]; norm_num
        · rcases Finset.mem_insert.1 ht with rfl | ht
          · rw [hx2]; norm_num
          · rcases Finset.mem_insert.1 ht with rfl | ht
            · rw [hx3]; norm_num
            · rw [Finset.mem_singleton.1 ht, hx4]; norm_num
      nlinarith
    have hcoord : f (ergodicIterate η x 4) =
        (shiftedStepSum η 4)⁻¹ * ∑ t ∈ Finset.Icc 1 4, η (t + 1) * (x t) 0 := by
      dsimp only [f]; rw [ergodicIterate_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
    rw [hcoord]
    have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hS4.le)
    rwa [← mul_assoc, mul_comm (shiftedStepSum η 4)⁻¹, mul_assoc,
      inv_mul_cancel₀ hS4.ne', mul_one] at hm
  have hQ_ge : -(1 / 2 : ℝ) ≤
      primalDualGap f g A (ergodicIterate η x 4, ergodicIterate η y 4) zStar -
        (μ_d / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - zStar.2‖ ^ 2 +
        (μ_d / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - ergodicIterate η y 4‖ ^ 2 +
        (μ_d / 2) * ‖dualTildeIterate μ_d η τ y 4 - zStar.2‖ ^ 2 := by
    have hxHat_mem : ergodicIterate η x 4 ∈ X :=
      ergodicIterate_mem hX_conv (fun t ht ↦ (hη_pos (t + 1) (by omega)).le) hS4
        (fun t _ ↦ hTraj.x_mem t)
    have hQ_nn := primalDualGap_nonneg_of_isBilinearSaddlePoint hSaddle
      (z := (ergodicIterate η x 4, ergodicIterate η y 4)) ⟨hxHat_mem, Set.mem_univ _⟩
    have hyN : ‖(0 : EuclideanSpace ℝ (Fin 2)) - zStar.2‖ ^ 2 = 1 := by
      dsimp only [zStar, yStar]; rw [zero_sub, norm_neg, fin2_norm_sq]; norm_num
    rw [hyN]; dsimp only [μ_d]
    have h1 : (0 : ℝ) ≤ (1 / 2) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - ergodicIterate η y 4‖ ^ 2 := by
      positivity
    have h2 : (0 : ℝ) ≤ (1 / 2) * ‖dualTildeIterate 1 η τ y 4 - zStar.2‖ ^ 2 := by positivity
    linarith
  have hcp : 0 < (12 * acPdhgMaxOpEst A μ_d β₀ η₁ y 4 ^ 2) /
      (μ_d * (6 * (4 : ℝ) + α * 4 * (4 - 3))) := by dsimp only [μ_d, α]; linarith
  have hRp : (12 * acPdhgMaxOpEst A μ_d β₀ η₁ y 4 ^ 2) /
      (μ_d * (6 * (4 : ℝ) + α * 4 * (4 - 3))) * (-(1 / 480 : ℝ)) < -400 := by
    dsimp only [μ_d, α]; linarith
  have hRs : (12 * acPdhgMaxOpEst A μ_d β₀ η₁ y 4 ^ 2) /
      (μ_d * (6 * (4 : ℝ) + α * 4 * (4 - 3))) * (-(1 / 160 : ℝ)) < -400 := by
    dsimp only [μ_d, α]; linarith
  have hBa_eq : ‖x 0 - 0‖ ^ 2 / β₀ +
      η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) - 1 / (2 * η₁)) * ‖x 1 - x 0‖ ^ 2 =
      -(1 / 480) := by rw [← hB_paper]; ring
  have hApAdapt :
      let M_ap := acApdhgCombinedEst f gradf A μ_d xTilde y
      η = adaptiveEta μ_d β₀ α η₁ M_ap ∧
      τ = adaptiveTau μ_d β₀ α η₁ M_ap ∧
      τTilde = adaptiveTauTilde μ_d β₀ α η₁ M_ap := by
    rw [hM_ap]; exact ⟨hη_eq, hτ_eq, rfl⟩
  have hAadmmTraj : IsAcAadmmTraj X W gradf gG A B b μ_d β η τ τTilde x xBar xTilde w y :=
    ⟨hAdmmTraj.1, hTraj.xBar_zero_eq, rfl, ⟨hAdmmTraj.2.2.1, hAdmmTraj.2.2.2.1⟩,
      hAdmmTraj.2.2.2.2.1, fun t ht ↦
      ⟨(hApTraj.2.2.2.2.2 t ht).1, hTraj.xBar_eq ht, (hApTraj.2.2.2.2.2 t ht).2.2.1,
        ⟨(hAdmmTraj.2.2.2.2.2 t ht).2.2.2.1, (hAdmmTraj.2.2.2.2.2 t ht).2.2.2.2.1⟩,
        (hAdmmTraj.2.2.2.2.2 t ht).2.2.2.2.2⟩⟩
  refine ⟨x, xBar, xTilde, w, y, β, η, τ, τTilde, fin2DiagScaleCLM_ne_zero 1000, hB_ne,
    hX_closed, hSmooth.convexOn, hSmooth, hg_conv, convexOn_const 0 (convex_singleton 0), hSaddle,
    (isLinearConstrainedSaddlePoint_iff_isBilinearSaddlePoint).2 hSaddle, hAdmmSaddle, hTraj,
    hAdapt, hAdmmTraj, hAdmmAdapt, hApTraj, hApStep, hApAdapt, hAadmmTraj, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hB_sharp hcp.le]
  · rw [hB_paper]; change _ < f (ergodicIterate η x 4) - (0 : EuclideanSpace ℝ (Fin 2)) 0
    simp; linarith
  · rw [hB_paper]; dsimp only [μ_d, α] at hRp ⊢; linarith
  · rw [hAdmmMax, hBa_eq]; change _ < f (ergodicIterate η x 4) + 0 -
      ((0 : EuclideanSpace ℝ (Fin 2)) 0 + 0); simp; linarith
  · rw [hAdmmMax, hBa_eq]; dsimp only [μ_d, α] at hRp ⊢; linarith
  · rw [hApMax, localSmoothEst_const]
    have h1 := mul_le_mul_of_nonneg_left (show (‖x 0 - zStar.1‖ ^ 2 - ‖xBar 5 - zStar.1‖ ^ 2) / β₀ +
      η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) + 5 * 0 / 2 - 1 / η₁) *
        ‖x 1 - x 0‖ ^ 2 ≤ -(1 / 160) by simpa using hB_sharp) hcp.le
    dsimp only [μ_d, α] at h1 hRs ⊢; linarith
  · rw [hApMax, localSmoothEst_const, show ‖x 0 - 0‖ ^ 2 / β₀ +
      (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) + 5 * η 2 * 0 / 2 - η 2 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2 = -(1 / 480) by simpa using hB_paper]
    dsimp only [μ_d, α] at hRp ⊢
    change _ < f (ergodicIterate η x 4) - (0 : EuclideanSpace ℝ (Fin 2)) 0; simp; linarith
  · rw [hApMax, localSmoothEst_const, show ‖x 0 - 0‖ ^ 2 / β₀ +
      (5 * η 2 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) + 5 * η 2 * 0 / 2 - η 2 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2 = -(1 / 480) by simpa using hB_paper]
    dsimp only [μ_d, α] at hRp ⊢; linarith
  · rw [hApMax, localSmoothEst_const, show ‖x 0 - 0‖ ^ 2 / β₀ +
      η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) + 5 * 0 / 2 - 1 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2 = -(1 / 480) by simpa using hBa_eq]
    dsimp only [μ_d, α] at hRp ⊢
    change _ < f (ergodicIterate η x 4) + 0 - ((0 : EuclideanSpace ℝ (Fin 2)) 0 + 0)
    simp; linarith
  · rw [hApMax, localSmoothEst_const, show ‖x 0 - 0‖ ^ 2 / β₀ +
      η 2 * (5 * localOpNormEst A (y 0) (y 1) ^ 2 / (2 * μ_d) + 5 * 0 / 2 - 1 / (2 * η₁)) *
        ‖x 1 - x 0‖ ^ 2 = -(1 / 480) by simpa using hBa_eq]
    dsimp only [μ_d, α] at hRp ⊢; linarith

end Erratum3

/-! ### 5. Erratum 4: Unbounded-Domain Primal Perturbation `\delta_{x,k}` -/

section Erratum4

private noncomputable def err4XTilde (τTilde : ℕ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n + 1 => (1 + τTilde (n + 1))⁻¹ * (x (n + 1) + τTilde (n + 1) * err4XTilde τTilde x n)

/-- Counterexample showing that the literal unbounded-domain primal perturbation
`\delta_{x,k}^{\mathrm{lit}}` (and even its sign-and-`1/\beta` adjusted upper-bound variant)
makes the perturbed gap function unbounded above over `ℝ × ℝ` on a genuine bilinear saddle-point
problem with `A = id`, saddle point `(0, -1)`, and initial condition
`5 * L_{A,1}^2 * η₁ ≤ 2 * μ_d`, whereas the exact repaired perturbation `acPdhgPerturbX` satisfies
the uniform bound over all `z ∈ ℝ × ℝ`. -/
theorem errata_unbounded_perturb_counterexample :
    let X : Set ℝ := Set.univ; let Y : Set ℝ := Set.univ
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun x ↦ x; let gradf : ℝ → ℝ := fun _ ↦ 1; let g : ℝ → ℝ := fun _ ↦ 0
    let μ_d : ℝ := 1; let β₀ : ℝ := 1 / 6; let α : ℝ := 1; let η₁ : ℝ := 1 / 10
    let zStar : ℝ × ℝ := (0, -1)
    ∃ (x xBar xTilde y : ℕ → ℝ) (β η τ τTilde : ℕ → ℝ),
      A ≠ 0 ∧ ConvexOn ℝ X f ∧ IsSmoothConvexOn X 1 f gradf ∧ ConvexOn ℝ Y g ∧
      IsBilinearSaddlePoint X Y f g A zStar ∧
      IsAcPdhgTraj X Y f g A 0 μ_d β η τ x xBar y ∧
      IsAcPdhgAdaptiveParam A μ_d β₀ α η₁ β η τ y ∧
      IsAcApdhgTraj X Y gradf g A 0 μ_d β η τ τTilde x xBar xTilde y ∧
      5 * localOpNormEst A (y 0) (y 1) ^ 2 * η₁ ≤ 2 * μ_d ∧
      (let δ_lit : ℝ := (24 * acPdhgMaxOpEst A μ_d β₀ η₁ y 2 ^ 2) /
          (μ_d * (6 * 2 + α * 2 * (2 - 3))) • (xBar 3 - x 0)
        let rhs : ℝ := (12 * acPdhgMaxOpEst A μ_d β₀ η₁ y 2 ^ 2) /
          (β₀ * μ_d * (6 * 2 + α * 2 * (2 - 3))) * ‖x 0‖ ^ 2 + (μ_d / 2) * ‖(0 : ℝ)‖ ^ 2
        (∀ M : ℝ, ∃ z ∈ X ×ˢ Y,
          M < primalDualGap f g A (ergodicIterate η x 2, ergodicIterate η y 2) z +
            ⟪δ_lit, z.1⟫_ℝ + ⟪acPdhgPerturbY μ_d η τ 0 y 2, z.2⟫_ℝ) ∧
        ∃ z ∈ X ×ˢ Y,
          rhs < primalDualGap f g A (ergodicIterate η x 2, ergodicIterate η y 2) z +
            ⟪δ_lit, z.1⟫_ℝ + ⟪acPdhgPerturbY μ_d η τ 0 y 2, z.2⟫_ℝ) ∧
      (let δ_adj : ℝ := (24 * acPdhgMaxOpEst A μ_d β₀ η₁ y 2 ^ 2) /
          (β₀ * μ_d * (6 * 2 + α * 2 * (2 - 3))) • (x 0 - xBar 3)
        ∀ M : ℝ, ∃ z ∈ X ×ˢ Y,
          M < primalDualGap f g A (ergodicIterate η x 2, ergodicIterate η y 2) z +
            ⟪δ_adj, z.1⟫_ℝ + ⟪acPdhgPerturbY μ_d η τ 0 y 2, z.2⟫_ℝ) ∧
      ∀ z ∈ X ×ˢ Y,
        primalDualGap f g A (ergodicIterate η x 2, ergodicIterate η y 2) z +
            ⟪acPdhgPerturbX β₀ η x xBar 2, z.1⟫_ℝ +
            ⟪acPdhgPerturbY μ_d η τ 0 y 2, z.2⟫_ℝ ≤
          (12 * acPdhgMaxOpEst A μ_d β₀ η₁ y 2 ^ 2) /
            (β₀ * μ_d * (6 * 2 + α * 2 * (2 - 3))) * ‖x 0‖ ^ 2 + (μ_d / 2) * ‖(0 : ℝ)‖ ^ 2 := by
  intro X Y A f gradf g μ_d β₀ α η₁ zStar
  have hSmooth : IsSmoothConvexOn X 1 f gradf := by
    refine ⟨convex_univ, zero_lt_one, fun u _ v _ ↦ ?_⟩
    simp only [f, gradf, RCLike.inner_apply, conj_trivial, mul_one, sub_self, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_div]
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / 2 * ‖u - v‖ ^ 2 by positivity]⟩
  have hg_conv : ConvexOn ℝ Y g := convexOn_const 0 convex_univ
  have hSaddle : IsBilinearSaddlePoint X Y f g A zStar :=
    ⟨Set.mem_univ _, Set.mem_univ _, fun v _ ↦ by simp [f, g, A, zStar],
      fun u _ ↦ by simp [f, g, A, zStar]⟩
  obtain ⟨⟨x, xBar, y, η, τ⟩, ⟨hx0, hTraj, hAdapt⟩, _⟩ :=
    acPdhg_existsUnique_adaptive_traj (μ_d := μ_d) (β₀ := β₀) (α := α) (η₁ := η₁)
      isClosed_univ isClosed_univ hSmooth.convexOn
      continuous_id.continuousOn.lowerSemicontinuousOn hg_conv
      continuousOn_const.lowerSemicontinuousOn A (Set.mem_univ 0) (Set.mem_univ 0)
      (by norm_num [μ_d]) (by norm_num [β₀]) one_sixth_le_beta_cap (by norm_num [α]) le_rfl
      (by norm_num [η₁])
  dsimp only at hx0 hTraj hAdapt
  let β : ℕ → ℝ := acPdhgBeta β₀
  let M : ℕ → ℝ := fun s ↦ (localOpNormEst A (y (s - 1)) (y s)) ^ 2 / μ_d
  let τTilde : ℕ → ℝ := adaptiveTauTilde μ_d β₀ α η₁ M
  let xTilde : ℕ → ℝ := err4XTilde τTilde x
  have hη_eq : η = adaptiveEta μ_d β₀ α η₁ M := hAdapt.2.2.2.2.2.2.2.2.1
  have hτ_eq : τ = adaptiveTau μ_d β₀ α η₁ M := hAdapt.2.2.2.2.2.2.2.2.2
  have hτ_nn := (acPdhgAdaptiveParam_toStepCond hAdapt).2.2.2.2.2.2.2.1
  have hApTraj : IsAcApdhgTraj X Y gradf g A 0 μ_d β η τ τTilde x xBar xTilde y := by
    refine ⟨Set.mem_univ _, hTraj.xBar_zero_eq, rfl, Set.mem_univ _, hTraj.2.1, fun t ht ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    refine ⟨⟨Set.mem_univ _, ?_⟩, hTraj.xBar_eq (Nat.le_add_left 1 n), rfl,
      (hTraj.2.2 (n + 1) (Nat.le_add_left 1 n)).2.2⟩
    have hmin := hTraj.x_isMinOn (Nat.le_add_left 1 n)
    have hfun : (fun u : ℝ ↦ η (n + 1) * ⟪(ContinuousLinearMap.adjoint A) (y n) +
        gradf (xTilde n), u⟫_ℝ + (1 / 2) * ‖xBar n - u‖ ^ 2) =
        (fun u : ℝ ↦ η (n + 1) * (⟪(ContinuousLinearMap.adjoint A) (y n), u⟫_ℝ + f u) +
          (1 / 2) * ‖xBar n - u‖ ^ 2) := by funext u; simp [gradf, f, mul_add]
    simpa only [Nat.add_sub_cancel, hfun] using hmin
  have hx_eq : ∀ t ≥ 1, x t = xBar (t - 1) - η t * (y (t - 1) + 1) := fun t ht ↦ by
    have hmin := hTraj.x_isMinOn ht
    have hfun : (fun u : ℝ ↦ η t * (⟪(ContinuousLinearMap.adjoint A) (y (t - 1)), u⟫_ℝ + f u) +
        (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) =
        (fun u : ℝ ↦ η t * (⟪y (t - 1), u⟫_ℝ + ⟪(1 : ℝ), u⟫_ℝ) +
          (1 / 2) * ‖xBar (t - 1) - u‖ ^ 2) := by funext u; rw [adjoint_id_real]; simp [f]
    rw [hfun] at hmin
    exact eq_of_isMinOn_linear_prox (Set.mem_univ _) (Set.mem_univ _) hmin (fun u _ ↦ by simp)
  have hy_eq : ∀ t ≥ 1, y t = (μ_d + τ t)⁻¹ * (x t + τ t * y (t - 1)) := fun t ht ↦ by
    have h := (isMinOn_univ_dual_prox_iff (by dsimp only [μ_d]; linarith [hτ_nn t ht])
      (A (x t)) (y (t - 1)) (y t)).1 (hTraj.y_isMinOn ht)
    simpa [A] using h
  have hy0 : y 0 = 0 := by
    have hmin := hTraj.y_zero_isMinOn
    have hmin' : IsMinOn (fun u : ℝ ↦ ⟪-(0 : ℝ), u⟫_ℝ + (0 : ℝ) + (μ_d / 2) * ‖(0 : ℝ) - u‖ ^ 2 +
        ((0 : ℝ) / 2) * ‖(0 : ℝ) - u‖ ^ 2) Set.univ (y 0) := by
      simpa only [hx0, map_zero, g, zero_div, zero_mul, add_zero] using hmin
    simpa using (isMinOn_univ_dual_prox_iff (by norm_num [μ_d]) (0 : ℝ) 0 (y 0)).1 hmin'
  have hxBar0 : xBar 0 = 0 := hTraj.xBar_zero_eq.trans hx0
  have hη1 : η 1 = 1 / 10 := by rw [hη_eq, adaptiveEta_one]
  have hτ1 : τ 1 = 0 := by rw [hτ_eq, adaptiveTau_one]
  have hx1 : x 1 = -1 / 10 := by rw [hx_eq 1 le_rfl, hxBar0, hy0, hη1]; norm_num
  have hxBar1 : xBar 1 = 0 := by rw [hTraj.xBar_eq le_rfl, hxBar0]; simp [acPdhgBeta_def]
  have hy1 : y 1 = -1 / 10 := by rw [hy_eq 1 le_rfl, hτ1, hx1]; norm_num [μ_d]
  have hL1 : localOpNormEst A (y 0) (y 1) = 1 := by
    rw [hy0, hy1]; exact localOpNormEst_id_real (by norm_num)
  have hM1 : M 1 = 1 := by simp [M, hL1, μ_d]
  have hη2 : η 2 = 1 / 12 := by
    rw [hη_eq, adaptiveEta_two, hM1, capByInvFour_def, capByRatioFour_of_ne_zero (by norm_num)]
    norm_num [β₀, η₁]
  have hτ2 : τ 2 = 1 := by rw [hτ_eq, adaptiveTau_two]
  have hx2 : x 2 = -3 / 40 := by rw [hx_eq 2 (by norm_num), hxBar1, hy1, hη2]; norm_num
  have hxBar2 : xBar 2 = -1 / 80 := by
    rw [hTraj.xBar_eq (by norm_num), hxBar1, hx2, acPdhgBeta_of_two_le β₀ le_rfl]; norm_num [β₀]
  have hy2 : y 2 = -7 / 80 := by rw [hy_eq 2 (by norm_num), hτ2, hx2, hy1]; norm_num [μ_d]
  have hL2 : localOpNormEst A (y 1) (y 2) = 1 := by
    rw [hy1, hy2]; exact localOpNormEst_id_real (by norm_num)
  have hM2 : M 2 = 1 := by simp [M, hL2, μ_d]
  have hη3 : η 3 = 1 / 12 := by
    rw [hη_eq, adaptiveEta_add_three _ _ _ _ _ 0]
    simp only [← hη_eq, ← hτ_eq, hη2, hτ2, hτ1, hM2]
    rw [capByRatioFour_of_ne_zero (by norm_num : (1 : ℝ) ≠ 0)]; norm_num [μ_d]
  have hx3 : x 3 = -17 / 192 := by rw [hx_eq 3 (by norm_num), hxBar2, hy2, hη3]; norm_num
  have hxBar3 : xBar 3 = -29 / 1152 := by
    rw [hTraj.xBar_eq (by norm_num), hxBar2, hx3, acPdhgBeta_of_two_le β₀ (by norm_num)]
    norm_num [β₀]
  have hS2 : shiftedStepSum η 2 = 1 / 6 := by
    rw [shiftedStepSum_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num),
      hη2, hη3]; norm_num
  have hxHat2 : ergodicIterate η x 2 = -7 / 80 := by
    rw [ergodicIterate_def, hS2, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by norm_num), hη2, hη3, hx1, hx2]; norm_num
  have hyHat2 : ergodicIterate η y 2 = -3 / 32 := by
    rw [ergodicIterate_def, hS2, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by norm_num), hη2, hη3, hy1, hy2]; norm_num
  have hMax2 : acPdhgMaxOpEst A μ_d β₀ η₁ y 2 ^ 2 = 3 := by
    rw [acPdhgMaxOpEst_sq (by norm_num [μ_d]) (by norm_num [β₀]) (by norm_num [η₁]),
      adaptiveMaxEst_succ, adaptiveMaxEst_succ, adaptiveMaxEst_zero]
    change μ_d * max (max (1 / (4 * (1 - β₀) * η₁)) (M 1)) (M 2) = 3
    rw [hM1, hM2]; norm_num [μ_d, β₀, η₁]
  have hInit : 5 * localOpNormEst A (y 0) (y 1) ^ 2 * η₁ ≤ 2 * μ_d := by
    rw [hL1]; norm_num [η₁, μ_d]
  have hQ : ∀ xv : ℝ, primalDualGap f g A (ergodicIterate η x 2, ergodicIterate η y 2) (xv, 0) =
      -(7 / 80) - (29 / 32) * xv := fun xv ↦ by
    rw [hxHat2, hyHat2, primalDualGap_mk]; dsimp only [f, g, A]; simp; ring
  refine ⟨x, xBar, xTilde, y, β, η, τ, τTilde, id_real_ne_zero, hSmooth.convexOn, hSmooth, hg_conv,
    hSaddle, hTraj, hAdapt, hApTraj, hInit, ?_, ?_, fun z hz ↦
      acPdhg_unbounded_perturbed_gap_bound hTraj hSmooth.convexOn hg_conv hAdapt hInit
        (by norm_num) hz⟩
  · dsimp only; rw [hMax2, hxBar3, hx0]
    refine ⟨fun B ↦ ⟨(-(abs B + 1), 0), ⟨Set.mem_univ _, Set.mem_univ _⟩, ?_⟩,
      ⟨(-1, 0), ⟨Set.mem_univ _, Set.mem_univ _⟩, ?_⟩⟩
    · rw [hQ, inner_zero_right, add_zero]; simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      dsimp only [μ_d, α]; linarith [le_abs_self B, abs_nonneg B]
    · rw [hQ, inner_zero_right, add_zero]; simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      dsimp only [β₀, μ_d, α]; norm_num
  · dsimp only; rw [hMax2, hxBar3, hx0]; intro B
    refine ⟨(6 * (abs B + 1), 0), ⟨Set.mem_univ _, Set.mem_univ _⟩, ?_⟩
    rw [hQ, inner_zero_right, add_zero]; simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    dsimp only [β₀, μ_d, α]; linarith [le_abs_self B, abs_nonneg B]

end Erratum4

end Papers.arxiv_2410_01979
