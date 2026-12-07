module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.SmoothingExistence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Smoothing Approximation Error Bounds and Linearization Counterexample

Uniform quantitative error estimate between the smoothing root $(y_r^\rho(x), s_r^\rho(x))$ and
the lower-level KKT solution $(y(x), u(x))$ on a shrunk neighborhood (Theorem 3.3, repaired with
the $\sqrt{m}$ factor from Lemma 3.2 and proved via exact chordal intermediate dual points avoiding
singular linearization at biactive indices), together with an explicit strongly regular
counterexample refuting the $o(\cdot)$ Taylor-remainder step as $r \to 0^+$.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.norm_sub_root_le_of_norm_sbalMapC`: sharp local
  stability bound $\|(y_1, s_1) - (y_0, s_0)\| \le 2\mu \|C^{r,\rho}(x, y_1, s_1)\|$ around any
  smoothing root $(y_0, s_0)$ in a shrunk neighborhood.
- `Papers.arxiv_2408_09661.BilevelProblem.norm_smoothing_sol_sub_kkt_sol_le`: Theorem 3.3
  (repaired with $(\sqrt{m} + m C / \rho)\sqrt{r\rho}$ on a shrunk neighborhood).
- `Papers.arxiv_2408_09661.exists_counterexample_thm_3_3_taylor`: explicit strongly regular
  counterexample showing the Taylor linearization remainder of $C^{r,\rho}$ at $(y_r^\rho,
  s_r^\rho)$ is not $o(\|(y, u) - (y_r^\rho, s_r^\rho)\|)$ as $r \to 0^+$ when $\rho \ne 1$.

## Source correspondence

- `arXiv:2408.09661v2`, Section 3.2 (`\label{err}`, lines 1896-1921).

## Formalization Notes

- In `arXiv:2408.09661v2`, Theorem 3.3 (`\label{err}`, lines 1896-1921), the factor
  $(1 + m C / \rho)$ inherits the missing $\sqrt{m}$ from Lemma 3.2, the claim is stated on the
  unshrunk Theorem 3.1 radius $\delta$, and the proof invokes a Taylor expansion of $C^{r,\rho}$
  at $(y_r^\rho(x), s_r^\rho(x))$ whose remainder fails to be $o(\|(y, u) - (y_r^\rho, s_r^\rho)\|)$
  as $r \to 0^+$ at biactive indices when $\rho \ne 1$ (`exists_counterexample_thm_3_3_taylor`).
  Using exact chordal intermediate multipliers (`norm_sub_root_le_of_norm_sbalMapC`) yields the
  repaired bound `norm_smoothing_sol_sub_kkt_sol_le` on a shrunk neighborhood under standard Lean
  axioms.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev YS (l m : ℕ) := WithLp 2 (Euc l × Euc m)
private noncomputable abbrev ep {n : ℕ} (i : Fin n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma lpInj {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma lpNormLe {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

private lemma norm_euc_le_sqrt_mul {n : ℕ} {v : Euc n} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i : Fin n, |v i| ≤ B) : ‖v‖ ≤ Real.sqrt n * B := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (Finset.sum_le_sum fun i _ ↦ by
    simp only [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2).trans_eq
    (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

namespace BilevelProblem

variable {d l m p q : ℕ}

/-! ### Section 1: Chordal Multiplier Algebraic Identity and Stability Bound -/

private noncomputable def radS (c t : ℝ) : ℝ := Real.sqrt (t ^ 2 + c)

private lemma abs_lt_radS {c : ℝ} (hc : 0 < c) (t : ℝ) : |t| < radS c t := by
  rw [radS, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)

private lemma radS_sub_radS {c : ℝ} (hc : 0 < c) (t₁ t₀ : ℝ) :
    radS c t₁ - radS c t₀ = ((t₁ + t₀) / (radS c t₁ + radS c t₀)) * (t₁ - t₀) := by
  have h0 : 0 < radS c t₀ := (abs_nonneg t₀).trans_lt (abs_lt_radS hc t₀)
  have h1 : 0 < radS c t₁ := (abs_nonneg t₁).trans_lt (abs_lt_radS hc t₁)
  have hsum : radS c t₁ + radS c t₀ ≠ 0 := by linarith
  have hsq : radS c t₁ ^ 2 - radS c t₀ ^ 2 = (t₁ + t₀) * (t₁ - t₀) := by
    rw [radS, radS, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  field_simp [hsum]; nlinarith

private lemma kappa_half_lip {c : ℝ} (hc : 0 < c) (t₁ t₀ : ℝ) :
    |(1 / 2 : ℝ) * (radS c t₁ + t₁) - (1 / 2 : ℝ) * (radS c t₀ + t₀)| ≤ |t₁ - t₀| := by
  have h0 : 0 < radS c t₀ := (abs_nonneg t₀).trans_lt (abs_lt_radS hc t₀)
  have h1 : 0 < radS c t₁ := (abs_nonneg t₁).trans_lt (abs_lt_radS hc t₁)
  have hden : 0 < radS c t₁ + radS c t₀ := by linarith
  have hrat : |1 + (t₁ + t₀) / (radS c t₁ + radS c t₀)| ≤ 2 := by
    have ha : |t₁ + t₀| ≤ radS c t₁ + radS c t₀ :=
      (abs_add_le t₁ t₀).trans (add_le_add (abs_lt_radS hc t₁).le (abs_lt_radS hc t₀).le)
    have hdiv : |(t₁ + t₀) / (radS c t₁ + radS c t₀)| ≤ 1 := by
      rw [abs_div, abs_of_pos hden, div_le_one hden]; exact ha
    exact (abs_add_le 1 _).trans (by norm_num; linarith)
  have heq : (1 / 2 : ℝ) * (radS c t₁ + t₁) - (1 / 2 : ℝ) * (radS c t₀ + t₀) =
      (1 / 2 : ℝ) * (1 + (t₁ + t₀) / (radS c t₁ + radS c t₀)) * (t₁ - t₀) := by
    rw [show (1 / 2 : ℝ) * (radS c t₁ + t₁) - (1 / 2 : ℝ) * (radS c t₀ + t₀) =
      (1 / 2 : ℝ) * ((radS c t₁ - radS c t₀) + (t₁ - t₀)) by ring, radS_sub_radS hc t₁ t₀]
    ring
  rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [abs_nonneg (t₁ - t₀)]

private lemma ratio_strictMono_nonneg {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a < b) :
    a / radS c a < b / radS c b := by
  have hsa : 0 < radS c a := (abs_nonneg a).trans_lt (abs_lt_radS hc a)
  have hsb : 0 < radS c b := (abs_nonneg b).trans_lt (abs_lt_radS hc b)
  rw [div_lt_div_iff₀ hsa hsb,
    ← sq_lt_sq₀ (mul_nonneg ha hsb.le) (mul_nonneg (ha.trans hab.le) hsa.le)]
  rw [mul_pow, mul_pow, radS, radS, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [sq_lt_sq' (by linarith) hab]

private lemma ratio_strictMono {c : ℝ} (hc : 0 < c) :
    StrictMono (fun t : ℝ ↦ t / radS c t) := fun a b hab ↦ by
  have hsa : 0 < radS c a := (abs_nonneg a).trans_lt (abs_lt_radS hc a)
  have hsb : 0 < radS c b := (abs_nonneg b).trans_lt (abs_lt_radS hc b)
  rcases le_or_gt 0 a with ha | ha
  · exact ratio_strictMono_nonneg hc ha hab
  · rcases le_or_gt 0 b with hb | hb
    · exact (div_neg_of_neg_of_pos ha hsa).trans_le (div_nonneg hb hsb.le)
    · have h := ratio_strictMono_nonneg hc (by linarith : 0 ≤ -b) (by linarith : -b < -a)
      have hrad : ∀ t : ℝ, radS c (-t) = radS c t := fun t ↦ by simp [radS]
      rw [hrad, hrad, neg_div, neg_div] at h; linarith

private lemma exists_chord_t {c : ℝ} (hc : 0 < c) (t₁ t₀ : ℝ) :
    let θ := (1 / 2 : ℝ) * (1 - (t₁ + t₀) / (radS c t₁ + radS c t₀))
    0 < θ ∧ θ < 1 ∧ ∃ tStar : ℝ,
      min t₀ t₁ ≤ tStar ∧ tStar ≤ max t₀ t₁ ∧
      (1 / 2 : ℝ) * (1 - tStar / radS c tStar) = θ := by
  intro θ
  have h0 : 0 < radS c t₀ := (abs_nonneg t₀).trans_lt (abs_lt_radS hc t₀)
  have h1 : 0 < radS c t₁ := (abs_nonneg t₁).trans_lt (abs_lt_radS hc t₁)
  have hden : 0 < radS c t₁ + radS c t₀ := by linarith
  have hsum_lt : |t₁ + t₀| < radS c t₁ + radS c t₀ :=
    (abs_add_le t₁ t₀).trans_lt (add_lt_add (abs_lt_radS hc t₁) (abs_lt_radS hc t₀))
  have hratio : |(t₁ + t₀) / (radS c t₁ + radS c t₀)| < 1 := by
    rw [abs_div, abs_of_pos hden, div_lt_one hden]; exact hsum_lt
  have hθ0 : 0 < θ := by dsimp [θ]; linarith [(abs_lt.mp hratio).2]
  have hθ1 : θ < 1 := by dsimp [θ]; linarith [(abs_lt.mp hratio).1]
  let tStar := (1 / 2 - θ) * Real.sqrt c / Real.sqrt (θ * (1 - θ))
  have hp : 0 < θ * (1 - θ) := mul_pos hθ0 (by linarith)
  have hsq_id : (1 / 2 - θ) ^ 2 + θ * (1 - θ) = 1 / 4 := by ring
  have hSstar : radS c tStar = Real.sqrt c / (2 * Real.sqrt (θ * (1 - θ))) := by
    rw [radS, show tStar ^ 2 + c = c / (4 * (θ * (1 - θ))) by
      dsimp [tStar]; rw [div_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hp.le]
      field_simp [hp.ne']; linarith [hsq_id]]
    rw [Real.sqrt_div hc.le, show (4 : ℝ) * (θ * (1 - θ)) = 2 ^ 2 * (θ * (1 - θ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hrat_star : tStar / radS c tStar = 1 - 2 * θ := by
    rw [hSstar]; dsimp [tStar]
    have hs1 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hs2 : Real.sqrt (θ * (1 - θ)) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp [hs1, hs2]
  have hθ_eq : (1 / 2 : ℝ) * (1 - tStar / radS c tStar) = θ := by rw [hrat_star]; ring
  have hrat_eq : tStar / radS c tStar = (t₁ + t₀) / (radS c t₁ + radS c t₀) := by
    rw [hrat_star]; dsimp [θ]; ring
  have hmono_t : ∀ a b : ℝ, a / radS c a ≤ b / radS c b → a ≤ b := by
    intro a b hab; by_contra hba; push Not at hba
    have hlt := ratio_strictMono hc hba; linarith
  have hmin_le : min t₀ t₁ / radS c (min t₀ t₁) ≤ tStar / radS c tStar := by
    rw [hrat_eq]
    have hA := (le_div_iff₀ h0).mp ((ratio_strictMono hc).monotone (min_le_left t₀ t₁))
    have hB := (le_div_iff₀ h1).mp ((ratio_strictMono hc).monotone (min_le_right t₀ t₁))
    rw [le_div_iff₀ hden]; nlinarith
  have hle_max : tStar / radS c tStar ≤ max t₀ t₁ / radS c (max t₀ t₁) := by
    rw [hrat_eq]
    have hA := (div_le_iff₀ h0).mp ((ratio_strictMono hc).monotone (le_max_left t₀ t₁))
    have hB := (div_le_iff₀ h1).mp ((ratio_strictMono hc).monotone (le_max_right t₀ t₁))
    rw [div_le_iff₀ hden]; nlinarith
  exact ⟨hθ0, hθ1, tStar, hmono_t _ _ hmin_le, hmono_t _ _ hle_max, hθ_eq⟩

private lemma adj_lowerIneq_eq_sum (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) (x : Euc d) (y : Euc l) (u : Euc m) :
    (fderiv ℝ (P.lowerIneq x) y).adjoint u =
      ∑ i : Fin m, u i • ∇ (fun y' ↦ P.lowerIneq x y' i) y := by
  have hd : DifferentiableAt ℝ (P.lowerIneq x) y := by
    have h2 := (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.differentiable (by norm_num)
      (WithLp.toLp 2 (x, y))
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
    have hline : DifferentiableAt ℝ (fun y' : Euc l ↦ e (x, y')) y :=
      e.differentiableAt.comp y ((differentiableAt_const x).prodMk differentiableAt_id)
    exact (h2.comp y hline).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine ext_inner_right ℝ fun dy ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := ((ep i).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  have hi' : (fderiv ℝ (fun y' ↦ P.lowerIneq x y' i) y) dy = (fderiv ℝ (P.lowerIneq x) y dy) i :=
    congr_arg (· dy) hi
  rw [real_inner_smul_left, inner_gradient_left, hi', RCLike.inner_apply, conj_trivial, mul_comm]

private lemma diffAt_lowerObj_y (P : BilevelProblem d l m p q) (hsmooth : P.HasStandingSmoothness)
    (x : Euc d) (y : Euc l) : DifferentiableAt ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y := by
  have h1 := ((P.contDiff_grad_lowerObj_sm hsmooth).differentiable one_ne_zero
    (WithLp.toLp 2 (x, y))).hasFDerivAt
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  exact (h1.comp y (e.hasFDerivAt.comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)))).differentiableAt

private lemma diffAt_grad_lowerIneq_y (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) (i : Fin m) (x : Euc d) (y : Euc l) :
    DifferentiableAt ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y := by
  have h1 := ((P.contDiff_grad_lowerIneq_sm hsmooth i).differentiable one_ne_zero
    (WithLp.toLp 2 (x, y))).hasFDerivAt
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  exact (h1.comp y (e.hasFDerivAt.comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)))).differentiableAt

private lemma diffAt_lowerIneq_y (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) (x : Euc d) (y : Euc l) :
    DifferentiableAt ℝ (P.lowerIneq x) y := by
  have h1 := ((P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.differentiable (by norm_num)
    (WithLp.toLp 2 (x, y))).hasFDerivAt
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  exact (h1.comp y (e.hasFDerivAt.comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)))).differentiableAt

private lemma norm_sub_fderiv_le_of_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F} {L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ z : E, DifferentiableAt ℝ Φ z)
    (hlip : ∀ z₁ z₂ : E, ‖fderiv ℝ Φ z₁ - fderiv ℝ Φ z₂‖ ≤ L * ‖z₁ - z₂‖) (y₀ y₁ : E) :
    ‖Φ y₁ - Φ y₀ - fderiv ℝ Φ y₀ (y₁ - y₀)‖ ≤ L * ‖y₁ - y₀‖ ^ 2 := by
  let L₀ := fderiv ℝ Φ y₀
  let Ψ : E → F := fun y ↦ Φ y - L₀ y
  have hmv := (convex_closedBall y₀ ‖y₁ - y₀‖).norm_image_sub_le_of_norm_fderiv_le (f := Ψ)
    (fun z _ ↦ (hdiff z).sub L₀.differentiableAt)
    (fun z hz ↦ by
      rw [show fderiv ℝ Ψ z = fderiv ℝ Φ z - fderiv ℝ (fun y ↦ L₀ y) z from
        fderiv_fun_sub (hdiff z) L₀.differentiableAt, L₀.fderiv]
      have hz' : ‖z - y₀‖ ≤ ‖y₁ - y₀‖ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
      exact (hlip z y₀).trans (mul_le_mul_of_nonneg_left hz' hL))
    (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
  have heq : Ψ y₁ - Ψ y₀ = Φ y₁ - Φ y₀ - L₀ (y₁ - y₀) := by
    dsimp [Ψ]; rw [map_sub L₀ y₁ y₀]; abel
  rw [heq] at hmv; exact hmv.trans_eq (by ring)

private lemma norm_grad_lowerIneq_le (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {L C : ℝ} (hbounds : P.HasLowerSmoothnessBounds L C)
    (x : Euc d) (y : Euc l) (i : Fin m) : ‖∇ (fun y' ↦ P.lowerIneq x y' i) y‖ ≤ C := by
  have hb := (P.hasLowerSmoothnessBounds_def L C).mp hbounds
  have hd := P.diffAt_lowerIneq_y hsmooth x y
  have hi : ∇ (fun y' ↦ P.lowerIneq x y' i) y = (InnerProductSpace.toDual ℝ (Euc l)).symm
      ((ep i).comp (fderiv ℝ (P.lowerIneq x) y)) := by
    rw [gradient, ← ((ep i).hasFDerivAt.comp y hd.hasFDerivAt).fderiv]; rfl
  rw [hi, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hep : ‖ep i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le v i
  exact (mul_le_mul hep (hb.2.2.2 x y).2.2.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul C)

private lemma norm_grad_lowerIneq_sub_le (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {L C : ℝ} (hbounds : P.HasLowerSmoothnessBounds L C)
    (x : Euc d) (y₁ y₀ : Euc l) (i : Fin m) :
    ‖∇ (fun y' ↦ P.lowerIneq x y' i) y₁ - ∇ (fun y' ↦ P.lowerIneq x y' i) y₀‖ ≤
      L * ‖y₁ - y₀‖ := by
  have hb := (P.hasLowerSmoothnessBounds_def L C).mp hbounds
  have hd₁ := P.diffAt_lowerIneq_y hsmooth x y₁
  have hd₀ := P.diffAt_lowerIneq_y hsmooth x y₀
  have hgi (y : Euc l) (hd : DifferentiableAt ℝ (P.lowerIneq x) y) :
      ∇ (fun y' ↦ P.lowerIneq x y' i) y = (InnerProductSpace.toDual ℝ (Euc l)).symm
        ((ep i).comp (fderiv ℝ (P.lowerIneq x) y)) := by
    rw [gradient, ← ((ep i).hasFDerivAt.comp y hd.hasFDerivAt).fderiv]; rfl
  rw [hgi y₁ hd₁, hgi y₀ hd₀, ← map_sub, LinearIsometryEquiv.norm_map,
    ← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hep : ‖ep i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le v i
  have hxy : ‖WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₀)‖ = ‖y₁ - y₀‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      show WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₀) = WithLp.toLp 2 ((0 : Euc d), y₁ - y₀)
        from lpInj (sub_self x) rfl, WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hlip := (hb.2.2.1 (WithLp.toLp 2 (x, y₁)) (WithLp.toLp 2 (x, y₀))).2.2.2.2.2.1
  rw [hxy] at hlip
  exact (mul_le_mul hep hlip (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma fderiv_sbalMapC_chord_apply (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (x : Euc d) (y₀ : Euc l) (sStarE : Euc m) (θ : Fin m → ℝ)
    (hθ : ∀ i, P.sbalZ r ρ x y₀ sStarE i /
      (P.sbalZ r ρ x y₀ sStarE i + P.sbalKappa r ρ x y₀ sStarE i) = θ i)
    (Δy : Euc l) (Δs : Euc m) :
    let val := (fderiv ℝ (fun ys : YS l m ↦ P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2)
      (WithLp.toLp 2 (y₀, sStarE))) (WithLp.toLp 2 (Δy, Δs))
    val.ofLp.1 = P.lowerLagrangianHessianYY x y₀
        (WithLp.toLp 2 fun i ↦ P.sbalKappa r ρ x y₀ sStarE i / ρ) Δy +
      ∑ i : Fin m, (((1 - θ i) / ρ) *
        (fderiv ℝ (P.lowerIneq x) y₀ Δy i + ρ * Δs i)) •
          ∇ (fun y' ↦ P.lowerIneq x y' i) y₀ ∧
    ∀ i : Fin m, val.ofLp.2 i =
      (1 - θ i) * (fderiv ℝ (P.lowerIneq x) y₀ Δy i) - ρ * θ i * Δs i := by
  intro val
  have heq : val = (P.sbalScaleEquiv r ρ x y₀ sStarE hr hρ)
      (P.sbalOperatorB r ρ x y₀ sStarE (WithLp.toLp 2 (Δy, Δs))) := by
    change (fderiv ℝ (fun ys : YS l m ↦ P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2)
      (WithLp.toLp 2 (y₀, sStarE))) (WithLp.toLp 2 (Δy, Δs)) = _
    rw [P.fderiv_sbalMapC_ys_eq hsmooth hr hρ x y₀ sStarE]; rfl
  rw [heq, P.sbalScaleEquiv_apply, P.sbalOperatorB_apply]
  have hzκ (i : Fin m) :
      0 < P.sbalZ r ρ x y₀ sStarE i ∧ 0 < P.sbalKappa r ρ x y₀ sStarE i :=
    ⟨P.sbalZ_pos hr hρ x y₀ sStarE i, P.sbalKappa_pos hr hρ x y₀ sStarE i⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [add_sub_assoc]
    rw [P.adj_lowerIneq_eq_sum hsmooth, P.adj_lowerIneq_eq_sum hsmooth, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_smul, ← sub_smul]
    congr 1
    simp only [diagEuclideanCLM_apply, PiLp.add_apply, PiLp.sub_apply, sub_apply,
      ContinuousLinearMap.id_apply, sbalDiagW_apply, P.sbalScaleDiag_def, P.sbalWeight_def]
    rcases hzκ i with ⟨hz, hκ⟩
    have hden1 : P.sbalZ r ρ x y₀ sStarE i + P.sbalKappa r ρ x y₀ sStarE i ≠ 0 := by linarith
    have hden2 : P.sbalZ r ρ x y₀ sStarE i + P.sbalKappa r ρ x y₀ sStarE i / ρ ≠ 0 := by
      positivity
    rw [← hθ i]; field_simp [hden1, hden2, hρ.ne']; ring
  · simp only [PiLp.neg_apply, diagEuclideanCLM_apply, PiLp.add_apply, PiLp.sub_apply, sub_apply,
      ContinuousLinearMap.id_apply, sbalDiagW_apply, P.sbalScaleDiag_def, P.sbalWeight_def]
    rcases hzκ i with ⟨hz, hκ⟩
    have hden1 : P.sbalZ r ρ x y₀ sStarE i + P.sbalKappa r ρ x y₀ sStarE i ≠ 0 := by linarith
    have hden2 : P.sbalZ r ρ x y₀ sStarE i + P.sbalKappa r ρ x y₀ sStarE i / ρ ≠ 0 := by
      positivity
    rw [← hθ i]; field_simp [hden1, hden2, hρ.ne']; ring

/-- Local stability estimate: around any smoothing root $(y_0, s_0)$ in a shrunk ball around
$(\bar{x}, \bar{y}, \bar{u})$, any sufficiently close pair $(y_1, s_1)$ satisfies
$\|(y_1, s_1) - (y_0, s_0)\| \le \kappa\mu \|C^{r,\rho}(x, y_1, s_1)\|$ for any $\kappa > 1$,
proved via exact chordal intermediate dual points so no uniform Hessian bound on $C^{r,\rho}$ is
needed. -/
theorem norm_sub_root_le_of_norm_sbalMapC_factor (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {L C : ℝ} (hbounds : P.HasLowerSmoothnessBounds L C)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {δ ρBar μ : ℝ}
    {yKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {uKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hinv : P.HasUniformInverseBound xBar yKkt uKkt δ ρBar μ)
    (hkkt_bar : yKkt xBar = yBar ∧ uKkt xBar = uBar) {κ : ℝ} (hκ : 1 < κ) :
    ∃ η₀ > (0 : ℝ), ∀ {r ρ : ℝ}, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) (min δ (ρBar / 2)) →
      ∀ {x : EuclideanSpace ℝ (Fin d)} {y₀ y₁ : EuclideanSpace ℝ (Fin l)}
        {s₀ s₁ : EuclideanSpace ℝ (Fin m)},
        WithLp.toLp 2 (x, WithLp.toLp 2 (y₀, s₀)) ∈
          Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) (δ / 2) →
        P.sbalMapC r ρ x y₀ s₀ = 0 →
        ‖WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (y₀, s₀)‖ < η₀ →
        ‖WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (y₀, s₀)‖ ≤
          κ * μ * ‖P.sbalMapC r ρ x y₁ s₁‖ := by
  rw [P.hasUniformInverseBound_def] at hinv
  rw [P.hasLowerSmoothnessBounds_def] at hbounds
  rcases hinv with ⟨hδ, hρBar, hμ, _, hinvC⟩
  have hL : 0 ≤ L := hbounds.1
  have hC : 0 ≤ C := hbounds.2.1.le
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
  let ρHalf : ℝ := ρBar / 2
  have hρHalf : 0 < ρHalf := half_pos hρBar
  let M_u : ℝ := ‖uBar‖ + δ
  have hM_u : 0 ≤ M_u := by positivity
  let K_E : ℝ := Real.sqrt m * L + L + (m : ℝ) * M_u * L +
    (m : ℝ) * C * (1 + C / ρHalf) + (m : ℝ) * (C * L / ρHalf) +
    (m : ℝ) * L * (1 + C / ρHalf)
  have hK_E : 0 ≤ K_E := by positivity
  let η₀ : ℝ := min (δ / (2 * (Real.sqrt m * (1 + C / ρHalf) + 1)))
    ((κ - 1) / (κ * μ * (K_E + 1)))
  have hη₀ : 0 < η₀ := lt_min (by positivity) (by positivity)
  refine ⟨η₀, hη₀, fun {r ρ} hr hρ hrρ {x y₀ y₁ s₀ s₁} hxys₀ hC₀ hη ↦ ?_⟩
  have hρ_ge : ρHalf ≤ ρ := by
    have h1 : |ρ - ρBar| ≤ ‖WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar)‖ := by
      simpa [Real.norm_eq_abs] using
        WithLp.norm_snd_le (x := WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar))
    have h2' := (Metric.mem_ball.mp hrρ).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h2'
    have h2 := h1.trans_lt h2'
    dsimp only [ρHalf] at *; linarith [(abs_lt.mp h2).1]
  have hcr : 0 < 4 * r * ρ := by positivity
  let Δy : Euc l := y₁ - y₀
  let Δs : Euc m := s₁ - s₀
  let Δ : YS l m := WithLp.toLp 2 (Δy, Δs)
  have hΔy_le : ‖Δy‖ ≤ ‖Δ‖ := WithLp.norm_fst_le (x := Δ)
  have hΔs_le : ‖Δs‖ ≤ ‖Δ‖ := WithLp.norm_snd_le (x := Δ)
  let g₀ : Fin m → ℝ := fun i ↦ P.lowerIneq x y₀ i
  let g₁ : Fin m → ℝ := fun i ↦ P.lowerIneq x y₁ i
  let t₀ : Fin m → ℝ := fun i ↦ ρ * s₀ i + g₀ i
  let t₁ : Fin m → ℝ := fun i ↦ ρ * s₁ i + g₁ i
  let θ : Fin m → ℝ := fun i ↦ (1 / 2 : ℝ) * (1 - (t₁ i + t₀ i) / (radS (4 * r * ρ) (t₁ i) +
    radS (4 * r * ρ) (t₀ i)))
  have hch : ∀ i : Fin m, 0 < θ i ∧ θ i < 1 ∧ ∃ tStar : ℝ,
      min (t₀ i) (t₁ i) ≤ tStar ∧ tStar ≤ max (t₀ i) (t₁ i) ∧
      (1 / 2 : ℝ) * (1 - tStar / radS (4 * r * ρ) tStar) = θ i :=
    fun i ↦ exists_chord_t hcr (t₁ i) (t₀ i)
  choose hθ0 hθ1 tStar ht_min ht_max hθ_star using hch
  let sStar : Euc m := WithLp.toLp 2 fun i ↦ (tStar i - g₀ i) / ρ
  have hsStar_t : ∀ i : Fin m, ρ * sStar i + P.lowerIneq x y₀ i = tStar i := fun i ↦ by
    change ρ * ((tStar i - P.lowerIneq x y₀ i) / ρ) + P.lowerIneq x y₀ i = tStar i
    field_simp [hρ.ne']; ring
  have hg_lip : ‖P.lowerIneq x y₁ - P.lowerIneq x y₀‖ ≤ C * ‖Δy‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y' _ ↦ P.diffAt_lowerIneq_y hsmooth x y')
      (fun y' _ ↦ (hbounds.2.2.2 x y').2.2.2.1) (Set.mem_univ _) (Set.mem_univ _)
  have hg_coord : ∀ i : Fin m, |g₁ i - g₀ i| ≤ C * ‖Δy‖ := fun i ↦
    (show |g₁ i - g₀ i| ≤ ‖P.lowerIneq x y₁ - P.lowerIneq x y₀‖ by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (P.lowerIneq x y₁ - P.lowerIneq x y₀) i).trans hg_lip
  have ht_diff : ∀ i : Fin m, |t₁ i - t₀ i| / ρ ≤ (1 + C / ρHalf) * ‖Δ‖ := fun i ↦ by
    have hs_i : |Δs i| ≤ ‖Δ‖ :=
      (show |Δs i| ≤ ‖Δs‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Δs i).trans hΔs_le
    have ht_i : |t₁ i - t₀ i| ≤ ρ * |Δs i| + C * ‖Δy‖ := by
      have heq : t₁ i - t₀ i = ρ * Δs i + (g₁ i - g₀ i) := by dsimp [t₁, t₀, Δs, g₁, g₀]; ring
      rw [heq]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hρ]; exact add_le_add le_rfl (hg_coord i)
    have hdiv : |t₁ i - t₀ i| / ρ ≤ |Δs i| + (C / ρHalf) * ‖Δy‖ := by
      rw [div_le_iff₀ hρ]; calc |t₁ i - t₀ i| ≤ ρ * |Δs i| + C * ‖Δy‖ := ht_i
        _ ≤ ρ * |Δs i| + (C / ρHalf) * ρ * ‖Δy‖ := by
            gcongr
            calc C = (C / ρHalf) * ρHalf := by field_simp [hρHalf.ne']
              _ ≤ (C / ρHalf) * ρ := by gcongr
        _ = (|Δs i| + (C / ρHalf) * ‖Δy‖) * ρ := by ring
    calc |t₁ i - t₀ i| / ρ ≤ |Δs i| + (C / ρHalf) * ‖Δy‖ := hdiv
      _ ≤ ‖Δ‖ + (C / ρHalf) * ‖Δ‖ := by gcongr
      _ = (1 + C / ρHalf) * ‖Δ‖ := by ring
  have hsStar_diff : ∀ i : Fin m, |sStar i - s₀ i| ≤ (1 + C / ρHalf) * ‖Δ‖ := fun i ↦ by
    have heq : sStar i - s₀ i = (tStar i - t₀ i) / ρ := by
      change (tStar i - g₀ i) / ρ - s₀ i = (tStar i - (ρ * s₀ i + g₀ i)) / ρ
      field_simp [hρ.ne']; ring
    have htb : |tStar i - t₀ i| ≤ |t₁ i - t₀ i| := by
      have hmn := ht_min i; have hmx := ht_max i
      rcases le_total (t₀ i) (t₁ i) with hle | hle
      · rw [min_eq_left hle] at hmn; rw [max_eq_right hle] at hmx
        rw [abs_of_nonneg (sub_nonneg.mpr hmn), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · rw [min_eq_right hle] at hmn; rw [max_eq_left hle] at hmx
        rw [abs_of_nonpos (sub_nonpos.mpr hmx), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
    rw [heq, abs_div, abs_of_pos hρ]
    exact (div_le_div_of_nonneg_right htb hρ.le).trans (ht_diff i)
  have hsStar_norm : ‖sStar - s₀‖ ≤ Real.sqrt m * (1 + C / ρHalf) * ‖Δ‖ :=
    (norm_euc_le_sqrt_mul (by positivity) hsStar_diff).trans_eq (by ring)
  have hxys_star : WithLp.toLp 2 (x, WithLp.toLp 2 (y₀, sStar)) ∈
      Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsplit : WithLp.toLp 2 (x, WithLp.toLp 2 (y₀, sStar)) -
        WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar)) =
        (WithLp.toLp 2 (x, WithLp.toLp 2 (y₀, s₀)) -
          WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) +
        WithLp.toLp 2 ((0 : Euc d), WithLp.toLp 2 ((0 : Euc l), sStar - s₀)) :=
      lpInj (by simp) (lpInj (by simp) (by simp))
    have hnorm0 : ‖WithLp.toLp 2 ((0 : Euc d), WithLp.toLp 2 ((0 : Euc l), sStar - s₀))‖ =
        ‖sStar - s₀‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2]
      simp
    have hΔ_lt : Real.sqrt m * (1 + C / ρHalf) * ‖Δ‖ < δ / 2 := by
      have hη1 : ‖Δ‖ < δ / (2 * (Real.sqrt m * (1 + C / ρHalf) + 1)) :=
        hη.trans_le (min_le_left _ _)
      have hpos : 0 < Real.sqrt m * (1 + C / ρHalf) + 1 := by positivity
      calc Real.sqrt m * (1 + C / ρHalf) * ‖Δ‖
          ≤ (Real.sqrt m * (1 + C / ρHalf) + 1) * ‖Δ‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (Real.sqrt m * (1 + C / ρHalf) + 1) *
            (δ / (2 * (Real.sqrt m * (1 + C / ρHalf) + 1))) :=
            mul_lt_mul_of_pos_left hη1 hpos
        _ = δ / 2 := by field_simp [hpos.ne']
    have h0_lt := Metric.mem_ball.mp hxys₀; rw [dist_eq_norm] at h0_lt
    rw [hsplit]; exact (norm_add_le _ _).trans_lt (by rw [hnorm0]; linarith)
  have hrρ_δ : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ :=
    Metric.ball_subset_ball (min_le_left _ _) hrρ
  have hxys_star' : WithLp.toLp 2 (x, WithLp.toLp 2 (y₀, sStar)) ∈
      Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yKkt xBar, uKkt xBar))) δ := by
    rwa [hkkt_bar.1, hkkt_bar.2]
  obtain ⟨eC, heC, heC_norm⟩ :=
    hasBoundedInverseCLM_iff.mp (hinvC r ρ hr hρ hrρ_δ _ hxys_star').1
  have hθ_eq : ∀ i : Fin m, P.sbalZ r ρ x y₀ sStar i /
      (P.sbalZ r ρ x y₀ sStar i + P.sbalKappa r ρ x y₀ sStar i) = θ i := fun i ↦ by
    rw [P.sbalZ_add_sbalKappa_apply, P.sbalZ_apply, hsStar_t i]
    have hrad : 0 < radS (4 * r * ρ) (tStar i) := (abs_nonneg _).trans_lt (abs_lt_radS hcr _)
    calc 1 / 2 * (Real.sqrt (tStar i ^ 2 + 4 * r * ρ) - tStar i) /
          Real.sqrt (tStar i ^ 2 + 4 * r * ρ)
        = 1 / 2 * (1 - tStar i / radS (4 * r * ρ) (tStar i)) := by
          rw [← radS]; field_simp [hrad.ne']
      _ = θ i := hθ_star i
  have hderiv := P.fderiv_sbalMapC_chord_apply hsmooth hr hρ x y₀ sStar θ hθ_eq Δy Δs
  let val := (fderiv ℝ (fun ys : YS l m ↦ P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2)
    (WithLp.toLp 2 (y₀, sStar))) Δ
  have hC₀_phi : P.sbalPhi r ρ x y₀ s₀ = 0 := by
    rw [← P.sbalMapC_fst, hC₀, WithLp.ofLp_zero, Prod.fst_zero]
  have hC₀_psi : P.sbalPsi r ρ x y₀ s₀ = 0 := by
    rw [← P.sbalMapC_snd, hC₀, WithLp.ofLp_zero, Prod.snd_zero]
  have hs₀_eq : ∀ i : Fin m, P.sbalKappa r ρ x y₀ s₀ i / ρ = s₀ i := fun i ↦ by
    have hpi : P.sbalPsi r ρ x y₀ s₀ i = 0 := by rw [hC₀_psi]; rfl
    rw [P.sbalPsi_apply] at hpi; rw [P.sbalKappa_apply]
    have hsum : P.sbalZ r ρ x y₀ s₀ i + P.lowerIneq x y₀ i + ρ * s₀ i = ρ * s₀ i := by linarith
    rw [hsum, mul_div_cancel_left₀ _ hρ.ne']
  have hs₀_norm : ‖s₀‖ ≤ M_u := by
    have h0 := Metric.mem_ball.mp hxys₀; rw [dist_eq_norm] at h0
    have h1 : ‖s₀ - uBar‖ ≤ ‖WithLp.toLp 2 (x, WithLp.toLp 2 (y₀, s₀)) -
        WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))‖ :=
      (WithLp.norm_snd_le (x := WithLp.toLp 2 (y₀, s₀) - WithLp.toLp 2 (yBar, uBar))).trans
        (WithLp.norm_snd_le (x := WithLp.toLp 2 (x, WithLp.toLp 2 (y₀, s₀)) -
          WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))))
    calc ‖s₀‖ = ‖(s₀ - uBar) + uBar‖ := by simp
      _ ≤ ‖s₀ - uBar‖ + ‖uBar‖ := norm_add_le _ _
      _ ≤ δ / 2 + ‖uBar‖ := add_le_add (h1.trans h0.le) le_rfl
      _ ≤ ‖uBar‖ + δ := by linarith [hδ]
  have hpsi_chord : ∀ i : Fin m, P.sbalPsi r ρ x y₁ s₁ i =
      (1 - θ i) * (g₁ i - g₀ i) - ρ * θ i * Δs i := fun i ↦ by
    have h0 : P.sbalPsi r ρ x y₀ s₀ i = 0 := by rw [hC₀_psi]; rfl
    rw [← sub_zero (P.sbalPsi r ρ x y₁ s₁ i), ← h0, P.sbalPsi_apply, P.sbalPsi_apply,
      P.sbalZ_apply, P.sbalZ_apply]
    change ((1 / 2 : ℝ) * (radS (4 * r * ρ) (t₁ i) - t₁ i) + g₁ i) -
        ((1 / 2 : ℝ) * (radS (4 * r * ρ) (t₀ i) - t₀ i) + g₀ i) = _
    have hrad := radS_sub_radS hcr (t₁ i) (t₀ i)
    have hfrac : (t₁ i + t₀ i) / (radS (4 * r * ρ) (t₁ i) + radS (4 * r * ρ) (t₀ i)) =
        1 - 2 * θ i := by
      have hθd : θ i = (1 / 2 : ℝ) * (1 - (t₁ i + t₀ i) /
          (radS (4 * r * ρ) (t₁ i) + radS (4 * r * ρ) (t₀ i))) := rfl
      linarith
    have htd : t₁ i - t₀ i = ρ * Δs i + (g₁ i - g₀ i) := by dsimp [t₁, t₀, Δs]; ring
    calc ((1 / 2 : ℝ) * (radS (4 * r * ρ) (t₁ i) - t₁ i) + g₁ i) -
          ((1 / 2 : ℝ) * (radS (4 * r * ρ) (t₀ i) - t₀ i) + g₀ i)
        = (1 / 2 : ℝ) * ((radS (4 * r * ρ) (t₁ i) - radS (4 * r * ρ) (t₀ i)) - (t₁ i - t₀ i)) +
            (g₁ i - g₀ i) := by ring
      _ = (1 / 2 : ℝ) * ((1 - 2 * θ i) * (t₁ i - t₀ i) - (t₁ i - t₀ i)) + (g₁ i - g₀ i) := by
          rw [hrad, hfrac]
      _ = (1 - θ i) * (g₁ i - g₀ i) - ρ * θ i * Δs i := by rw [htd]; ring
  have hκ_chord : ∀ i : Fin m, (P.sbalKappa r ρ x y₁ s₁ i - P.sbalKappa r ρ x y₀ s₀ i) / ρ =
      ((1 - θ i) / ρ) * ((g₁ i - g₀ i) + ρ * Δs i) := fun i ↦ by
    have h1 : P.sbalKappa r ρ x y₁ s₁ i = P.sbalPsi r ρ x y₁ s₁ i + ρ * s₁ i := by
      rw [P.sbalKappa_apply, P.sbalPsi_apply]
    have h0 : P.sbalKappa r ρ x y₀ s₀ i = P.sbalPsi r ρ x y₀ s₀ i + ρ * s₀ i := by
      rw [P.sbalKappa_apply, P.sbalPsi_apply]
    rw [h1, h0, show P.sbalPsi r ρ x y₀ s₀ i = 0 by rw [hC₀_psi]; rfl, zero_add, hpsi_chord i]
    dsimp [Δs]; field_simp [hρ.ne']; ring
  have hg_mvt : ‖P.lowerIneq x y₁ - P.lowerIneq x y₀ - fderiv ℝ (P.lowerIneq x) y₀ Δy‖ ≤
      L * ‖Δy‖ ^ 2 :=
    norm_sub_fderiv_le_of_lip hL (fun y' ↦ P.diffAt_lowerIneq_y hsmooth x y') (fun z₁ z₂ ↦ by
      have hxy : ‖WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂)‖ = ‖z₁ - z₂‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          show WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂) =
            WithLp.toLp 2 ((0 : Euc d), z₁ - z₂) from lpInj (sub_self x) rfl,
          WithLp.prod_norm_sq_eq_of_L2]; simp
      simpa [hxy] using (hbounds.2.2.1 (WithLp.toLp 2 (x, z₁)) (WithLp.toLp 2 (x, z₂))).2.2.2.2.2.1)
      y₀ y₁
  have hg_mvt_i : ∀ i : Fin m, |g₁ i - g₀ i - fderiv ℝ (P.lowerIneq x) y₀ Δy i| ≤ L * ‖Δ‖ ^ 2 :=
    fun i ↦
      (show |g₁ i - g₀ i - fderiv ℝ (P.lowerIneq x) y₀ Δy i| ≤
          ‖P.lowerIneq x y₁ - P.lowerIneq x y₀ - fderiv ℝ (P.lowerIneq x) y₀ Δy‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
          (P.lowerIneq x y₁ - P.lowerIneq x y₀ - fderiv ℝ (P.lowerIneq x) y₀ Δy) i).trans
        (hg_mvt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔy_le 2) hL))
  have hE_psi : ‖(P.sbalMapC r ρ x y₁ s₁).ofLp.2 - val.ofLp.2‖ ≤ Real.sqrt m * L * ‖Δ‖ ^ 2 := by
    rw [P.sbalMapC_snd]
    refine (norm_euc_le_sqrt_mul (B := L * ‖Δ‖ ^ 2) (by positivity) fun i ↦ ?_).trans_eq
      (by ring)
    rw [PiLp.sub_apply, hpsi_chord i, hderiv.2 i,
      show ((1 - θ i) * (g₁ i - g₀ i) - ρ * θ i * Δs i) -
        ((1 - θ i) * fderiv ℝ (P.lowerIneq x) y₀ Δy i - ρ * θ i * Δs i) =
        (1 - θ i) * (g₁ i - g₀ i - fderiv ℝ (P.lowerIneq x) y₀ Δy i) by ring, abs_mul,
      abs_of_nonneg (by linarith [hθ1 i])]
    calc (1 - θ i) * |g₁ i - g₀ i - fderiv ℝ (P.lowerIneq x) y₀ Δy i|
        ≤ 1 * (L * ‖Δ‖ ^ 2) := mul_le_mul (by linarith [hθ0 i]) (hg_mvt_i i) (abs_nonneg _)
          zero_le_one
      _ = L * ‖Δ‖ ^ 2 := one_mul _
  have hE_phi : ‖P.sbalPhi r ρ x y₁ s₁ - val.ofLp.1‖ ≤
      (L + (m : ℝ) * M_u * L + (m : ℝ) * C * (1 + C / ρHalf) +
        (m : ℝ) * (C * L / ρHalf) + (m : ℝ) * L * (1 + C / ρHalf)) * ‖Δ‖ ^ 2 := by
    have hsplit : P.sbalPhi r ρ x y₁ s₁ - val.ofLp.1 =
        ((∇ (P.lowerObj x) y₁ - ∇ (P.lowerObj x) y₀ -
          fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y₀ Δy) +
        ∑ i : Fin m, s₀ i • (∇ (fun z ↦ P.lowerIneq x z i) y₁ -
          ∇ (fun z ↦ P.lowerIneq x z i) y₀ -
          fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y₀ Δy)) +
        (∑ i : Fin m, (s₀ i - P.sbalKappa r ρ x y₀ sStar i / ρ) •
          fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y₀ Δy +
        ∑ i : Fin m, (((1 - θ i) / ρ) * (g₁ i - g₀ i - fderiv ℝ (P.lowerIneq x) y₀ Δy i)) •
          ∇ (fun z ↦ P.lowerIneq x z i) y₀) +
        ∑ i : Fin m, ((P.sbalKappa r ρ x y₁ s₁ i - P.sbalKappa r ρ x y₀ s₀ i) / ρ) •
          (∇ (fun z ↦ P.lowerIneq x z i) y₁ - ∇ (fun z ↦ P.lowerIneq x z i) y₀) := by
      have hsums : (∑ i : Fin m, s₀ i • (∇ (fun z ↦ P.lowerIneq x z i) y₁ -
            ∇ (fun z ↦ P.lowerIneq x z i) y₀ -
            fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y₀ Δy)) +
          (∑ i : Fin m, (s₀ i - P.sbalKappa r ρ x y₀ sStar i / ρ) •
            fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y₀ Δy +
          ∑ i : Fin m, (((1 - θ i) / ρ) * (g₁ i - g₀ i - fderiv ℝ (P.lowerIneq x) y₀ Δy i)) •
            ∇ (fun z ↦ P.lowerIneq x z i) y₀) +
          ∑ i : Fin m, (((1 - θ i) / ρ) * (g₁ i - g₀ i + ρ * Δs i)) •
            (∇ (fun z ↦ P.lowerIneq x z i) y₁ - ∇ (fun z ↦ P.lowerIneq x z i) y₀) =
          (∑ i : Fin m, (P.sbalKappa r ρ x y₁ s₁ i / ρ) • ∇ (fun z ↦ P.lowerIneq x z i) y₁ -
            ∑ i : Fin m, s₀ i • ∇ (fun z ↦ P.lowerIneq x z i) y₀) -
          (∑ i : Fin m, (P.sbalKappa r ρ x y₀ sStar i / ρ) •
            fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y₀ Δy +
          ∑ i : Fin m, ((1 - θ i) / ρ * (fderiv ℝ (P.lowerIneq x) y₀ Δy i + ρ * Δs i)) •
            ∇ (fun z ↦ P.lowerIneq x z i) y₀) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hki : P.sbalKappa r ρ x y₁ s₁ i / ρ =
            s₀ i + ((1 - θ i) / ρ) * (g₁ i - g₀ i + ρ * Δs i) := by
          calc P.sbalKappa r ρ x y₁ s₁ i / ρ
              = P.sbalKappa r ρ x y₀ s₀ i / ρ +
                  (P.sbalKappa r ρ x y₁ s₁ i - P.sbalKappa r ρ x y₀ s₀ i) / ρ := by ring
            _ = s₀ i + ((1 - θ i) / ρ) * (g₁ i - g₀ i + ρ * Δs i) := by
                rw [hs₀_eq i, hκ_chord i]
        rw [hki]
        simp only [smul_sub, mul_add, mul_sub, add_smul, sub_smul]
        abel
      rw [← sub_zero (P.sbalPhi r ρ x y₁ s₁), ← hC₀_phi, P.sbalPhi_def, P.sbalPhi_def, hderiv.1,
        P.lowerLagrangianHessianYY_apply]
      simp_rw [hs₀_eq, hκ_chord]
      rw [show ∀ A1 B1 A0 B0 A2 B2 C2 : Euc l,
          (A1 + B1) - (A0 + B0) - (A2 + B2 + C2) =
            (A1 - A0 - A2) + ((B1 - B0) - (B2 + C2)) from fun _ _ _ _ _ _ _ ↦ by abel,
        ← hsums]
      abel
    have hp1 : ‖∇ (P.lowerObj x) y₁ - ∇ (P.lowerObj x) y₀ -
        fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y₀ Δy‖ ≤ L * ‖Δ‖ ^ 2 :=
      (norm_sub_fderiv_le_of_lip hL (fun y' ↦ P.diffAt_lowerObj_y hsmooth x y') (fun z₁ z₂ ↦ by
        have hxy : ‖WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂)‖ = ‖z₁ - z₂‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            show WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂) =
              WithLp.toLp 2 ((0 : Euc d), z₁ - z₂) from lpInj (sub_self x) rfl,
            WithLp.prod_norm_sq_eq_of_L2]; simp
        simpa [hxy] using (hbounds.2.2.1 (WithLp.toLp 2 (x, z₁))
          (WithLp.toLp 2 (x, z₂))).2.2.1) y₀ y₁).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔy_le 2) hL)
    have hp2 : ‖∑ i : Fin m, s₀ i • (∇ (fun z ↦ P.lowerIneq x z i) y₁ -
        ∇ (fun z ↦ P.lowerIneq x z i) y₀ -
        fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y₀ Δy)‖ ≤
        (m : ℝ) * M_u * L * ‖Δ‖ ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖s₀ i • _‖
          ≤ ∑ _i : Fin m, M_u * (L * ‖Δ‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul
              ((show |s₀ i| ≤ ‖s₀‖ by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s₀ i).trans hs₀_norm)
              ?_ (norm_nonneg _) hM_u
            exact (norm_sub_fderiv_le_of_lip hL
              (fun y' ↦ P.diffAt_grad_lowerIneq_y hsmooth i x y') (fun z₁ z₂ ↦ by
                have hxy : ‖WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂)‖ = ‖z₁ - z₂‖ := by
                  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
                    show WithLp.toLp 2 (x, z₁) - WithLp.toLp 2 (x, z₂) =
                      WithLp.toLp 2 ((0 : Euc d), z₁ - z₂) from lpInj (sub_self x) rfl,
                    WithLp.prod_norm_sq_eq_of_L2]; simp
                simpa [hxy] using (hbounds.2.2.1 (WithLp.toLp 2 (x, z₁))
                  (WithLp.toLp 2 (x, z₂))).2.2.2.2.2.2.2 i) y₀ y₁).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔy_le 2) hL)
        _ = (m : ℝ) * M_u * L * ‖Δ‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hp3 : ‖∑ i : Fin m, (s₀ i - P.sbalKappa r ρ x y₀ sStar i / ρ) •
        fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y₀ Δy‖ ≤
        (m : ℝ) * C * (1 + C / ρHalf) * ‖Δ‖ ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖(s₀ i - P.sbalKappa r ρ x y₀ sStar i / ρ) • _‖
          ≤ ∑ _i : Fin m, ((1 + C / ρHalf) * ‖Δ‖) * (C * ‖Δ‖) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul ?_ ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul ((hbounds.2.2.2 x y₀).2.2.2.2.2 i) hΔy_le (norm_nonneg _) hC))
              (norm_nonneg _) (by positivity)
            rw [← hs₀_eq i, ← sub_div, abs_div, abs_of_pos hρ]
            have hkp : |P.sbalKappa r ρ x y₀ s₀ i - P.sbalKappa r ρ x y₀ sStar i| ≤
                |t₀ i - tStar i| := by
              rw [P.sbalKappa_apply_eq_half_sqrt_add, P.sbalKappa_apply_eq_half_sqrt_add,
                hsStar_t i]
              exact kappa_half_lip hcr (t₀ i) (tStar i)
            have htb : |t₀ i - tStar i| ≤ |t₁ i - t₀ i| := by
              have hmn := ht_min i; have hmx := ht_max i
              rcases le_total (t₀ i) (t₁ i) with hle | hle
              · rw [min_eq_left hle] at hmn; rw [max_eq_right hle] at hmx
                rw [abs_of_nonpos (sub_nonpos.mpr hmn), abs_of_nonneg (sub_nonneg.mpr hle)]
                linarith
              · rw [min_eq_right hle] at hmn; rw [max_eq_left hle] at hmx
                rw [abs_of_nonneg (sub_nonneg.mpr hmx), abs_of_nonpos (sub_nonpos.mpr hle)]
                linarith
            exact (div_le_div_of_nonneg_right (hkp.trans htb) hρ.le).trans (ht_diff i)
        _ = (m : ℝ) * C * (1 + C / ρHalf) * ‖Δ‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hp4 : ‖∑ i : Fin m, (((1 - θ i) / ρ) * (g₁ i - g₀ i -
        fderiv ℝ (P.lowerIneq x) y₀ Δy i)) • ∇ (fun z ↦ P.lowerIneq x z i) y₀‖ ≤
        (m : ℝ) * (C * L / ρHalf) * ‖Δ‖ ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖(((1 - θ i) / ρ) * _) • _‖
          ≤ ∑ _i : Fin m, ((1 / ρHalf) * (L * ‖Δ‖ ^ 2)) * C := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hρ,
              abs_of_nonneg (by linarith [hθ1 i])]
            exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (by linarith [hθ0 i]) hρ.le
              |>.trans (div_le_div_of_nonneg_left zero_le_one hρHalf hρ_ge)) (hg_mvt_i i)
              (abs_nonneg _) (by positivity))
              (P.norm_grad_lowerIneq_le hsmooth ((P.hasLowerSmoothnessBounds_def L C).mpr hbounds)
                x y₀ i)
              (norm_nonneg _) (by positivity)
        _ = (m : ℝ) * (C * L / ρHalf) * ‖Δ‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hp5 : ‖∑ i : Fin m, ((P.sbalKappa r ρ x y₁ s₁ i - P.sbalKappa r ρ x y₀ s₀ i) / ρ) •
        (∇ (fun z ↦ P.lowerIneq x z i) y₁ - ∇ (fun z ↦ P.lowerIneq x z i) y₀)‖ ≤
        (m : ℝ) * L * (1 + C / ρHalf) * ‖Δ‖ ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin m, ‖((P.sbalKappa r ρ x y₁ s₁ i - P.sbalKappa r ρ x y₀ s₀ i) / ρ) • _‖
          ≤ ∑ _i : Fin m, ((1 + C / ρHalf) * ‖Δ‖) * (L * ‖Δ‖) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, hκ_chord i, abs_mul, abs_div, abs_of_pos hρ,
              abs_of_nonneg (by linarith [hθ1 i])]
            have hk_bd : ((1 - θ i) / ρ) * |g₁ i - g₀ i + ρ * Δs i| ≤
                (1 + C / ρHalf) * ‖Δ‖ := by
              have hs_i : |Δs i| ≤ ‖Δ‖ :=
                (show |Δs i| ≤ ‖Δs‖ by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Δs i).trans hΔs_le
              have hnum : |g₁ i - g₀ i + ρ * Δs i| ≤ ρ * |Δs i| + C * ‖Δy‖ := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_of_pos hρ]; linarith [hg_coord i]
              have h1 : |g₁ i - g₀ i + ρ * Δs i| / ρ ≤ (1 + C / ρHalf) * ‖Δ‖ := by
                rw [div_le_iff₀ hρ]; calc |g₁ i - g₀ i + ρ * Δs i| ≤ ρ * |Δs i| + C * ‖Δy‖ := hnum
                  _ ≤ ρ * |Δs i| + (C / ρHalf) * ρ * ‖Δy‖ := by
                      gcongr
                      calc C = (C / ρHalf) * ρHalf := by field_simp [hρHalf.ne']
                        _ ≤ (C / ρHalf) * ρ := by gcongr
                  _ ≤ (|Δs i| + (C / ρHalf) * ‖Δy‖) * ρ := by ring_nf; rfl
                  _ ≤ ((1 + C / ρHalf) * ‖Δ‖) * ρ := mul_le_mul_of_nonneg_right
                      (by linarith [mul_le_mul_of_nonneg_left hΔy_le (div_nonneg hC hρHalf.le)])
                      hρ.le
              calc ((1 - θ i) / ρ) * |g₁ i - g₀ i + ρ * Δs i|
                  ≤ (1 / ρ) * |g₁ i - g₀ i + ρ * Δs i| :=
                    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [hθ0 i])
                      hρ.le) (abs_nonneg _)
                _ = |g₁ i - g₀ i + ρ * Δs i| / ρ := by ring
                _ ≤ (1 + C / ρHalf) * ‖Δ‖ := h1
            exact mul_le_mul hk_bd
              ((P.norm_grad_lowerIneq_sub_le hsmooth
                  ((P.hasLowerSmoothnessBounds_def L C).mpr hbounds)
                x y₁ y₀ i).trans (mul_le_mul_of_nonneg_left hΔy_le hL))
              (norm_nonneg _) (by positivity)
        _ = (m : ℝ) * L * (1 + C / ρHalf) * ‖Δ‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsplit]
    have hnorm := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp1 hp2))
        ((norm_add_le _ _).trans (add_le_add hp3 hp4)))) hp5)
    linarith
  have hE_tot : ‖P.sbalMapC r ρ x y₁ s₁ - val‖ ≤ K_E * ‖Δ‖ ^ 2 := by
    have hsub : P.sbalMapC r ρ x y₁ s₁ - val = WithLp.toLp 2
        (P.sbalPhi r ρ x y₁ s₁ - val.ofLp.1,
         (P.sbalMapC r ρ x y₁ s₁).ofLp.2 - val.ofLp.2) :=
      lpInj (by rw [WithLp.ofLp_sub, Prod.fst_sub, P.sbalMapC_fst]) rfl
    rw [hsub]
    exact (lpNormLe _ _).trans ((add_le_add hE_phi hE_psi).trans_eq (by dsimp [K_E]; ring))
  have hΔ_inv : ‖Δ‖ ≤ μ * ‖val‖ := by
    have heC' : fderiv ℝ (fun ys : YS l m ↦ P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2)
        (WithLp.toLp 2 (y₀, sStar)) = eC.toContinuousLinearMap := heC.symm
    calc ‖Δ‖ = ‖eC.symm.toContinuousLinearMap val‖ := by
          dsimp only [val]; rw [heC']; change ‖Δ‖ = ‖eC.symm (eC Δ)‖; simp
      _ ≤ ‖eC.symm.toContinuousLinearMap‖ * ‖val‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ μ * ‖val‖ := mul_le_mul_of_nonneg_right heC_norm (norm_nonneg _)
  have hval_le : ‖val‖ ≤ ‖P.sbalMapC r ρ x y₁ s₁‖ + ((κ - 1) / (κ * μ)) * ‖Δ‖ := by
    have h1 : ‖val‖ ≤ ‖P.sbalMapC r ρ x y₁ s₁‖ + ‖P.sbalMapC r ρ x y₁ s₁ - val‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (P.sbalMapC r ρ x y₁ s₁)
        (P.sbalMapC r ρ x y₁ s₁ - val)
    have h2 : K_E * ‖Δ‖ ^ 2 ≤ ((κ - 1) / (κ * μ)) * ‖Δ‖ := by
      have hη2 : ‖Δ‖ ≤ (κ - 1) / (κ * μ * (K_E + 1)) := hη.le.trans (min_le_right _ _)
      calc K_E * ‖Δ‖ ^ 2 = (K_E * ‖Δ‖) * ‖Δ‖ := by ring
        _ ≤ ((K_E + 1) * ((κ - 1) / (κ * μ * (K_E + 1)))) * ‖Δ‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hη2 (norm_nonneg _)
              (by positivity)) (norm_nonneg _)
        _ = ((κ - 1) / (κ * μ)) * ‖Δ‖ := by
            field_simp [(by positivity : 0 < K_E + 1), hμ.ne', hκ0.ne']
    exact h1.trans (add_le_add le_rfl (hE_tot.trans h2))
  have hcomb : ‖Δ‖ ≤ μ * ‖P.sbalMapC r ρ x y₁ s₁‖ + ((κ - 1) / κ) * ‖Δ‖ :=
    hΔ_inv.trans ((mul_le_mul_of_nonneg_left hval_le hμ.le).trans_eq (by
      field_simp [hμ.ne', hκ0.ne']))
  have hfrac : (1 / κ) * ‖Δ‖ ≤ μ * ‖P.sbalMapC r ρ x y₁ s₁‖ := by
    have hid : (1 / κ) * ‖Δ‖ + ((κ - 1) / κ) * ‖Δ‖ = ‖Δ‖ := by
      rw [← add_mul, ← add_div, add_sub_cancel, div_self hκ0.ne', one_mul]
    linarith
  rw [show WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (y₀, s₀) = Δ from lpInj rfl rfl]
  calc ‖Δ‖ = κ * ((1 / κ) * ‖Δ‖) := by field_simp [hκ0.ne']
    _ ≤ κ * (μ * ‖P.sbalMapC r ρ x y₁ s₁‖) := mul_le_mul_of_nonneg_left hfrac hκ0.le
    _ = κ * μ * ‖P.sbalMapC r ρ x y₁ s₁‖ := by ring

/-- Local stability estimate: around any smoothing root $(y_0, s_0)$ in a shrunk ball around
$(\bar{x}, \bar{y}, \bar{u})$, any sufficiently close pair $(y_1, s_1)$ satisfies
$\|(y_1, s_1) - (y_0, s_0)\| \le 2\mu \|C^{r,\rho}(x, y_1, s_1)\|$, proved via exact chordal
intermediate dual points so no uniform Hessian bound on $C^{r,\rho}$ is needed. -/
theorem norm_sub_root_le_of_norm_sbalMapC (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {L C : ℝ} (hbounds : P.HasLowerSmoothnessBounds L C)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {δ ρBar μ : ℝ}
    {yKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {uKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hinv : P.HasUniformInverseBound xBar yKkt uKkt δ ρBar μ)
    (hkkt_bar : yKkt xBar = yBar ∧ uKkt xBar = uBar) :
    ∃ η₀ > (0 : ℝ), ∀ {r ρ : ℝ}, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) (min δ (ρBar / 2)) →
      ∀ {x : EuclideanSpace ℝ (Fin d)} {y₀ y₁ : EuclideanSpace ℝ (Fin l)}
        {s₀ s₁ : EuclideanSpace ℝ (Fin m)},
        WithLp.toLp 2 (x, WithLp.toLp 2 (y₀, s₀)) ∈
          Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) (δ / 2) →
        P.sbalMapC r ρ x y₀ s₀ = 0 →
        ‖WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (y₀, s₀)‖ < η₀ →
        ‖WithLp.toLp 2 (y₁, s₁) - WithLp.toLp 2 (y₀, s₀)‖ ≤ 2 * μ * ‖P.sbalMapC r ρ x y₁ s₁‖ :=
  P.norm_sub_root_le_of_norm_sbalMapC_factor hsmooth hbounds hinv hkkt_bar one_lt_two

/-- Theorem 3.3 (with Lemma 3.2 $\sqrt{m}$ repair on a shrunk neighborhood):
for $(r, \rho) \in \mathbb{B}_{\delta'}(0, \bar{\rho})$ and $x \in \mathbb{B}_{\delta'}(\bar{x})$
with $r \ge 0, \rho > 0$,
$\|(y_r^\rho(x), s_r^\rho(x)) - (y(x), u(x))\| \le
2\mu(\sqrt{m} + \frac{m C}{\rho})\sqrt{r\rho}$. -/
theorem norm_smoothing_sol_sub_kkt_sol_le (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {L C : ℝ} (hbounds : P.HasLowerSmoothnessBounds L C)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {δ ρBar μ : ℝ}
    {yKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {uKkt : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hinv : P.HasUniformInverseBound xBar yKkt uKkt δ ρBar μ)
    (hkkt_bar : yKkt xBar = yBar ∧ uKkt xBar = uBar)
    (hkkt_cont : ContinuousAt (fun x ↦ WithLp.toLp 2 (yKkt x, uKkt x)) xBar)
    (hkkt_on : ∀ x ∈ Metric.ball xBar δ, P.IsLowerKKT x (yKkt x) (uKkt x))
    {ySm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {sSm : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hsm_on : ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, P.sbalMapC r ρ x (ySm r ρ x) (sSm r ρ x) = 0)
    (hsm_zero : ∀ ρ : ℝ, 0 < ρ →
      WithLp.toLp 2 ((0 : ℝ), ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ x ∈ Metric.ball xBar δ, ySm 0 ρ x = yKkt x ∧ sSm 0 ρ x = uKkt x)
    (hsm_tend : ∀ ε' > (0 : ℝ), ∃ η > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → r < η → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η →
      ∀ x ∈ Metric.ball xBar η,
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ < ε') :
    ∃ δ' > (0 : ℝ), δ' ≤ δ ∧ ∀ r ρ : ℝ, 0 ≤ r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ' →
      ∀ x ∈ Metric.ball xBar δ',
        ‖WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yKkt x, uKkt x)‖ ≤
          2 * μ * (Real.sqrt m + m * C / ρ) * Real.sqrt (r * ρ) := by
  have hinv' := hinv
  rw [P.hasUniformInverseBound_def] at hinv'
  rcases hinv' with ⟨hδ, hρBar, hμ, _, _⟩
  obtain ⟨η₀, hη₀, hstab⟩ := P.norm_sub_root_le_of_norm_sbalMapC hsmooth hbounds hinv hkkt_bar
  let η₁ : ℝ := min (δ / 4) (η₀ / 2)
  have hη₁ : 0 < η₁ := lt_min (by positivity) (half_pos hη₀)
  obtain ⟨η_sm, hη_sm, hsm_b⟩ := hsm_tend η₁ hη₁
  have hkkt_nhd : ∀ᶠ x in 𝓝 xBar,
      ‖WithLp.toLp 2 (yKkt x, uKkt x) - WithLp.toLp 2 (yBar, uBar)‖ < η₁ := by
    have hm : Metric.ball (WithLp.toLp 2 (yBar, uBar)) η₁ ∈
        𝓝 (WithLp.toLp 2 (yKkt xBar, uKkt xBar)) := by
      rw [hkkt_bar.1, hkkt_bar.2]
      exact Metric.ball_mem_nhds _ hη₁
    filter_upwards [hkkt_cont.eventually hm] with x hx
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  obtain ⟨η_kkt, hη_kkt, hkkt_b⟩ := Metric.mem_nhds_iff.mp hkkt_nhd
  let δ' : ℝ := min (min δ (ρBar / 2)) (min (min (δ / 4) η_sm) η_kkt)
  have hδ' : 0 < δ' := lt_min (lt_min hδ (half_pos hρBar))
    (lt_min (lt_min (by positivity) hη_sm) hη_kkt)
  refine ⟨δ', hδ', (min_le_left _ _).trans (min_le_left _ _), fun r ρ hr hρ hrρ x hx ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hzero := hsm_zero ρ hρ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
      hrρ) x (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx)
    rw [hzero.1, hzero.2, sub_self, norm_zero, zero_mul, Real.sqrt_zero, mul_zero]
  · have hr_lt : r < η_sm := by
      have h1 : |r - 0| ≤ ‖WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar)‖ := by
        simpa [Real.norm_eq_abs] using
          WithLp.norm_fst_le (x := WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar))
      have h2' := Metric.mem_ball.mp hrρ
      rw [dist_eq_norm] at h2'
      have h2 := h1.trans_lt h2'
      rw [sub_zero, abs_of_pos hr_pos] at h2
      exact h2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hrρ_sm : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) η_sm :=
      Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_left _ _).trans
        (min_le_right _ _))) hrρ
    have hx_sm : x ∈ Metric.ball xBar η_sm :=
      Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_left _ _).trans
        (min_le_right _ _))) hx
    have hsm_dist := hsm_b r ρ hr_pos hr_lt hρ hrρ_sm x hx_sm
    have hkkt_dist : ‖WithLp.toLp 2 (yKkt x, uKkt x) - WithLp.toLp 2 (yBar, uBar)‖ < η₁ :=
      hkkt_b (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)
    have hx_δ : x ∈ Metric.ball xBar δ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
    have hrρ_δ : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hrρ
    have hxys₀ : WithLp.toLp 2 (x, WithLp.toLp 2 (ySm r ρ x, sSm r ρ x)) ∈
        Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) (δ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm,
        show WithLp.toLp 2 (x, WithLp.toLp 2 (ySm r ρ x, sSm r ρ x)) -
          WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar)) =
          WithLp.toLp 2 (x - xBar, WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) -
            WithLp.toLp 2 (yBar, uBar)) from lpInj rfl rfl]
      have hx_q : ‖x - xBar‖ < δ / 4 :=
        (Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
          (min_le_left _ _)))
      exact (lpNormLe _ _).trans_lt (by linarith [hsm_dist.trans_le (min_le_left _ _)])
    have hclose : ‖WithLp.toLp 2 (yKkt x, uKkt x) - WithLp.toLp 2 (ySm r ρ x, sSm r ρ x)‖ < η₀ := by
      rw [show WithLp.toLp 2 (yKkt x, uKkt x) - WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) =
        (WithLp.toLp 2 (yKkt x, uKkt x) - WithLp.toLp 2 (yBar, uBar)) -
        (WithLp.toLp 2 (ySm r ρ x, sSm r ρ x) - WithLp.toLp 2 (yBar, uBar)) by abel]
      exact (norm_sub_le _ _).trans_lt (by linarith [min_le_right (δ / 4) (η₀ / 2)])
    have hst := hstab hr_pos hρ (Metric.ball_subset_ball (min_le_left _ _) hrρ) hxys₀
      (hsm_on r ρ hr_pos hρ hrρ_δ x hx_δ) hclose
    have hC_bd := P.norm_sbalMapC_le_of_isLowerKKT hbounds (hkkt_on x hx_δ) hr_pos.le hρ
    rw [norm_sub_rev] at hst
    exact hst.trans ((mul_le_mul_of_nonneg_left hC_bd (by positivity)).trans_eq (by ring))

end BilevelProblem

/-! ### Section 2: Counterexample to Uniform Taylor Linearization in Theorem 3.3 -/

/-- Explicit smooth strongly regular problem satisfying `HasStandingSmoothness`,
`HasLowerSmoothnessBounds`, `HasLowerStrongRegularity`, and `HasUniformInverseBound` at
$(\bar{x}, \bar{y}, \bar{u}) = (0, 0, 0)$ with $\bar{\rho} = 100$ and biactive constraint, for
which the Taylor remainder of $C^{r,\rho}$ at $(y_r^\rho, s_r^\rho)$ fails to be
$o(\|(y, u) - (y_r^\rho, s_r^\rho)\|)$ as $r \to 0^+$. -/
theorem exists_counterexample_thm_3_3_taylor :
    ∃ (P : BilevelProblem 1 1 1 1 1) (L C δ μ : ℝ),
      0 < δ ∧ 0 < μ ∧
      P.HasStandingSmoothness ∧
      P.HasLowerSmoothnessBounds L C ∧
      P.IsLowerKKT 0 0 0 ∧
      P.HasLowerStrongRegularity 0 0 0 ∧
      P.HasUniformInverseBound 0 (fun _ ↦ 0) (fun _ ↦ 0) δ 100 μ ∧
      ∀ r : ℝ, 0 < r → r < 1 / 4 →
        let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -Real.arcsin (Real.sqrt r)
        let s₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ Real.sqrt r
        let Δ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
          WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) -
            WithLp.toLp 2 (y₀, s₀)
        P.sbalMapC r 100 0 y₀ s₀ = 0 ∧
        3 * ‖Δ‖ < ‖P.sbalMapC r 100 0 0 0 - P.sbalMapC r 100 0 y₀ s₀ -
          (fderiv ℝ (fun ys : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
            P.sbalMapC r 100 0 ys.ofLp.1 ys.ofLp.2) (WithLp.toLp 2 (y₀, s₀))) Δ‖ := by
  let P : BilevelProblem 1 1 1 1 1 :=
    { upperObj := fun _ _ ↦ 0, upperIneq := fun _ _ ↦ 0, upperEq := fun _ _ ↦ 0
      lowerObj := fun _ y ↦ (1 / 2 : ℝ) * (Real.sin (y 0)) ^ 2
      lowerIneq := fun _ y ↦ WithLp.toLp 2 fun _ ↦ Real.sin (y 0) }
  let pr : Euc 1 →L[ℝ] ℝ := ep 0
  let e0 : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
  have hgrad_f (x y : Euc 1) : ∇ (P.lowerObj x) y = (Real.sin (y 0) * Real.cos (y 0)) • e0 := by
    have hsin := (Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y pr.hasFDerivAt
    have hfd : HasFDerivAt (P.lowerObj x) ((Real.sin (y 0) * Real.cos (y 0)) • pr) y :=
      (((hasDerivAt_pow 2 (Real.sin (y 0))).comp_hasFDerivAt y hsin).const_mul
        (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [pr]; ring)
    have hdual : (Real.sin (y 0) * Real.cos (y 0)) • pr =
        InnerProductSpace.toDual ℝ (Euc 1) ((Real.sin (y 0) * Real.cos (y 0)) • e0) := by
      ext v; simp [InnerProductSpace.toDual_apply_apply, pr, e0, EuclideanSpace.inner_single_left]
    rw [gradient, hfd.fderiv, hdual, LinearIsometryEquiv.symm_apply_apply]
  have hgrad_g (x y : Euc 1) (i : Fin 1) :
      ∇ (fun z ↦ P.lowerIneq x z i) y = Real.cos (y 0) • e0 := by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    have hfd : HasFDerivAt (fun z ↦ P.lowerIneq x z 0) (Real.cos (y 0) • pr) y :=
      ((Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y pr.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hdual : Real.cos (y 0) • pr =
        InnerProductSpace.toDual ℝ (Euc 1) (Real.cos (y 0) • e0) := by
      ext v; simp [InnerProductSpace.toDual_apply_apply, pr, e0, EuclideanSpace.inner_single_left]
    rw [gradient, hfd.fderiv, hdual, LinearIsometryEquiv.symm_apply_apply]
  have hfd_f_y (x y : Euc 1) : fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y =
      ContinuousLinearMap.smulRight (Real.cos (2 * y 0) • pr) e0 := by
    have hfn : (fun y' : Euc 1 ↦ ∇ (P.lowerObj x) y') =
        fun y' ↦ ((1 / 2 : ℝ) * Real.sin (2 * y' 0)) • e0 := funext fun y' ↦ by
      rw [hgrad_f, Real.sin_two_mul]; ring_nf
    have hsc : HasFDerivAt (fun y' : Euc 1 ↦ (1 / 2 : ℝ) * Real.sin (2 * y' 0))
        (Real.cos (2 * y 0) • pr) y :=
      (((Real.hasDerivAt_sin (2 * y 0)).comp_hasFDerivAt y (pr.hasFDerivAt.const_mul 2)).const_mul
        (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [pr]; ring)
    rw [hfn]; exact (hsc.smul_const e0).fderiv
  have hfd_g_y (x y : Euc 1) : fderiv ℝ (P.lowerIneq x) y =
      ContinuousLinearMap.smulRight (Real.cos (y 0) • pr) e0 := by
    have hfn : P.lowerIneq x = fun y' ↦ Real.sin (y' 0) • e0 := funext fun y' ↦ by
      ext j; fin_cases j; simp [P, e0]
    have hsc := (Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y pr.hasFDerivAt
    rw [hfn]; exact (hsc.smul_const e0).fderiv
  have hfd_gg_y (x y : Euc 1) (i : Fin 1) :
      fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y =
        ContinuousLinearMap.smulRight ((-Real.sin (y 0)) • pr) e0 := by
    have hfn : (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') = fun y' ↦ Real.cos (y' 0) • e0 :=
      funext fun y' ↦ hgrad_g x y' i
    have hsc := (Real.hasDerivAt_cos (y 0)).comp_hasFDerivAt y pr.hasFDerivAt
    rw [hfn]; exact (hsc.smul_const e0).fderiv
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hsmul_norm (a : ℝ) : ‖ContinuousLinearMap.smulRight (a • pr) e0‖ ≤ |a| :=
    ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, he0_norm, mul_one,
        smul_apply, show pr v = v 0 from rfl, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 1)) (abs_nonneg _)
  have hsmooth : P.HasStandingSmoothness := by
    rw [P.hasStandingSmoothness_def]
    let y0L : WithLp 2 (Euc 1 × Euc 1) →L[ℝ] ℝ := pr.comp (WithLp.sndL 2 ℝ _ _)
    let e0C : ℝ →L[ℝ] Euc 1 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e0
    refine ⟨contDiff_const, contDiff_const, contDiff_const,
      (contDiff_const.mul ((Real.contDiff_sin.comp y0L.contDiff).pow 2)).of_le le_top, ?_⟩
    rw [show (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ P.lowerIneq xy.ofLp.1 xy.ofLp.2) =
        fun xy ↦ e0C (Real.sin (y0L xy)) from funext fun xy ↦ by
      ext j; fin_cases j; simp [P, e0C, y0L, e0, pr]]
    exact (e0C.contDiff.comp (Real.contDiff_sin.comp y0L.contDiff)).of_le le_top
  have hbounds : P.HasLowerSmoothnessBounds 4 2 := by
    rw [P.hasLowerSmoothnessBounds_def]
    have abs_sub_one {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
        (hbd : ∀ t, |f' t| ≤ 1) (a b : ℝ) : |f a - f b| ≤ |a - b| := by
      have hle : ∀ u v : ℝ, u ≤ v → |f v - f u| ≤ v - u := fun u v huv ↦ by
        have hm := norm_image_sub_le_of_norm_deriv_le_segment' (C := (1 : ℝ))
          (fun t _ ↦ (hf t).hasDerivWithinAt)
          (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hbd t)
          v (Set.right_mem_Icc.mpr huv)
        simpa only [Real.norm_eq_abs, one_mul] using hm
      rcases le_total a b with hab | hba
      · rw [abs_sub_comm (f a) (f b), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hle a b hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
        exact hle b a hba
    have hsin_lip := abs_sub_one Real.hasDerivAt_sin Real.abs_cos_le_one
    have hcos_lip := abs_sub_one Real.hasDerivAt_cos (fun t ↦ by
      rw [abs_neg]; exact Real.abs_sin_le_one t)
    refine ⟨by norm_num, by norm_num, fun xy₁ xy₂ ↦ ?_, fun x y ↦ ?_⟩
    · have hy_le1 : |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| ≤ ‖xy₁.ofLp.2 - xy₂.ofLp.2‖ := by
        have h := PiLp.norm_apply_le (xy₁.ofLp.2 - xy₂.ofLp.2) (0 : Fin 1)
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h
      have hy_le : |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| ≤ ‖xy₁ - xy₂‖ :=
        hy_le1.trans (WithLp.norm_snd_le (x := xy₁ - xy₂))
      have hsin_d : |Real.sin (xy₁.ofLp.2 0) - Real.sin (xy₂.ofLp.2 0)| ≤ ‖xy₁ - xy₂‖ :=
        (hsin_lip _ _).trans hy_le
      have hcos_d : |Real.cos (xy₁.ofLp.2 0) - Real.cos (xy₂.ofLp.2 0)| ≤ ‖xy₁ - xy₂‖ :=
        (hcos_lip _ _).trans hy_le
      have hsin2 :
          |Real.sin (2 * xy₁.ofLp.2 0) - Real.sin (2 * xy₂.ofLp.2 0)| ≤ 2 * ‖xy₁ - xy₂‖ := by
        calc |Real.sin (2 * xy₁.ofLp.2 0) - Real.sin (2 * xy₂.ofLp.2 0)|
            ≤ |2 * xy₁.ofLp.2 0 - 2 * xy₂.ofLp.2 0| := hsin_lip _ _
          _ = 2 * |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| := by
              rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * ‖xy₁ - xy₂‖ := by linarith
      have hcos2 :
          |Real.cos (2 * xy₁.ofLp.2 0) - Real.cos (2 * xy₂.ofLp.2 0)| ≤ 2 * ‖xy₁ - xy₂‖ := by
        calc |Real.cos (2 * xy₁.ofLp.2 0) - Real.cos (2 * xy₂.ofLp.2 0)|
            ≤ |2 * xy₁.ofLp.2 0 - 2 * xy₂.ofLp.2 0| := hcos_lip _ _
          _ = 2 * |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| := by
              rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * ‖xy₁ - xy₂‖ := by linarith
      have hnn : 0 ≤ ‖xy₁ - xy₂‖ := norm_nonneg _
      refine ⟨?_, by simp [hgrad_f], ?_, ?_, by simp [P], ?_, fun _ ↦ by simp [hgrad_g], fun _ ↦ ?_⟩
      · rw [hgrad_f, hgrad_f, show Real.sin (xy₁.ofLp.2 0) * Real.cos (xy₁.ofLp.2 0) =
            (1 / 2 : ℝ) * Real.sin (2 * xy₁.ofLp.2 0) by rw [Real.sin_two_mul]; ring,
          show Real.sin (xy₂.ofLp.2 0) * Real.cos (xy₂.ofLp.2 0) =
            (1 / 2 : ℝ) * Real.sin (2 * xy₂.ofLp.2 0) by rw [Real.sin_two_mul]; ring,
          ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, he0_norm, mul_one,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      · rw [hfd_f_y, hfd_f_y, show ContinuousLinearMap.smulRight
            (Real.cos (2 * xy₁.ofLp.2 0) • pr) e0 -
            ContinuousLinearMap.smulRight (Real.cos (2 * xy₂.ofLp.2 0) • pr) e0 =
            ContinuousLinearMap.smulRight
              ((Real.cos (2 * xy₁.ofLp.2 0) - Real.cos (2 * xy₂.ofLp.2 0)) • pr) e0 by
          ext v; simp; ring]
        exact (hsmul_norm _).trans (by linarith)
      · rw [show P.lowerIneq xy₁.ofLp.1 xy₁.ofLp.2 - P.lowerIneq xy₂.ofLp.1 xy₂.ofLp.2 =
            (Real.sin (xy₁.ofLp.2 0) - Real.sin (xy₂.ofLp.2 0)) • e0 by
          ext j; fin_cases j; simp [P, e0]]
        rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
        linarith
      · rw [hfd_g_y, hfd_g_y, show ContinuousLinearMap.smulRight (Real.cos (xy₁.ofLp.2 0) • pr) e0 -
            ContinuousLinearMap.smulRight (Real.cos (xy₂.ofLp.2 0) • pr) e0 =
            ContinuousLinearMap.smulRight
              ((Real.cos (xy₁.ofLp.2 0) - Real.cos (xy₂.ofLp.2 0)) • pr) e0 by
          ext v; simp; ring]
        exact (hsmul_norm _).trans (by linarith)
      · rw [hfd_gg_y, hfd_gg_y, show ContinuousLinearMap.smulRight
            ((-Real.sin (xy₁.ofLp.2 0)) • pr) e0 -
            ContinuousLinearMap.smulRight ((-Real.sin (xy₂.ofLp.2 0)) • pr) e0 =
            ContinuousLinearMap.smulRight
              ((-(Real.sin (xy₁.ofLp.2 0) - Real.sin (xy₂.ofLp.2 0))) • pr) e0 by
          ext v; simp; ring]
        refine (hsmul_norm _).trans ?_; rw [abs_neg]; linarith
    · refine ⟨by simp [hgrad_f], ?_, by simp [P], ?_, fun _ ↦ by simp [hgrad_g], fun _ ↦ ?_⟩
      · rw [show P.lowerIneq x y = Real.sin (y 0) • e0 from PiLp.ext fun j ↦ by
          fin_cases j; simp [P, e0]]
        rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
        exact (Real.abs_sin_le_one _).trans (by norm_num)
      · rw [hfd_g_y]; exact (hsmul_norm _).trans ((Real.abs_cos_le_one _).trans (by norm_num))
      · rw [hfd_gg_y]; exact (hsmul_norm _).trans (by
          rw [abs_neg]; exact (Real.abs_sin_le_one _).trans (by norm_num))
  have hkkt : ∀ x : Euc 1, P.IsLowerKKT x 0 0 := fun x ↦ (P.isLowerKKT_iff_gradient).mpr
    ⟨fun i ↦ by fin_cases i; simp [P], fun _ ↦ le_rfl, fun i ↦ by fin_cases i; simp [P],
      by simp [hgrad_f]⟩
  have hsr : P.HasLowerStrongRegularity 0 0 0 := by
    rw [P.hasLowerStrongRegularity_iff, P.lowerLevelNLP_hasLICQ_iff]
    refine ⟨fun lam _ hsum i ↦ ?_, fun dy _ hdy ↦ ?_⟩
    · fin_cases i
      have h0 := congr_arg (fun z : Euc 1 ↦ z 0) hsum
      simp only [Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0
      rw [hgrad_g] at h0; simpa [e0] using h0
    · rw [P.lowerLagrangianHessianYY_apply, hfd_f_y, Finset.sum_eq_zero (fun _ _ ↦ by simp),
        add_zero]
      simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, one_smul,
        ContinuousLinearMap.smulRight_apply, pr, EuclideanSpace.coe_proj]
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp only [e0, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one,
        RCLike.inner_apply, conj_trivial]
      exact mul_self_pos.mpr fun h0 ↦ hdy (PiLp.ext fun j ↦ by
        have hj : j = 0 := Fin.ext (by omega)
        subst hj; exact h0)
  obtain ⟨δ, hδ, μ, hμ, hinv⟩ := P.hasUniformInverseBound_of_hasLowerStrongRegularity
    (ySol := fun _ ↦ 0) (uSol := fun _ ↦ 0) (ρBar := 100) hsmooth (hkkt 0) hsr (by norm_num)
    ⟨rfl, rfl⟩ continuous_const.continuousAt
  refine ⟨P, 4, 2, δ, μ, hδ, hμ, hsmooth, hbounds, hkkt 0, hsr, hinv, fun r hr0 hr4 ↦ ?_⟩
  intro y₀ s₀ Δ
  have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsq_lt : Real.sqrt r < 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt hr0.le (by linarith)
  have hy₀_sin : Real.sin (y₀ 0) = -Real.sqrt r := by
    change Real.sin (-Real.arcsin (Real.sqrt r)) = -Real.sqrt r
    rw [Real.sin_neg, Real.sin_arcsin (by linarith) (by linarith)]
  have hC₀ : P.sbalMapC r 100 0 y₀ s₀ = 0 := by
    rw [P.sbalMapC_eq_zero_iff hr0.le (by norm_num)]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hgrad_f, Fin.sum_univ_one, hgrad_g, hy₀_sin]
      change (-Real.sqrt r * Real.cos (y₀ 0)) • e0 + Real.sqrt r • (Real.cos (y₀ 0) • e0) = 0
      rw [smul_smul, ← add_smul]; simp
    · fin_cases i; refine ⟨by change Real.sin (y₀ 0) ≤ 0; rw [hy₀_sin]; linarith,
        by change 0 ≤ Real.sqrt r; exact hsq_pos.le, ?_⟩
      change Real.sqrt r * Real.sin (y₀ 0) = -r
      rw [hy₀_sin, mul_neg, Real.mul_self_sqrt hr0.le]
  have hsqrt_t₀ : Real.sqrt ((100 * s₀ 0 + P.lowerIneq 0 y₀ 0) ^ 2 + 4 * r * 100) =
      101 * Real.sqrt r := by
    have ht0 : 100 * s₀ 0 + P.lowerIneq 0 y₀ 0 = 99 * Real.sqrt r := by
      change 100 * Real.sqrt r + Real.sin (y₀ 0) = _; rw [hy₀_sin]; ring
    rw [ht0, show (99 * Real.sqrt r) ^ 2 + 4 * r * 100 = (101 * Real.sqrt r) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hr0.le]; ring, Real.sqrt_sq (by positivity)]
  have hzκ_val : P.sbalZ r 100 0 y₀ s₀ 0 = Real.sqrt r ∧
      P.sbalKappa r 100 0 y₀ s₀ 0 = 100 * Real.sqrt r := by
    have ht0 : 100 * s₀ 0 + P.lowerIneq 0 y₀ 0 = 99 * Real.sqrt r := by
      change 100 * Real.sqrt r + Real.sin (y₀ 0) = _; rw [hy₀_sin]; ring
    refine ⟨?_, ?_⟩
    · rw [P.sbalZ_apply, hsqrt_t₀, ht0]; ring
    · rw [P.sbalKappa_apply_eq_half_sqrt_add, hsqrt_t₀, ht0]; ring
  have hθ_val : ∀ i : Fin 1, P.sbalZ r 100 0 y₀ s₀ i /
      (P.sbalZ r 100 0 y₀ s₀ i + P.sbalKappa r 100 0 y₀ s₀ i) = 1 / 101 := fun i ↦ by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; rw [hzκ_val.1, hzκ_val.2]
    have hsne : Real.sqrt r ≠ 0 := hsq_pos.ne'
    field_simp [hsne]; ring
  have hderiv := P.fderiv_sbalMapC_chord_apply hsmooth hr0 (by norm_num : (0 : ℝ) < 100)
    0 y₀ s₀ (fun _ ↦ 1 / 101) hθ_val Δ.ofLp.1 Δ.ofLp.2
  have harcsin_bd : Real.arcsin (Real.sqrt r) ≤ 2 * Real.sqrt r := by
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := Real.arcsin) (C := (2 : ℝ))
      (fun t ht ↦ (Real.hasDerivAt_arcsin (by linarith [ht.1])
        (by linarith [ht.2, hsq_lt])).hasDerivWithinAt)
      (fun t ht ↦ by
        have h1t : (1 / 2 : ℝ) ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hsq_lt]
        have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t ^ 2) :=
          (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (Real.sqrt_le_sqrt h1t)
        rw [Real.norm_eq_abs, one_div,
          abs_of_pos (inv_pos.mpr (by linarith : 0 < Real.sqrt (1 - t ^ 2)))]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
      (Real.sqrt r) (Set.right_mem_Icc.mpr hsq_pos.le)
    rw [Real.arcsin_zero, sub_zero, sub_zero, Real.norm_eq_abs] at hm
    exact (le_abs_self _).trans hm
  have hΔ_norm : ‖Δ‖ ≤ Real.sqrt 5 * Real.sqrt r := by
    have h1 : ‖Δ.ofLp.1‖ ≤ 2 * Real.sqrt r := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have h0 : Δ.ofLp.1 0 = Real.arcsin (Real.sqrt r) := by simp [Δ, y₀]
      rw [Real.norm_eq_abs, h0, sq_abs, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (Real.arcsin_nonneg.mpr hsq_pos.le)]
      exact harcsin_bd
    have h2 : ‖Δ.ofLp.2‖ ≤ Real.sqrt r := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have h0 : Δ.ofLp.2 0 = -Real.sqrt r := by simp [Δ, s₀]
      rw [Real.norm_eq_abs, h0, sq_abs, Real.sqrt_sq_eq_abs, abs_neg, abs_of_pos hsq_pos]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have ha : ‖Δ.fst‖ ^ 2 ≤ 4 * r := by
      have hsq := pow_le_pow_left₀ (norm_nonneg Δ.ofLp.1) h1 2
      rw [mul_pow, Real.sq_sqrt hr0.le] at hsq
      change ‖Δ.ofLp.1‖ ^ 2 ≤ 4 * r; linarith
    have hb : ‖Δ.snd‖ ^ 2 ≤ r := by
      have hsq := pow_le_pow_left₀ (norm_nonneg Δ.ofLp.2) h2 2
      rw [Real.sq_sqrt hr0.le] at hsq
      exact hsq
    nlinarith [Real.sq_sqrt hr0.le]
  have hrem_lb : 7 * Real.sqrt r < ‖P.sbalMapC r 100 0 0 0 - P.sbalMapC r 100 0 y₀ s₀ -
      (fderiv ℝ (fun ys : YS 1 1 ↦ P.sbalMapC r 100 0 ys.ofLp.1 ys.ofLp.2)
        (WithLp.toLp 2 (y₀, s₀))) Δ‖ := by
    have hpsi0 : (P.sbalMapC r 100 0 0 0).ofLp.2 0 = 10 * Real.sqrt r := by
      rw [P.sbalMapC_snd, P.sbalPsi_apply, P.sbalZ_apply]
      have hg0 : P.lowerIneq 0 0 0 = 0 := by simp [P]
      have h400 : Real.sqrt (4 * r * 100) = 20 * Real.sqrt r := by
        rw [show 4 * r * 100 = 20 ^ 2 * r by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
      simp only [hg0, PiLp.zero_apply, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, h400, add_zero]
      ring
    have hderiv_ub : |(fderiv ℝ (fun ys : YS 1 1 ↦ P.sbalMapC r 100 0 ys.ofLp.1 ys.ofLp.2)
        (WithLp.toLp 2 (y₀, s₀)) Δ).ofLp.2 0| < 3 * Real.sqrt r := by
      have heq := hderiv.2 0
      change _ = (1 - 1 / 101) * (fderiv ℝ (P.lowerIneq 0) y₀ Δ.ofLp.1 0) -
        100 * (1 / 101) * Δ.ofLp.2 0 at heq
      rw [show WithLp.toLp 2 (Δ.ofLp.1, Δ.ofLp.2) = Δ from WithLp.ofLp_injective 2 rfl] at heq
      rw [heq, hfd_g_y]
      have hgΔ : (ContinuousLinearMap.smulRight (Real.cos (y₀ 0) • pr) e0) Δ.ofLp.1 0 =
          Real.cos (y₀ 0) * Real.arcsin (Real.sqrt r) := by
        simp [ContinuousLinearMap.smulRight_apply, pr, e0, Δ, y₀]
      have hΔs0 : Δ.ofLp.2 0 = -Real.sqrt r := by simp [Δ, s₀]
      rw [hgΔ, hΔs0]
      have hcos : |Real.cos (y₀ 0) * Real.arcsin (Real.sqrt r)| ≤ 2 * Real.sqrt r := by
        rw [abs_mul, abs_of_nonneg (Real.arcsin_nonneg.mpr hsq_pos.le)]
        exact (mul_le_mul (Real.abs_cos_le_one _) harcsin_bd
          (Real.arcsin_nonneg.mpr hsq_pos.le) zero_le_one).trans_eq (one_mul _)
      rw [abs_le] at hcos
      rw [abs_lt]
      constructor <;> nlinarith [hsq_pos]
    let errVec := P.sbalMapC r 100 0 0 0 - P.sbalMapC r 100 0 y₀ s₀ -
      (fderiv ℝ (fun ys : YS 1 1 ↦ P.sbalMapC r 100 0 ys.ofLp.1 ys.ofLp.2)
        (WithLp.toLp 2 (y₀, s₀))) Δ
    have hcoord : |errVec.ofLp.2 0| ≤ ‖errVec‖ := by
      have h1 : |errVec.snd (0 : Fin 1)| ≤ ‖errVec.snd‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le errVec.snd (0 : Fin 1)
      exact h1.trans (WithLp.norm_snd_le (x := errVec))
    change |errVec.ofLp.2 0| ≤ ‖errVec‖ at hcoord
    dsimp only [errVec] at hcoord
    rw [hC₀, sub_zero] at hcoord ⊢
    have hdiff_lb : 7 * Real.sqrt r <
        |((P.sbalMapC r 100 0 0 0 - (fderiv ℝ (fun ys : YS 1 1 ↦
          P.sbalMapC r 100 0 ys.ofLp.1 ys.ofLp.2) (WithLp.toLp 2 (y₀, s₀))) Δ).ofLp.2 0)| := by
      have h2eq : (P.sbalMapC r 100 0 0 0 - (fderiv ℝ (fun ys : YS 1 1 ↦
          P.sbalMapC r 100 0 ys.ofLp.1 ys.ofLp.2) (WithLp.toLp 2 (y₀, s₀))) Δ).ofLp.2 0 =
          (P.sbalMapC r 100 0 0 0).ofLp.2 0 - (fderiv ℝ (fun ys : YS 1 1 ↦
            P.sbalMapC r 100 0 ys.ofLp.1 ys.ofLp.2) (WithLp.toLp 2 (y₀, s₀)) Δ).ofLp.2 0 := rfl
      rw [h2eq, hpsi0]
      have := abs_lt.mp hderiv_ub
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    exact hdiff_lb.trans_le hcoord
  refine ⟨hC₀, ?_⟩
  have hsq5 : 3 * Real.sqrt 5 < 7 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 7),
      show 3 * Real.sqrt 5 = Real.sqrt (3 ^ 2 * 5) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  nlinarith [hsq_pos, hΔ_norm, hrem_lb, hsq5]

end Papers.arxiv_2408_09661
