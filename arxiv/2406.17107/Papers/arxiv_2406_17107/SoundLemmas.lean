module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17107.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sound Lagrangian Identities, Auxiliary Multipliers, and Primal Bounds (`arXiv:2406.17107`)

Formalization of all sound intermediate identities, auxiliary multiplier properties (`eq:nu`,
`eq:nu_ppala`), one-iteration Lagrangian descent lemmas, subgradient error bounds, and ergodic
primal stationarity rates for PLADA (`alg:plada`) and PPALA (`alg:ppala`) from
Moon–Kim–Chandra–Brinton–Hashemi (*Beyond Convexity: Proximal-Perturbed Lagrangian Methods
for Efficient Functional Constrained Optimization*, `arXiv:2406.17107`, 2025-10-28).

All omitted multiplier-boundedness hypotheses (`‖μ_k‖ ≤ B_μ` for PLADA; `‖λ_k‖ ≤ B_λ`,
`‖u_k‖ ≤ B_u`, `‖μ_k‖ ≤ B_μ` for PPALA) and `k = 0` initialization consistency assumptions
(`x_0 ∈ dom(r)`, `u_0 ∈ ℝᵐ_+`, `λ_0 = optLambda`) are stated explicitly.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

/-! ### 0. Shared Private Analysis and Algebra Helpers -/

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

private lemma two_mul_inner_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    2 * ⟪a, b⟫_ℝ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := by
  have h := norm_sub_sq_real a b
  linarith

private lemma div_sq_add_one_le_quarter {t : ℝ} (ht : 0 ≤ t) : t / (t + 1) ^ 2 ≤ 1 / 4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (t - 1)]

private lemma metricProj_nonnegOrthant_sub_bound {m : ℕ}
    {u0 u1 g0 g1 : EuclideanSpace ℝ (Fin m)} {tau : ℝ} (htau : 0 < tau)
    (hu1 : u1 = Optimization.metricProj (nonnegOrthant m) (u0 - tau • g0)) :
    ‖u1 - Optimization.metricProj (nonnegOrthant m) (u1 - g1)‖ ≤
      ‖g0 - g1‖ + (1 / tau) * ‖u1 - u0‖ := by
  set ut := Optimization.metricProj (nonnegOrthant m) (u1 - g1)
  have hu1_mem : u1 ∈ nonnegOrthant m := by
    rw [hu1]
    exact Optimization.metricProj_mem (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) _
  have hut_mem : ut ∈ nonnegOrthant m :=
    Optimization.metricProj_mem (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) _
  have h1 : ⟪u1 - g1 - ut, u1 - ut⟫_ℝ ≤ 0 := by
    simpa [ut] using Optimization.inner_sub_metricProj_le_zero (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) (u1 - g1) hu1_mem
  have h2 : ⟪u0 - tau • g0 - u1, ut - u1⟫_ℝ ≤ 0 := by
    simpa [← hu1] using Optimization.inner_sub_metricProj_le_zero (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) (u0 - tau • g0) hut_mem
  have h2s : ⟪g0 + (1 / tau) • (u1 - u0), u1 - ut⟫_ℝ ≤ 0 := by
    have hmul : (1 / tau) * ⟪u0 - tau • g0 - u1, ut - u1⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr htau.le) h2
    have hid : (1 / tau) * ⟪u0 - tau • g0 - u1, ut - u1⟫_ℝ =
        ⟪g0 + (1 / tau) • (u1 - u0), u1 - ut⟫_ℝ := by
      rw [← real_inner_smul_left]
      have hvec : (1 / tau) • (u0 - tau • g0 - u1) = -(g0 + (1 / tau) • (u1 - u0)) := by
        ext j; simp; field_simp [htau.ne']; ring
      rw [hvec, inner_neg_left, show ut - u1 = -(u1 - ut) by abel, inner_neg_right, neg_neg]
    linarith
  have hsq : ‖u1 - ut‖ ^ 2 ≤ ⟪g1 - g0 - (1 / tau) • (u1 - u0), u1 - ut⟫_ℝ := by
    have hsum : ⟪(u1 - g1 - ut) + (g0 + (1 / tau) • (u1 - u0)), u1 - ut⟫_ℝ ≤ 0 := by
      rw [inner_add_left]; linarith
    have hsplit : (u1 - g1 - ut) + (g0 + (1 / tau) • (u1 - u0)) =
        (u1 - ut) - (g1 - g0 - (1 / tau) • (u1 - u0)) := by abel
    rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq] at hsum
    linarith
  by_cases hzero : ‖u1 - ut‖ = 0
  · rw [hzero]; positivity
  · have hpos : 0 < ‖u1 - ut‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hcs : ⟪g1 - g0 - (1 / tau) • (u1 - u0), u1 - ut⟫_ℝ ≤
        ‖g1 - g0 - (1 / tau) • (u1 - u0)‖ * ‖u1 - ut‖ := real_inner_le_norm _ _
    have hle : ‖u1 - ut‖ ≤ ‖g1 - g0 - (1 / tau) • (u1 - u0)‖ := by nlinarith
    calc ‖u1 - ut‖ ≤ ‖g1 - g0‖ + ‖(1 / tau) • (u1 - u0)‖ :=
          hle.trans (norm_sub_le _ _)
      _ = ‖g0 - g1‖ + (1 / tau) * ‖u1 - u0‖ := by
          rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr htau.le)]

private lemma convex_descent_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS : Convex ℝ S) {φ : H → ℝ}
    {gradφ : H → H} {L : ℝ} {x y : H} (hx : x ∈ S) (hy : y ∈ S)
    (hgrad : ∀ z ∈ S, HasGradientAt φ (gradφ z) z)
    (hlip : ∀ z ∈ S, ∀ z' ∈ S, ‖gradφ z - gradφ z'‖ ≤ L * ‖z - z'‖) :
    φ y - φ x - ⟪gradφ x, y - x⟫_ℝ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ φ (x + t • (y - x)) - t * ⟪gradφ x, y - x⟫_ℝ -
    (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ ⟪gradφ (x + t • (y - x)) - gradφ x, y - x⟫_ℝ -
    L * t * ‖y - x‖ ^ 2
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ S := fun t ht ↦ by
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hS hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ (x + s • (y - x)))
        ⟪gradφ (x + t • (y - x)), y - x⟫_ℝ t := by
      have hg := (hgrad _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hline
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hg
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradφ x, y - x⟫_ℝ) ⟪gradφ x, y - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradφ x, y - x⟫_ℝ
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
        · ext s; simp [sq]
        · simp; ring
      have hp := (hsq.const_mul (L / 2)).mul_const (‖y - x‖ ^ 2)
      convert hp using 1; ring
    convert (hcomp.sub hlin).sub hquad using 1
    simp only [ψ', inner_sub_left]
  have hcont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hmvt := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one hcont
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  rcases hmvt with ⟨c, hc, hslope⟩
  have hle0 : ψ' c ≤ 0 := by
    have hcs : ⟪gradφ (x + c • (y - x)) - gradφ x, y - x⟫_ℝ ≤
        ‖gradφ (x + c • (y - x)) - gradφ x‖ * ‖y - x‖ := real_inner_le_norm _ _
    have hlipc := hlip (x + c • (y - x)) (hmem c (Set.Ioo_subset_Icc_self hc)) x hx
    have hsub : x + c • (y - x) - x = c • (y - x) := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hc.1.le] at hlipc
    have hbd : ‖gradφ (x + c • (y - x)) - gradφ x‖ * ‖y - x‖ ≤ L * c * ‖y - x‖ ^ 2 := by
      nlinarith [norm_nonneg (y - x)]
    dsimp only [ψ']; linarith
  have hψ : ψ 1 - ψ 0 ≤ 0 := by
    rw [sub_zero, div_one] at hslope; linarith
  have h0 : ψ 0 = φ x := by simp [ψ]
  have h1 : ψ 1 = φ y - ⟪gradφ x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 := by simp [ψ]
  linarith

/-- Inner product `z ↦ ⟪v, g z⟫_ℝ` has gradient `J_g(x)ᵀ v` when `g` is differentiable at `x`. -/
theorem hasGradientAt_inner_g {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ g z j) x)
    (v : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun z ↦ ⟪v, g z⟫_ℝ) (smoothJacobianTransposeMul g x v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ j : Fin m, HasFDerivAt (fun z ↦ v j * g z j)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (v j • ∇ (fun z ↦ g z j) x))
      x := fun j ↦ by
    have hfd := hasGradientAt_iff_hasFDerivAt.mp (hg j).hasGradientAt
    convert hfd.const_mul (v j) using 1
    rw [map_smul]
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [← map_sum, ← smoothJacobianTransposeMul_def] at hsum
  convert hsum using 1
  ext z
  simp only [Finset.sum_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Linearity in the multiplier argument: `J_g(x)ᵀ (v - w) = J_g(x)ᵀ v - J_g(x)ᵀ w`. -/
theorem smoothJacobianTransposeMul_sub_right {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (v w : EuclideanSpace ℝ (Fin m)) :
    smoothJacobianTransposeMul g x (v - w) =
      smoothJacobianTransposeMul g x v - smoothJacobianTransposeMul g x w := by
  simp only [smoothJacobianTransposeMul_def, PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma convex_effDom {n : ℕ} {r : EuclideanSpace ℝ (Fin n) → EReal}
    (hr : IsProperClosedConvex r) : Convex ℝ (effDom r) := by
  have hr' := isProperClosedConvex_iff.mp hr
  intro x hx y hy a b ha hb hab
  rw [mem_effDom_iff] at hx hy ⊢
  have hpx : (x, (r x).toReal) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | r p.1 ≤ (p.2 : EReal)} :=
    le_of_eq (EReal.coe_toReal hx (hr'.1.ne_bot x)).symm
  have hpy : (y, (r y).toReal) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | r p.1 ≤ (p.2 : EReal)} :=
    le_of_eq (EReal.coe_toReal hy (hr'.1.ne_bot y)).symm
  have hcomb := hr'.2.2 hpx hpy ha hb hab
  change r (a • x + b • y) ≤ ((a * (r x).toReal + b * (r y).toReal : ℝ) : EReal) at hcomb
  exact ne_of_lt (lt_of_le_of_lt hcomb (EReal.coe_lt_top _))

private lemma hasGradientAt_norm_sq_sub {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • (x - c)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  convert HasFDerivAt.inner ℝ hsub hsub using 1
  · ext y; rw [real_inner_self_eq_norm_sq]
  · ext h
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      real_inner_smul_right, real_inner_comm]
    ring

private lemma real_sqrt_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [← Real.sqrt_sq (add_nonneg ha hb)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-! ### 1. Lagrangian Reductions and Closed-Form Optima (`eq:reduced_ppl`, `eq:opt_lambda`,
`eq:reduced_ppal`) -/

section LagrangianReductions

/-- Substituting `z(λ, μ) = (λ - μ) / α` into `pplSmooth` yields `reducedPplSmooth`
(`eq:reduced_ppl`). -/
theorem pplSmooth_optZ_eq_reduced {n m : ℕ} (P : FuncConstrainedProb n m)
    {alpha beta : ℝ} (ha : alpha ≠ 0) (hab : 1 + alpha * beta ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    pplSmooth P alpha beta x u (optZ alpha lam mu) lam mu =
      reducedPplSmooth P alpha beta x u lam mu := by
  rw [pplSmooth_def, reducedPplSmooth_def, optZ_def]
  have hinner : ⟪lam, P.g x + u - (1 / alpha) • (lam - mu)⟫_ℝ +
      ⟪mu, (1 / alpha) • (lam - mu)⟫_ℝ =
      ⟪lam, P.g x + u⟫_ℝ - (1 / alpha) * ‖lam - mu‖ ^ 2 := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
    have hsub : ⟪lam, lam - mu⟫_ℝ - ⟪mu, lam - mu⟫_ℝ = ‖lam - mu‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hsub' : -(1 / alpha * ⟪lam, lam - mu⟫_ℝ) + 1 / alpha * ⟪mu, lam - mu⟫_ℝ =
        -(1 / alpha) * ‖lam - mu‖ ^ 2 := by
      rw [← hsub]; ring
    linarith
  have hnorm : ‖(1 / alpha) • (lam - mu)‖ ^ 2 = (1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hinv := inv_rhoParam ha hab
  rw [hnorm]
  have hcomb : -(1 / alpha) * ‖lam - mu‖ ^ 2 + (alpha / 2) * ((1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2) -
      (beta / 2) * ‖lam - mu‖ ^ 2 = -(1 / (2 * rhoParam alpha beta)) * ‖lam - mu‖ ^ 2 := by
    have hcoeff : -(1 / alpha) + (alpha / 2) * (1 / alpha) ^ 2 - beta / 2 =
        -(1 / 2) * (1 / alpha + beta) := by field_simp [ha]; ring
    rw [← hinv] at hcoeff
    have hcoeff' : -(1 / 2) * (1 / rhoParam alpha beta) = -(1 / (2 * rhoParam alpha beta)) := by
      ring
    nlinarith
  linarith

/-- Extended-real version of `pplSmooth_optZ_eq_reduced` (`eq:reduced_ppl`). -/
theorem pplLagrangian_optZ_eq_reduced {n m : ℕ} (P : FuncConstrainedProb n m)
    {alpha beta : ℝ} (ha : alpha ≠ 0) (hab : 1 + alpha * beta ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    pplLagrangian P alpha beta x u (optZ alpha lam mu) lam mu =
      reducedPplLagrangian P alpha beta x u lam mu := by
  rw [pplLagrangian_def, reducedPplLagrangian_def, pplSmooth_optZ_eq_reduced P ha hab]

/-- Exact quadratic decomposition of `pplSmooth` in `z` around `optZ α λ μ`. -/
theorem pplSmooth_eq_reduced_add_sq {n m : ℕ} (P : FuncConstrainedProb n m)
    {alpha beta : ℝ} (ha : alpha ≠ 0) (hab : 1 + alpha * beta ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (u z lam mu : EuclideanSpace ℝ (Fin m)) :
    pplSmooth P alpha beta x u z lam mu =
      reducedPplSmooth P alpha beta x u lam mu +
        (alpha / 2) * ‖z - optZ alpha lam mu‖ ^ 2 := by
  rw [pplSmooth_def, reducedPplSmooth_def, optZ_def]
  have hsq : ‖z - (1 / alpha) • (lam - mu)‖ ^ 2 =
      ‖z‖ ^ 2 - (2 / alpha) * ⟪z, lam - mu⟫_ℝ + (1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hlin : ⟪lam, P.g x + u - z⟫_ℝ + ⟪mu, z⟫_ℝ =
      ⟪lam, P.g x + u⟫_ℝ - ⟪z, lam - mu⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm (lam - mu) z, inner_sub_left]; ring
  have hinv := inv_rhoParam ha hab
  have h2 : -(beta / 2) = -(1 / (2 * rhoParam alpha beta)) + 1 / (2 * alpha) := by
    have hrho_ne : rhoParam alpha beta ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hinv
      have : 1 + alpha * beta = 0 := by field_simp [ha] at hinv; linarith
      exact hab this
    have h1 : 1 = rhoParam alpha beta * (1 / alpha + beta) := by
      rw [← hinv]; field_simp [hrho_ne]
    field_simp [ha, hrho_ne] at h1 ⊢
    nlinarith
  have hsimp : (alpha / 2) * (1 / alpha) ^ 2 = 1 / (2 * alpha) := by field_simp [ha]
  rw [add_assoc (P.f x), hlin, hsq]
  have hmid : -(beta / 2) * ‖lam - mu‖ ^ 2 =
      -(1 / (2 * rhoParam alpha beta)) * ‖lam - mu‖ ^ 2 +
        (alpha / 2) * ((1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2) := by
    rw [← mul_assoc, hsimp, h2]; ring
  have hrem : (alpha / 2) * (‖z‖ ^ 2 - 2 / alpha * ⟪z, lam - mu⟫_ℝ +
      (1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2) =
      (alpha / 2) * ‖z‖ ^ 2 - ⟪z, lam - mu⟫_ℝ +
        (alpha / 2) * ((1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2) := by
    field_simp [ha]
  linarith

/-- `optZ α λ μ` minimizes `z ↦ pplSmooth P α β x u z λ μ` over `ℝᵐ` whenever `α > 0`. -/
theorem isMinOn_pplSmooth_z {n m : ℕ} (P : FuncConstrainedProb n m)
    {alpha beta : ℝ} (ha : 0 < alpha)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun z ↦ pplSmooth P alpha beta x u z lam mu) Set.univ (optZ alpha lam mu) := by
  rw [isMinOn_iff]
  intro z _
  have hdiff : pplSmooth P alpha beta x u z lam mu -
      pplSmooth P alpha beta x u (optZ alpha lam mu) lam mu =
      (alpha / 2) * ‖z - optZ alpha lam mu‖ ^ 2 := by
    rw [pplSmooth_def, pplSmooth_def, optZ_def]
    have hsq : ‖z - (1 / alpha) • (lam - mu)‖ ^ 2 =
        ‖z‖ ^ 2 - (2 / alpha) * ⟪z, lam - mu⟫_ℝ + (1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hlin : P.f x + ⟪lam, P.g x + u - z⟫_ℝ + ⟪mu, z⟫_ℝ =
        P.f x + ⟪lam, P.g x + u⟫_ℝ - ⟪z, lam - mu⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm (lam - mu) z, inner_sub_left]; ring
    have hlin2 : P.f x + ⟪lam, P.g x + u - (1 / alpha) • (lam - mu)⟫_ℝ +
        ⟪mu, (1 / alpha) • (lam - mu)⟫_ℝ =
        P.f x + ⟪lam, P.g x + u⟫_ℝ - (1 / alpha) * ‖lam - mu‖ ^ 2 := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
      have hsub : ⟪lam, lam - mu⟫_ℝ - ⟪mu, lam - mu⟫_ℝ = ‖lam - mu‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have hsub' : -(1 / alpha * ⟪lam, lam - mu⟫_ℝ) + 1 / alpha * ⟪mu, lam - mu⟫_ℝ =
          -(1 / alpha) * ‖lam - mu‖ ^ 2 := by
        rw [← hsub]; ring
      linarith
    have hnorm : ‖(1 / alpha) • (lam - mu)‖ ^ 2 = (1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hlin, hlin2, hnorm, hsq]
    have ha_ne : alpha ≠ 0 := ha.ne'
    have hid : -⟪z, lam - mu⟫_ℝ + (alpha / 2) * ‖z‖ ^ 2 -
        (-(1 / alpha * ‖lam - mu‖ ^ 2) + (alpha / 2) * ((1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2)) =
        (alpha / 2) * (‖z‖ ^ 2 - (2 / alpha) * ⟪z, lam - mu⟫_ℝ +
          (1 / alpha) ^ 2 * ‖lam - mu‖ ^ 2) := by
      field_simp [ha_ne]; ring
    linarith
  have hnonneg : 0 ≤ (alpha / 2) * ‖z - optZ alpha lam mu‖ ^ 2 := by positivity
  linarith

/-- Exact quadratic concavity decomposition of `reducedPplSmooth` in `λ` around `optLambda`
(`eq:opt_lambda`). -/
theorem reducedPplSmooth_eq_optLambda_sub_sq {n m : ℕ} (P : FuncConstrainedProb n m)
    {alpha beta : ℝ} (hrho : rhoParam alpha beta ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    reducedPplSmooth P alpha beta x u lam mu =
      reducedPplSmooth P alpha beta x u (optLambda P (rhoParam alpha beta) x u mu) mu -
        (1 / (2 * rhoParam alpha beta)) *
          ‖lam - optLambda P (rhoParam alpha beta) x u mu‖ ^ 2 := by
  set rho := rhoParam alpha beta
  set lamStar := optLambda P rho x u mu
  rw [reducedPplSmooth_def, reducedPplSmooth_def]
  have hlamStar : lamStar = mu + rho • (P.g x + u) := optLambda_def P rho x u mu
  have hopt_diff : lamStar - mu = rho • (P.g x + u) := by
    rw [hlamStar, add_sub_cancel_left]
  have hsq : ‖lam - lamStar‖ ^ 2 =
      ‖lam - mu‖ ^ 2 - 2 * ⟪lam - mu, rho • (P.g x + u)⟫_ℝ +
        ‖rho • (P.g x + u)‖ ^ 2 := by
    have hsplit : lam - lamStar = (lam - mu) - rho • (P.g x + u) := by
      rw [hlamStar]; abel
    rw [hsplit, norm_sub_sq_real]
  have hinner_lam : ⟪lam, P.g x + u⟫_ℝ = ⟪lam - mu, P.g x + u⟫_ℝ + ⟪mu, P.g x + u⟫_ℝ := by
    rw [inner_sub_left]; ring
  have hinner_star : ⟪lamStar, P.g x + u⟫_ℝ =
      ⟪mu, P.g x + u⟫_ℝ + rho * ‖P.g x + u‖ ^ 2 := by
    rw [hlamStar, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hopt_diff, hsq, hinner_lam, hinner_star, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  change P.f x + (⟪lam - mu, P.g x + u⟫_ℝ + ⟪mu, P.g x + u⟫_ℝ) -
      1 / (2 * rho) * ‖lam - mu‖ ^ 2 =
    P.f x + (⟪mu, P.g x + u⟫_ℝ + rho * ‖P.g x + u‖ ^ 2) -
      1 / (2 * rho) * (rho ^ 2 * ‖P.g x + u‖ ^ 2) -
      1 / (2 * rho) * (‖lam - mu‖ ^ 2 - 2 * (rho * ⟪lam - mu, P.g x + u⟫_ℝ) +
        rho ^ 2 * ‖P.g x + u‖ ^ 2)
  field_simp [hrho]
  ring

/-- `optLambda P ρ x u μ` maximizes `λ ↦ reducedPplSmooth P α β x u λ μ` over `ℝᵐ` when
`0 < ρ` (`eq:opt_lambda`). -/
theorem isMaxOn_reducedPplSmooth_lam {n m : ℕ} (P : FuncConstrainedProb n m)
    {alpha beta : ℝ} (hrho : 0 < rhoParam alpha beta)
    (x : EuclideanSpace ℝ (Fin n)) (u mu : EuclideanSpace ℝ (Fin m)) :
    IsMaxOn (fun lam ↦ reducedPplSmooth P alpha beta x u lam mu) Set.univ
      (optLambda P (rhoParam alpha beta) x u mu) := by
  rw [isMaxOn_iff]
  intro lam _
  have hdec := reducedPplSmooth_eq_optLambda_sub_sq P hrho.ne' x u lam mu
  have hnonneg : 0 ≤ (1 / (2 * rhoParam alpha beta)) *
      ‖lam - optLambda P (rhoParam alpha beta) x u mu‖ ^ 2 := by positivity
  linarith

/-- Substituting `z(λ, μ) = (λ - μ) / α` into `ppalSmooth` yields `reducedPpalSmooth`
(`eq:reduced_ppal`). -/
theorem ppalSmooth_optZ_eq_reduced {n m : ℕ} (P : FuncConstrainedProb n m)
    {alpha beta : ℝ} (ha : alpha ≠ 0) (hab : 1 + alpha * beta ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    ppalSmooth P alpha beta x u (optZ alpha lam mu) lam mu =
      reducedPpalSmooth P alpha beta x u lam mu := by
  rw [ppalSmooth_def, reducedPpalSmooth_def, pplSmooth_optZ_eq_reduced P ha hab]

/-- Extended-real version of `ppalSmooth_optZ_eq_reduced` (`eq:reduced_ppal`). -/
theorem ppalLagrangian_optZ_eq_reduced {n m : ℕ} (P : FuncConstrainedProb n m)
    {alpha beta : ℝ} (ha : alpha ≠ 0) (hab : 1 + alpha * beta ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    ppalLagrangian P alpha beta x u (optZ alpha lam mu) lam mu =
      reducedPpalLagrangian P alpha beta x u lam mu := by
  rw [ppalLagrangian_def, reducedPpalLagrangian_def, ppalSmooth_optZ_eq_reduced P ha hab]

/-- Closed-form algebraic expression for `ppalSmooth` at `λ = μ + ρ(g(x) + u)` and
`z = optZ α λ μ` (`arxiv.tex:1378`). -/
theorem ppalSmooth_eq_norm_sq_diff {n m : ℕ} (P : FuncConstrainedProb n m)
    {alpha beta : ℝ} (ha : alpha ≠ 0) (hab : 1 + alpha * beta ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {u z lam mu : EuclideanSpace ℝ (Fin m)}
    (hlam : lam = mu + rhoParam alpha beta • (P.g x + u))
    (hz : z = optZ alpha lam mu) :
    ppalSmooth P alpha beta x u z lam mu =
      P.f x + (1 / (2 * rhoParam alpha beta)) * ‖lam‖ ^ 2 +
        (1 / (2 * rhoParam alpha beta)) * ‖lam - mu‖ ^ 2 -
        (1 / (2 * rhoParam alpha beta)) * ‖mu‖ ^ 2 := by
  set rho := rhoParam alpha beta
  have hrho : rho ≠ 0 := by
    intro h0
    have hinv := inv_rhoParam ha hab
    rw [show rhoParam alpha beta = 0 from h0, div_zero] at hinv
    have : 1 + alpha * beta = 0 := by field_simp [ha] at hinv; linarith
    exact hab this
  rw [hz, ppalSmooth_optZ_eq_reduced P ha hab, reducedPpalSmooth_def, reducedPplSmooth_def]
  have hgu : P.g x + u = (1 / rho) • (lam - mu) := by
    rw [hlam, add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hrho, one_smul]
  rw [hgu, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hid := two_mul_inner_eq_norm_sq lam (lam - mu)
  have hsub : lam - (lam - mu) = mu := by abel
  rw [hsub] at hid
  change P.f x + 1 / rho * ⟪lam, lam - mu⟫_ℝ - 1 / (2 * rho) * ‖lam - mu‖ ^ 2 +
      rho / 2 * ((1 / rho) ^ 2 * ‖lam - mu‖ ^ 2) =
    P.f x + 1 / (2 * rho) * ‖lam‖ ^ 2 + 1 / (2 * rho) * ‖lam - mu‖ ^ 2 -
      1 / (2 * rho) * ‖mu‖ ^ 2
  field_simp [hrho]
  nlinarith

end LagrangianReductions

/-! ### 2. Nonnegativity, Complementarity, and Telescoping of `ν_k` (`eq:nu`, `eq:nu_ppala`) -/

section AuxMultipliers

private lemma nu_proj_nonneg {m : ℕ} {u0 u1 g : EuclideanSpace ℝ (Fin m)} {tau : ℝ}
    (htau : 0 < tau)
    (hu1 : u1 = Optimization.metricProj (nonnegOrthant m) (u0 - tau • g)) :
    g + (1 / tau) • (u1 - u0) ∈ nonnegOrthant m := by
  rw [hu1, metricProj_nonnegOrthant_eq, mem_nonnegOrthant_iff]
  intro j
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, posPartVec_apply, smul_eq_mul]
  have hle : u0 j - tau * g j ≤ max 0 (u0 j - tau * g j) := le_max_right _ _
  have h1 : 0 ≤ max 0 (u0 j - tau * g j) - (u0 j - tau * g j) := sub_nonneg.mpr hle
  have h2 : g j + (1 / tau) * (max 0 (u0 j - tau * g j) - u0 j) =
      (1 / tau) * (max 0 (u0 j - tau * g j) - (u0 j - tau * g j)) := by
    field_simp [htau.ne']; ring
  rw [h2]
  exact mul_nonneg (one_div_nonneg.mpr htau.le) h1

private lemma nu_proj_mul_u_eq_zero {m : ℕ} {u0 u1 g : EuclideanSpace ℝ (Fin m)} {tau : ℝ}
    (htau : tau ≠ 0)
    (hu1 : u1 = Optimization.metricProj (nonnegOrthant m) (u0 - tau • g)) (j : Fin m) :
    (g + (1 / tau) • (u1 - u0)) j * u1 j = 0 := by
  rw [hu1, metricProj_nonnegOrthant_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, posPartVec_apply, smul_eq_mul]
  have hrew : g j + (1 / tau) * (max 0 (u0 j - tau * g j) - u0 j) =
      (1 / tau) * (max 0 (u0 j - tau * g j) - (u0 j - tau * g j)) := by
    field_simp [htau]; ring
  rw [hrew]
  rcases le_total 0 (u0 j - tau * g j) with h | h
  · rw [max_eq_right h, sub_self, mul_zero, zero_mul]
  · rw [max_eq_left h, mul_zero]

/-- Auxiliary multiplier `ν_k` for PLADA (`eq:nu`) is coordinatewise nonnegative. -/
theorem pladaNu_mem_nonnegOrthant {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectory P hp wSeq) (k : ℕ) :
    pladaNu hp.tau wSeq k ∈ nonnegOrthant m := by
  rw [pladaNu_def]
  exact nu_proj_nonneg hp.tau_pos ((isPLADATrajectory_iff P hp wSeq).mp htraj k).2.1

/-- Literal Algorithm 1 (`IsPLADATrajectoryLit`) version of `pladaNu_mem_nonnegOrthant`. -/
theorem pladaNu_mem_nonnegOrthant_lit {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectoryLit P hp wSeq) (k : ℕ) :
    pladaNu hp.tau wSeq k ∈ nonnegOrthant m := by
  rw [pladaNu_def]
  exact nu_proj_nonneg hp.tau_pos ((isPLADATrajectoryLit_iff P hp wSeq).mp htraj k).2.1

/-- Elementwise complementarity `ν_{k,j} u_{k+1,j} = 0` (`eq:elementwise_complementarity`). -/
theorem pladaNu_mul_u_eq_zero {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectory P hp wSeq) (k : ℕ) (j : Fin m) :
    pladaNu hp.tau wSeq k j * (wSeq (k + 1)).u j = 0 := by
  rw [pladaNu_def]
  exact nu_proj_mul_u_eq_zero hp.tau_pos.ne'
    ((isPLADATrajectory_iff P hp wSeq).mp htraj k).2.1 j

/-- Literal Algorithm 1 version of `pladaNu_mul_u_eq_zero`. -/
theorem pladaNu_mul_u_eq_zero_lit {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectoryLit P hp wSeq) (k : ℕ) (j : Fin m) :
    pladaNu hp.tau wSeq k j * (wSeq (k + 1)).u j = 0 := by
  rw [pladaNu_def]
  exact nu_proj_mul_u_eq_zero hp.tau_pos.ne'
    ((isPLADATrajectoryLit_iff P hp wSeq).mp htraj k).2.1 j

private lemma nu_mul_g_eq_of_lam_eq {m : ℕ} {alpha beta : ℝ} (halpha : 1 < alpha)
    (hbeta : 0 < beta) {nu g u lam mu : EuclideanSpace ℝ (Fin m)} (j : Fin m)
    (hnu : nu j * u j = 0) (hlam : lam = mu + rhoParam alpha beta • (g + u)) :
    nu j * g j = nu j * ((1 / rhoParam alpha beta) * (lam j - mu j)) := by
  have hrho := (rhoParam_pos (lt_trans zero_lt_one halpha) hbeta).ne'
  have hg : g j = -u j + (1 / rhoParam alpha beta) * (lam j - mu j) := by
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) hlam
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj
    field_simp [hrho]
    linarith
  rw [hg, mul_add, mul_neg, hnu, neg_zero, zero_add]

/-- Complementarity identity `ν_{k,j} g_j(x_{k+1}) = ν_{k,j} (λ_{k+1,j} - μ_{k+1,j}) / ρ`
(`arxiv.tex:1165`). -/
theorem pladaNu_mul_g_eq {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectory P hp wSeq) (k : ℕ) (j : Fin m) :
    pladaNu hp.tau wSeq k j * P.g (wSeq (k + 1)).x j =
      pladaNu hp.tau wSeq k j *
        ((1 / rhoParam hp.alpha hp.beta) * ((wSeq (k + 1)).lam j - (wSeq (k + 1)).mu j)) :=
  nu_mul_g_eq_of_lam_eq hp.alpha_gt_one hp.beta_pos j (pladaNu_mul_u_eq_zero htraj k j)
    ((isPLADATrajectory_iff P hp wSeq).mp htraj k).2.2.2.1

/-- Literal Algorithm 1 version of `pladaNu_mul_g_eq`. -/
theorem pladaNu_mul_g_eq_lit {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectoryLit P hp wSeq) (k : ℕ) (j : Fin m) :
    pladaNu hp.tau wSeq k j * P.g (wSeq (k + 1)).x j =
      pladaNu hp.tau wSeq k j *
        ((1 / rhoParam hp.alpha hp.beta) * ((wSeq (k + 1)).lam j - (wSeq (k + 1)).mu j)) :=
  nu_mul_g_eq_of_lam_eq hp.alpha_gt_one hp.beta_pos j (pladaNu_mul_u_eq_zero_lit htraj k j)
    ((isPLADATrajectoryLit_iff P hp wSeq).mp htraj k).2.2.2.1

private lemma ppalaNu_eq_proj_grad {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq) (k : ℕ) :
    ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k =
      ((wSeq k).lam + rhoParam hp.alpha hp.beta • (P.g (wSeq (k + 1)).x + (wSeq k).u)) +
        (1 / hp.tau) • ((wSeq (k + 1)).u - (wSeq k).u) := by
  set rho := rhoParam hp.alpha hp.beta
  have hlam : (wSeq (k + 1)).lam =
      (wSeq (k + 1)).mu + rho • (P.g (wSeq (k + 1)).x + (wSeq (k + 1)).u) :=
    ((isPPALATrajectory_iff P hp wSeq).mp htraj k).2.2.2.1
  rw [ppalaNu_def]
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) hlam
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
  linarith

/-- Auxiliary multiplier `ν_k` for PPALA (`eq:nu_ppala`) is coordinatewise nonnegative. -/
theorem ppalaNu_mem_nonnegOrthant {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq) (k : ℕ) :
    ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k ∈ nonnegOrthant m := by
  rw [ppalaNu_eq_proj_grad htraj k]
  exact nu_proj_nonneg hp.tau_pos ((isPPALATrajectory_iff P hp wSeq).mp htraj k).2.1

/-- Elementwise complementarity `ν_{k,j} u_{k+1,j} = 0` for PPALA (`arxiv.tex:1556`). -/
theorem ppalaNu_mul_u_eq_zero {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq) (k : ℕ) (j : Fin m) :
    ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k j * (wSeq (k + 1)).u j = 0 := by
  rw [ppalaNu_eq_proj_grad htraj k]
  exact nu_proj_mul_u_eq_zero hp.tau_pos.ne'
    ((isPPALATrajectory_iff P hp wSeq).mp htraj k).2.1 j

/-- Complementarity identity `ν_{k,j} g_j(x_{k+1}) = ν_{k,j} (λ_{k+1,j} - μ_{k+1,j}) / ρ`
for PPALA. -/
theorem ppalaNu_mul_g_eq {n m : ℕ} {P : FuncConstrainedProb n m} {Ll Mg : ℝ}
    {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPPALATrajectory P hp wSeq) (k : ℕ) (j : Fin m) :
    ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k j * P.g (wSeq (k + 1)).x j =
      ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k j *
        ((1 / rhoParam hp.alpha hp.beta) * ((wSeq (k + 1)).lam j - (wSeq (k + 1)).mu j)) :=
  nu_mul_g_eq_of_lam_eq hp.alpha_gt_one hp.beta_pos j (ppalaNu_mul_u_eq_zero htraj k j)
    ((isPPALATrajectory_iff P hp wSeq).mp htraj k).2.2.2.1

/-- Exact telescoping formula `(1/T) ∑_{k=0}^{T-1} (ν_k - λ_k) = (1/(τ T)) (u_T - u_0)`
(`arxiv.tex:1135`). -/
theorem pladaNu_avg_sub_lam_avg_eq {n m : ℕ} (tau : ℝ)
    (wSeq : ℕ → AlgoState n m) (T : ℕ) :
    (1 / (T : ℝ)) • ∑ k ∈ Finset.range T, (pladaNu tau wSeq k - (wSeq k).lam) =
      (1 / (tau * (T : ℝ))) • ((wSeq T).u - (wSeq 0).u) := by
  have hterm : ∀ k : ℕ,
      pladaNu tau wSeq k - (wSeq k).lam = (1 / tau) • ((wSeq (k + 1)).u - (wSeq k).u) := by
    intro k
    rw [pladaNu_def, add_sub_cancel_left]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_range_sub (fun k ↦ (wSeq k).u) T, smul_smul]
  congr 1
  ring

end AuxMultipliers

/-! ### 3. PLADA Supporting Lemmas and Ergodic Primal Convergence -/

section PLADALemmas

private lemma plada_sigma_bounds {m : ℕ} {rho sigma0 delta : ℝ}
    (hrho : 0 < rho) (hsig0 : 0 < sigma0) (hdelta : 0 ≤ delta)
    (lam mu : EuclideanSpace ℝ (Fin m)) :
    let sig := pladaSigma rho sigma0 delta lam mu
    0 ≤ sig / rho ∧
      (sig / rho) * ‖lam - mu‖ ^ 2 ≤ delta ∧
      (sig ^ 2 / rho ^ 2) * ‖lam - mu‖ ^ 2 ≤ delta ^ 2 / 4 := by
  dsimp only
  set t := ‖lam - mu‖ ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have ht1 : 0 < t + 1 := by linarith
  have hsig_nn : 0 ≤ pladaSigma rho sigma0 delta lam mu := by
    rw [pladaSigma_def]
    exact le_min hsig0.le (div_nonneg (mul_nonneg hrho.le hdelta) ht1.le)
  have hsig_le : pladaSigma rho sigma0 delta lam mu ≤ rho * delta / (t + 1) := by
    rw [pladaSigma_def]; exact min_le_right _ _
  have hsr_le : pladaSigma rho sigma0 delta lam mu / rho ≤ delta / (t + 1) := by
    rw [div_le_div_iff₀ hrho ht1]
    have hmul := (le_div_iff₀ ht1).mp hsig_le
    linarith
  have hsr_nn : 0 ≤ pladaSigma rho sigma0 delta lam mu / rho := div_nonneg hsig_nn hrho.le
  refine ⟨hsr_nn, ?_, ?_⟩
  · calc (pladaSigma rho sigma0 delta lam mu / rho) * t
        ≤ (delta / (t + 1)) * t := mul_le_mul_of_nonneg_right hsr_le ht
      _ = delta * (t / (t + 1)) := by ring
      _ ≤ delta * 1 := mul_le_mul_of_nonneg_left ((div_le_one ht1).mpr (by linarith)) hdelta
      _ = delta := mul_one _
  · have hsq : (pladaSigma rho sigma0 delta lam mu / rho) ^ 2 ≤ (delta / (t + 1)) ^ 2 :=
      pow_le_pow_left₀ hsr_nn hsr_le 2
    calc (pladaSigma rho sigma0 delta lam mu ^ 2 / rho ^ 2) * t
        = (pladaSigma rho sigma0 delta lam mu / rho) ^ 2 * t := by ring
      _ ≤ (delta / (t + 1)) ^ 2 * t := mul_le_mul_of_nonneg_right hsq ht
      _ = delta ^ 2 * (t / (t + 1) ^ 2) := by rw [div_pow]; ring
      _ ≤ delta ^ 2 * (1 / 4) :=
          mul_le_mul_of_nonneg_left (div_sq_add_one_le_quarter ht) (sq_nonneg _)
      _ = delta ^ 2 / 4 := by ring

/-- Every minimizer of the PLADA `x`-subproblem (`eq:x_update`) lies in `dom(r)`. -/
theorem plada_mem_effDom {n m : ℕ} {P : FuncConstrainedProb n m} {eta : ℝ}
    {xk x1 : EuclideanSpace ℝ (Fin n)} {lamk : EuclideanSpace ℝ (Fin m)}
    (hne : (effDom P.r).Nonempty)
    (hmin : IsMinOn (pladaXSubprobObj P eta xk lamk) Set.univ x1) :
    x1 ∈ effDom P.r := by
  rw [mem_effDom_iff]
  obtain ⟨y, hy⟩ := hne
  rw [mem_effDom_iff] at hy
  rw [isMinOn_iff] at hmin
  have hle := hmin y (Set.mem_univ y)
  rw [pladaXSubprobObj_def, pladaXSubprobObj_def] at hle
  intro htop
  rw [htop, EReal.coe_add_top, top_le_iff] at hle
  exact EReal.add_ne_top (EReal.coe_ne_top _) hy hle

/-- Every iterate `x_k` along an `IsPLADATrajectory` lies in `dom(r)` when `x_0 ∈ dom(r)`. -/
theorem plada_traj_mem_effDom {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectory P hp wSeq) (hx0 : (wSeq 0).x ∈ effDom P.r) (k : ℕ) :
    (wSeq k).x ∈ effDom P.r := by
  cases k with
  | zero => exact hx0
  | succ k =>
      exact plada_mem_effDom ⟨(wSeq 0).x, hx0⟩
        ((isPLADATrajectory_iff P hp wSeq).mp htraj k).1

/-- Every iterate `x_k` along an `IsPLADATrajectoryLit` lies in `dom(r)` when `x_0 ∈ dom(r)`. -/
theorem plada_lit_traj_mem_effDom {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectoryLit P hp wSeq) (hx0 : (wSeq 0).x ∈ effDom P.r) (k : ℕ) :
    (wSeq k).x ∈ effDom P.r := by
  cases k with
  | zero => exact hx0
  | succ k =>
      exact plada_mem_effDom ⟨(wSeq 0).x, hx0⟩
        ((isPLADATrajectoryLit_iff P hp wSeq).mp htraj k).1

/-- Every slack iterate `u_k` along an `IsPLADATrajectory` stays in `ℝᵐ_+` when
`u_0 ∈ ℝᵐ_+`. -/
theorem plada_traj_u_mem {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectory P hp wSeq) (hu0 : (wSeq 0).u ∈ nonnegOrthant m) (k : ℕ) :
    (wSeq k).u ∈ nonnegOrthant m := by
  cases k with
  | zero => exact hu0
  | succ k =>
      rw [((isPLADATrajectory_iff P hp wSeq).mp htraj k).2.1]
      exact Optimization.metricProj_mem (nonempty_nonnegOrthant m)
        (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) _

/-- Every dual iterate `λ_k` along an `IsPLADATrajectory` satisfies `λ_k = optLambda` when
`λ_0 = optLambda`. -/
theorem plada_traj_lam_eq {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectory P hp wSeq)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu) (k : ℕ) :
    (wSeq k).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq k).x (wSeq k).u (wSeq k).mu := by
  cases k with
  | zero => exact hlam0
  | succ k =>
      rw [optLambda_def]
      exact ((isPLADATrajectory_iff P hp wSeq).mp htraj k).2.2.2.1

private lemma plada_mu_relations {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (htraj : IsPLADATrajectory P hp wSeq) (k : ℕ) :
    ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 =
        (pladaSigma (rhoParam hp.alpha hp.beta) hp.sigma0 (pladaDelta hp.kappa k)
            (wSeq k).lam (wSeq k).mu ^ 2 / rhoParam hp.alpha hp.beta ^ 2) *
          ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 ≤ pladaDelta hp.kappa k ^ 2 / 4 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 =
        (1 - pladaSigma (rhoParam hp.alpha hp.beta) hp.sigma0 (pladaDelta hp.kappa k)
            (wSeq k).lam (wSeq k).mu / rhoParam hp.alpha hp.beta) ^ 2 *
          ‖(wSeq k).mu - (wSeq k).lam‖ ^ 2 := by
  set rho := rhoParam hp.alpha hp.beta
  set delta := pladaDelta hp.kappa k
  set sig := pladaSigma rho hp.sigma0 delta (wSeq k).lam (wSeq k).mu
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hkap := hp.kappa_pos
  have hdelta : 0 ≤ delta := by dsimp only [delta]; rw [pladaDelta_def]; positivity
  have hstep := (isPLADATrajectory_iff P hp wSeq).mp htraj k
  have hmu : (wSeq (k + 1)).mu - (wSeq k).mu = (sig / rho) • ((wSeq k).lam - (wSeq k).mu) := by
    rw [hstep.2.2.1, add_sub_cancel_left]
  have h1 : ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 =
      (sig ^ 2 / rho ^ 2) * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 := by
    rw [hmu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
  have hsig := plada_sigma_bounds hrho hp.sigma0_pos hdelta (wSeq k).lam (wSeq k).mu
  have h2 : ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 ≤ delta ^ 2 / 4 := by
    rw [h1]; exact hsig.2.2
  have h3 : ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 =
      (1 - sig / rho) ^ 2 * ‖(wSeq k).mu - (wSeq k).lam‖ ^ 2 := by
    have hdiff : (wSeq (k + 1)).mu - (wSeq k).lam =
        (1 - sig / rho) • ((wSeq k).mu - (wSeq k).lam) := by
      rw [hstep.2.2.1]; dsimp only [sig, rho]; module
    rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact ⟨h1, h2, h3⟩

private lemma plada_lam_diff_sq_le {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hMg : HasBoundedSubgradG P Mg) (htraj : IsPLADATrajectory P hp wSeq)
    {k : ℕ} (hxk : (wSeq k).x ∈ effDom P.r) (hxk1 : (wSeq (k + 1)).x ∈ effDom P.r)
    (hlamk : (wSeq k).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq k).x (wSeq k).u (wSeq k).mu) :
    let rho := rhoParam hp.alpha hp.beta
    let delta := pladaDelta hp.kappa k
    let sig := pladaSigma rho hp.sigma0 delta (wSeq k).lam (wSeq k).mu
    ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 ≤
      3 * rho ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
        3 * rho ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
        3 * (sig ^ 2 / rho ^ 2) * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 := by
  dsimp only
  set rho := rhoParam hp.alpha hp.beta
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hstep := (isPLADATrajectory_iff P hp wSeq).mp htraj k
  have h1 := (plada_mu_relations htraj k).1
  have hlamk1 : (wSeq (k + 1)).lam =
      (wSeq (k + 1)).mu + rho • (P.g (wSeq (k + 1)).x + (wSeq (k + 1)).u) := hstep.2.2.2.1
  rw [optLambda_def] at hlamk
  have hsplit : (wSeq (k + 1)).lam - (wSeq k).lam =
      rho • (P.g (wSeq (k + 1)).x - P.g (wSeq k).x) +
        rho • ((wSeq (k + 1)).u - (wSeq k).u) +
        ((wSeq (k + 1)).mu - (wSeq k).mu) := by
    rw [hlamk1, hlamk]; dsimp only [rho]; module
  have htri := norm_add_three_sq_le (rho • (P.g (wSeq (k + 1)).x - P.g (wSeq k).x))
    (rho • ((wSeq (k + 1)).u - (wSeq k).u)) ((wSeq (k + 1)).mu - (wSeq k).mu)
  have hglip : ‖P.g (wSeq (k + 1)).x - P.g (wSeq k).x‖ ≤
      Mg * ‖(wSeq (k + 1)).x - (wSeq k).x‖ :=
    (hasBoundedSubgradG_iff.mp hMg).2.2.2.2 _ hxk1 _ hxk
  have hgn : ‖rho • (P.g (wSeq (k + 1)).x - P.g (wSeq k).x)‖ ^ 2 ≤
      rho ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hrho.le, mul_pow]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hglip 2
    calc rho ^ 2 * ‖P.g (wSeq (k + 1)).x - P.g (wSeq k).x‖ ^ 2
        ≤ rho ^ 2 * (Mg * ‖(wSeq (k + 1)).x - (wSeq k).x‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = rho ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 := by ring
  have hun : ‖rho • ((wSeq (k + 1)).u - (wSeq k).u)‖ ^ 2 =
      rho ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hrho.le, mul_pow]
  rw [← hsplit] at htri
  nlinarith [h1, hgn, hun]

/-- Iterate relations for PLADA (`lem_iterates_relations_plada`, `eq:lem_iter_rel_plada_1`–
`eq:lem_iter_rel_plada_3`, `arxiv.tex:766-775`) for all `k ≥ 0`. -/
theorem lem_iterates_relations_plada {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hMg : HasBoundedSubgradG P Mg) (htraj : IsPLADATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (k : ℕ) :
    let rho := rhoParam hp.alpha hp.beta
    let delta := pladaDelta hp.kappa k
    let sig := pladaSigma rho hp.sigma0 delta (wSeq k).lam (wSeq k).mu
    ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 =
        (sig ^ 2 / rho ^ 2) * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 ≤ delta ^ 2 / 4 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 =
        (1 - sig / rho) ^ 2 * ‖(wSeq k).mu - (wSeq k).lam‖ ^ 2 ∧
      ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 ≤
        3 * rho ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
          3 * rho ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
          3 * (sig ^ 2 / rho ^ 2) * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 :=
  have hm := plada_mu_relations htraj k
  have hl := plada_lam_diff_sq_le hMg htraj (plada_traj_mem_effDom htraj hx0 k)
    (plada_traj_mem_effDom htraj hx0 (k + 1)) (plada_traj_lam_eq htraj hlam0 k)
  ⟨hm.1, hm.2.1, hm.2.2, hl⟩

/-- Iterate relations for PLADA (`lem_iterates_relations_plada`) for `k ≥ 1`, without
requiring initialization consistency at `k = 0`. -/
theorem lem_iterates_relations_plada_ge_one {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hne : (effDom P.r).Nonempty) (hMg : HasBoundedSubgradG P Mg)
    (htraj : IsPLADATrajectory P hp wSeq) {k : ℕ} (hk : 1 ≤ k) :
    let rho := rhoParam hp.alpha hp.beta
    let delta := pladaDelta hp.kappa k
    let sig := pladaSigma rho hp.sigma0 delta (wSeq k).lam (wSeq k).mu
    ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 =
        (sig ^ 2 / rho ^ 2) * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 ≤ delta ^ 2 / 4 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 =
        (1 - sig / rho) ^ 2 * ‖(wSeq k).mu - (wSeq k).lam‖ ^ 2 ∧
      ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 ≤
        3 * rho ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
          3 * rho ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
          3 * (sig ^ 2 / rho ^ 2) * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 := by
  cases k with
  | zero => omega
  | succ k0 =>
      have hxk : (wSeq k0.succ).x ∈ effDom P.r :=
        plada_mem_effDom hne ((isPLADATrajectory_iff P hp wSeq).mp htraj k0).1
      have hxk1 : (wSeq (k0.succ + 1)).x ∈ effDom P.r :=
        plada_mem_effDom hne ((isPLADATrajectory_iff P hp wSeq).mp htraj (k0 + 1)).1
      have hlamk : (wSeq k0.succ).lam = optLambda P (rhoParam hp.alpha hp.beta)
          (wSeq k0.succ).x (wSeq k0.succ).u (wSeq k0.succ).mu := by
        rw [optLambda_def]
        exact ((isPLADATrajectory_iff P hp wSeq).mp htraj k0).2.2.2.1
      have hm := plada_mu_relations htraj k0.succ
      have hl := plada_lam_diff_sq_le hMg htraj hxk hxk1 hlamk
      exact ⟨hm.1, hm.2.1, hm.2.2, hl⟩

/-- Literal Algorithm 1 (`IsPLADATrajectoryLit`) version of `lem_iterates_relations_plada` when
`ρ = 1`. -/
theorem lem_iterates_relations_plada_lit {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hrho : rhoParam hp.alpha hp.beta = 1)
    (hMg : HasBoundedSubgradG P Mg) (htraj : IsPLADATrajectoryLit P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r)
    (hlam0 : (wSeq 0).lam = optLambda P 1 (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (k : ℕ) :
    let delta := pladaDelta hp.kappa k
    let sig := pladaSigma 1 hp.sigma0 delta (wSeq k).lam (wSeq k).mu
    ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 = sig ^ 2 * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).mu‖ ^ 2 ≤ delta ^ 2 / 4 ∧
      ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 =
        (1 - sig) ^ 2 * ‖(wSeq k).mu - (wSeq k).lam‖ ^ 2 ∧
      ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 ≤
        3 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
          3 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
          3 * sig ^ 2 * ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2 := by
  have htraj' := (isPLADATrajectory_iff_lit_of_rho_eq_one P hp hrho wSeq).mpr htraj
  have h := lem_iterates_relations_plada hMg htraj' hx0 (by simpa [hrho] using hlam0) k
  simpa [hrho] using h

private lemma lem_one_iter_ppl_part1 {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (htraj : IsPLADATrajectory P hp wSeq)
    {k : ℕ} (hxk : (wSeq k).x ∈ effDom P.r) (hxk1 : (wSeq (k + 1)).x ∈ effDom P.r)
    (huk : (wSeq k).u ∈ nonnegOrthant m) :
    reducedPplSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u
        (wSeq k).lam (wSeq k).mu + (P.r (wSeq (k + 1)).x).toReal -
      (reducedPplSmooth P hp.alpha hp.beta (wSeq k).x (wSeq k).u
        (wSeq k).lam (wSeq k).mu + (P.r (wSeq k).x).toReal) ≤
      -((1 / 2) * (1 / hp.eta - Lf)) * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 -
        (1 / (2 * hp.tau)) * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 := by
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  have hstep := (isPLADATrajectory_iff P hp wSeq).mp htraj k
  have hr' := isProperClosedConvex_iff.mp hr
  have hLf' := hasLipschitzGradF_iff.mp hLf
  have hmin := hstep.1
  rw [isMinOn_iff] at hmin
  have hxmin_ereal := hmin wk.x (Set.mem_univ wk.x)
  change pladaXSubprobObj P hp.eta wk.x wk.lam wk1.x ≤
    pladaXSubprobObj P hp.eta wk.x wk.lam wk.x at hxmin_ereal
  rw [pladaXSubprobObj_def, pladaXSubprobObj_def] at hxmin_ereal
  have hxk_coe : ((P.r wk.x).toReal : EReal) = P.r wk.x :=
    EReal.coe_toReal (mem_effDom_iff.mp hxk) (hr'.1.ne_bot wk.x)
  have hxk1_coe : ((P.r wk1.x).toReal : EReal) = P.r wk1.x :=
    EReal.coe_toReal (mem_effDom_iff.mp hxk1) (hr'.1.ne_bot wk1.x)
  rw [← hxk_coe, ← hxk1_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    at hxmin_ereal
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hxmin_ereal
  have hx_ineq : ⟪∇ P.f wk.x, wk1.x - wk.x⟫_ℝ + ⟪wk.lam, P.g wk1.x - P.g wk.x⟫_ℝ +
      (P.r wk1.x).toReal - (P.r wk.x).toReal ≤
      -(1 / (2 * hp.eta)) * ‖wk1.x - wk.x‖ ^ 2 := by
    rw [inner_sub_right, inner_sub_right]; linarith
  have hf_desc : P.f wk1.x - P.f wk.x - ⟪∇ P.f wk.x, wk1.x - wk.x⟫_ℝ ≤
      (Lf / 2) * ‖wk1.x - wk.x‖ ^ 2 :=
    convex_descent_of_hasGradientAt (convex_effDom hr) hxk hxk1
      (fun z hz ↦ (hLf'.2.1 z hz).hasGradientAt) hLf'.2.2
  have hu_proj : ⟪wk.u - hp.tau • wk.lam - wk1.u, wk.u - wk1.u⟫_ℝ ≤ 0 := by
    have hpj := Optimization.inner_sub_metricProj_le_zero (nonempty_nonnegOrthant m)
      (isClosed_nonnegOrthant m) (convex_nonnegOrthant m) (wk.u - hp.tau • wk.lam) huk
    have hu1 := hstep.2.1
    rw [← hu1] at hpj
    exact hpj
  have hu_ineq : ⟪wk.lam, wk1.u - wk.u⟫_ℝ ≤ -(1 / (2 * hp.tau)) * ‖wk1.u - wk.u‖ ^ 2 := by
    have h1 : ‖wk1.u - wk.u‖ ^ 2 + hp.tau * ⟪wk.lam, wk1.u - wk.u⟫_ℝ ≤ 0 := by
      have hid : ⟪wk.u - hp.tau • wk.lam - wk1.u, wk.u - wk1.u⟫_ℝ =
          ‖wk1.u - wk.u‖ ^ 2 + hp.tau * ⟪wk.lam, wk1.u - wk.u⟫_ℝ := by
        rw [show wk.u - hp.tau • wk.lam - wk1.u = (wk.u - wk1.u) - hp.tau • wk.lam by abel,
          inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev, real_inner_smul_left,
          show wk.u - wk1.u = -(wk1.u - wk.u) by abel, inner_neg_right, real_inner_comm]
        ring
      linarith
    have h2 : ⟪wk.lam, wk1.u - wk.u⟫_ℝ ≤ -(1 / hp.tau) * ‖wk1.u - wk.u‖ ^ 2 := by
      rw [neg_mul, le_neg, one_div_mul_eq_div, div_le_iff₀ hp.tau_pos]
      linarith
    have htau2 : (1 / (2 * hp.tau)) ≤ 1 / hp.tau := by
      have ht : 0 < hp.tau := hp.tau_pos
      rw [div_le_div_iff₀ (by positivity) ht]
      linarith
    have h3 : -(1 / hp.tau) * ‖wk1.u - wk.u‖ ^ 2 ≤
        -(1 / (2 * hp.tau)) * ‖wk1.u - wk.u‖ ^ 2 := by
      nlinarith [sq_nonneg ‖wk1.u - wk.u‖]
    linarith
  rw [reducedPplSmooth_def, reducedPplSmooth_def]
  have hid : (P.f wk1.x + ⟪wk.lam, P.g wk1.x + wk1.u⟫_ℝ -
        1 / (2 * rhoParam hp.alpha hp.beta) * ‖wk.lam - wk.mu‖ ^ 2 + (P.r wk1.x).toReal) -
      (P.f wk.x + ⟪wk.lam, P.g wk.x + wk.u⟫_ℝ -
        1 / (2 * rhoParam hp.alpha hp.beta) * ‖wk.lam - wk.mu‖ ^ 2 + (P.r wk.x).toReal) =
      (⟪∇ P.f wk.x, wk1.x - wk.x⟫_ℝ + ⟪wk.lam, P.g wk1.x - P.g wk.x⟫_ℝ +
        (P.r wk1.x).toReal - (P.r wk.x).toReal) +
        (P.f wk1.x - P.f wk.x - ⟪∇ P.f wk.x, wk1.x - wk.x⟫_ℝ) +
        ⟪wk.lam, wk1.u - wk.u⟫_ℝ := by
    simp only [inner_add_right, inner_sub_right]; ring
  rw [hid]
  have hexp : -(1 / (2 * hp.eta)) * ‖wk1.x - wk.x‖ ^ 2 + (Lf / 2) * ‖wk1.x - wk.x‖ ^ 2 =
      -((1 / 2) * (1 / hp.eta - Lf)) * ‖wk1.x - wk.x‖ ^ 2 := by ring
  linarith

private lemma lem_one_iter_ppl_part2 {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hMg : HasBoundedSubgradG P Mg) (htraj : IsPLADATrajectory P hp wSeq)
    {k : ℕ} (hxk : (wSeq k).x ∈ effDom P.r) (hxk1 : (wSeq (k + 1)).x ∈ effDom P.r)
    (hlamk : (wSeq k).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq k).x (wSeq k).u (wSeq k).mu) :
    let rho := rhoParam hp.alpha hp.beta
    let delta := pladaDelta hp.kappa k
    reducedPplSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u
        (wSeq (k + 1)).lam (wSeq (k + 1)).mu -
      reducedPplSmooth P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u
        (wSeq k).lam (wSeq k).mu ≤
      (1 / 2) * (3 * rho * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
        3 * rho * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) +
        (delta ^ 2 / (2 * rho) + delta / rho) := by
  dsimp only
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  set rho := rhoParam hp.alpha hp.beta
  set delta := pladaDelta hp.kappa k
  set sig := pladaSigma rho hp.sigma0 delta wk.lam wk.mu
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hdelta : 0 ≤ delta := by
    dsimp only [delta]
    rw [pladaDelta_def]
    exact div_nonneg hp.kappa_pos.le (by positivity)
  have hstep := (isPLADATrajectory_iff P hp wSeq).mp htraj k
  have hm := plada_mu_relations htraj k
  have hl := plada_lam_diff_sq_le hMg htraj hxk hxk1 hlamk
  have hsig := plada_sigma_bounds hrho hp.sigma0_pos hdelta wk.lam wk.mu
  have hgu : P.g wk1.x + wk1.u = (1 / rho) • (wk1.lam - wk1.mu) := by
    rw [hstep.2.2.2.1, add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hrho.ne',
      one_smul]
  have hinner : ⟪wk1.lam - wk.lam, P.g wk1.x + wk1.u⟫_ℝ =
      (1 / (2 * rho)) *
        (‖wk1.lam - wk.lam‖ ^ 2 + ‖wk1.lam - wk1.mu‖ ^ 2 - ‖wk1.mu - wk.lam‖ ^ 2) := by
    rw [hgu, inner_smul_right]
    have hid := two_mul_inner_eq_norm_sq (wk1.lam - wk.lam) (wk1.lam - wk1.mu)
    have hsub : (wk1.lam - wk.lam) - (wk1.lam - wk1.mu) = wk1.mu - wk.lam := by abel
    rw [hsub] at hid
    rw [show ⟪wk1.lam - wk.lam, wk1.lam - wk1.mu⟫_ℝ =
      (1 / 2) * (‖wk1.lam - wk.lam‖ ^ 2 +
        ‖wk1.lam - wk1.mu‖ ^ 2 - ‖wk1.mu - wk.lam‖ ^ 2) by linarith]
    ring
  rw [reducedPplSmooth_def, reducedPplSmooth_def]
  have hdiff : (P.f wk1.x + ⟪wk1.lam, P.g wk1.x + wk1.u⟫_ℝ -
        1 / (2 * rho) * ‖wk1.lam - wk1.mu‖ ^ 2) -
      (P.f wk1.x + ⟪wk.lam, P.g wk1.x + wk1.u⟫_ℝ -
        1 / (2 * rho) * ‖wk.lam - wk.mu‖ ^ 2) =
      (1 / (2 * rho)) *
        (‖wk1.lam - wk.lam‖ ^ 2 - ‖wk1.mu - wk.lam‖ ^ 2 + ‖wk.lam - wk.mu‖ ^ 2) := by
    have hl : (P.f wk1.x + ⟪wk1.lam, P.g wk1.x + wk1.u⟫_ℝ -
          1 / (2 * rho) * ‖wk1.lam - wk1.mu‖ ^ 2) -
        (P.f wk1.x + ⟪wk.lam, P.g wk1.x + wk1.u⟫_ℝ -
          1 / (2 * rho) * ‖wk.lam - wk.mu‖ ^ 2) =
        ⟪wk1.lam - wk.lam, P.g wk1.x + wk1.u⟫_ℝ -
          1 / (2 * rho) * ‖wk1.lam - wk1.mu‖ ^ 2 + 1 / (2 * rho) * ‖wk.lam - wk.mu‖ ^ 2 := by
      rw [inner_sub_left]; linarith
    rw [hl, hinner]; ring
  rw [hdiff]
  have hnorm_rev : ‖wk.mu - wk.lam‖ ^ 2 = ‖wk.lam - wk.mu‖ ^ 2 := by rw [norm_sub_rev]
  have hcomb : ‖wk1.lam - wk.lam‖ ^ 2 - ‖wk1.mu - wk.lam‖ ^ 2 + ‖wk.lam - wk.mu‖ ^ 2 ≤
      3 * rho ^ 2 * Mg ^ 2 * ‖wk1.x - wk.x‖ ^ 2 + 3 * rho ^ 2 * ‖wk1.u - wk.u‖ ^ 2 +
        (2 * (sig ^ 2 / rho ^ 2) * ‖wk.lam - wk.mu‖ ^ 2 +
          2 * (sig / rho) * ‖wk.lam - wk.mu‖ ^ 2) := by
    have h4 := hl; have h3 := hm.2.2
    dsimp only [wk, wk1, rho, delta, sig] at h3 h4 hnorm_rev ⊢
    rw [hnorm_rev] at h3
    set S := pladaSigma (rhoParam hp.alpha hp.beta) hp.sigma0 (pladaDelta hp.kappa k)
      (wSeq k).lam (wSeq k).mu / rhoParam hp.alpha hp.beta
    set N := ‖(wSeq k).lam - (wSeq k).mu‖ ^ 2
    have h4' : ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 ≤
        3 * rhoParam hp.alpha hp.beta ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
          3 * rhoParam hp.alpha hp.beta ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
          3 * (S ^ 2) * N := by simpa [S, N, div_pow] using h4
    have hsq_nn : 0 ≤ S ^ 2 * N := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hexp : -(1 - S) ^ 2 * N + N = 2 * S * N - S ^ 2 * N := by ring
    have hexp2 : 2 * (S ^ 2) * N + 2 * S * N = 3 * (S ^ 2) * N + (2 * S * N - S ^ 2 * N) := by ring
    rw [← div_pow]
    change ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 - ‖(wSeq (k + 1)).mu - (wSeq k).lam‖ ^ 2 + N ≤
      3 * rhoParam hp.alpha hp.beta ^ 2 * Mg ^ 2 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
        3 * rhoParam hp.alpha hp.beta ^ 2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
        (2 * (S ^ 2) * N + 2 * S * N)
    rw [h3, show ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 - (1 - S) ^ 2 * N + N =
      ‖(wSeq (k + 1)).lam - (wSeq k).lam‖ ^ 2 + (-(1 - S) ^ 2 * N + N) by ring, hexp, hexp2]
    linarith
  have herr : (1 / (2 * rho)) * (2 * (sig ^ 2 / rho ^ 2) * ‖wk.lam - wk.mu‖ ^ 2 +
      2 * (sig / rho) * ‖wk.lam - wk.mu‖ ^ 2) ≤ delta ^ 2 / (2 * rho) + delta / rho := by
    have hmul : (1 / (2 * rho)) * (2 * (sig ^ 2 / rho ^ 2) * ‖wk.lam - wk.mu‖ ^ 2 +
        2 * (sig / rho) * ‖wk.lam - wk.mu‖ ^ 2) ≤
        (1 / (2 * rho)) * (2 * (delta ^ 2 / 4) + 2 * delta) :=
      mul_le_mul_of_nonneg_left (by linarith [hsig.2.1, hsig.2.2]) (by positivity)
    have hrhs : (1 / (2 * rho)) * (2 * (delta ^ 2 / 4) + 2 * delta) =
        delta ^ 2 / (4 * rho) + delta / rho := by field_simp [hrho.ne']
    have hquart : delta ^ 2 / (4 * rho) ≤ delta ^ 2 / (2 * rho) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg delta]
    linarith
  have hscale : (1 / (2 * rho)) *
      (3 * rho ^ 2 * Mg ^ 2 * ‖wk1.x - wk.x‖ ^ 2 + 3 * rho ^ 2 * ‖wk1.u - wk.u‖ ^ 2) =
      (1 / 2) * (3 * rho * Mg ^ 2 * ‖wk1.x - wk.x‖ ^ 2 + 3 * rho * ‖wk1.u - wk.u‖ ^ 2) := by
    field_simp [hrho.ne']
  have htot := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (2 * rho))
  rw [mul_add _ _ (2 * (sig ^ 2 / rho ^ 2) * ‖wk.lam - wk.mu‖ ^ 2 +
    2 * (sig / rho) * ‖wk.lam - wk.mu‖ ^ 2), hscale] at htot
  linarith

/-- One-iteration approximate decrease of the P-Lagrangian `ℒ_{αβ}` under PLADA
(`lem_one_iter_ppl`, `arxiv.tex:800-806`). -/
theorem lem_one_iter_ppl {n m : ℕ} {P : FuncConstrainedProb n m} {Lf Mg : ℝ}
    {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hMg : HasBoundedSubgradG P Mg) (htraj : IsPLADATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (k : ℕ) :
    let rho := rhoParam hp.alpha hp.beta
    let C1 := (1 / 2) * (1 / hp.eta - Lf - 3 * rho * Mg ^ 2)
    let C2 := (1 / 2) * (1 / hp.tau - 3 * rho)
    let delta := pladaDelta hp.kappa k
    0 < C1 ∧ 0 < C2 ∧
      (pplLagrangian P hp.alpha hp.beta (wSeq (k + 1)).x (wSeq (k + 1)).u
          (wSeq (k + 1)).z (wSeq (k + 1)).lam (wSeq (k + 1)).mu).toReal -
        (pplLagrangian P hp.alpha hp.beta (wSeq k).x (wSeq k).u
          (wSeq k).z (wSeq k).lam (wSeq k).mu).toReal ≤
        -C1 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 -
          C2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
          (delta ^ 2 / (2 * rho) + delta / rho) := by
  dsimp only
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  set rho := rhoParam hp.alpha hp.beta
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have halpha : 0 < hp.alpha := lt_trans zero_lt_one hp.alpha_gt_one
  have hb := hp.beta_pos
  have hab : 1 + hp.alpha * hp.beta ≠ 0 := by positivity
  have hLf_pos : 0 < Lf := (hasLipschitzGradF_iff.mp hLf).1
  have hMg_pos : 0 < Mg := (hasBoundedSubgradG_iff.mp hMg).1
  have hC1 : 0 < (1 / 2) * (1 / hp.eta - Lf - 3 * rho * Mg ^ 2) := by
    have hden : 0 < Lf + 3 * rho * Mg ^ 2 := by positivity
    have hlt : Lf + 3 * rho * Mg ^ 2 < 1 / hp.eta := by
      rw [lt_div_iff₀ hp.eta_pos]
      exact (lt_div_iff₀' hden).mp hp.eta_lt
    linarith
  have hC2 : 0 < (1 / 2) * (1 / hp.tau - 3 * rho) := by
    have hden : 0 < 3 * rho := by positivity
    have hlt : 3 * rho < 1 / hp.tau := by
      rw [lt_div_iff₀ hp.tau_pos]
      exact (lt_div_iff₀' hden).mp hp.tau_lt
    linarith
  refine ⟨hC1, hC2, ?_⟩
  have hr' := isProperClosedConvex_iff.mp hr
  have hxk := plada_traj_mem_effDom htraj hx0 k
  have hxk1 := plada_traj_mem_effDom htraj hx0 (k + 1)
  have huk := plada_traj_u_mem htraj hu0 k
  have hlamk := plada_traj_lam_eq htraj hlam0 k
  have hstep := (isPLADATrajectory_iff P hp wSeq).mp htraj k
  have hL0 : (pplLagrangian P hp.alpha hp.beta wk.x wk.u wk.z wk.lam wk.mu).toReal =
      pplSmooth P hp.alpha hp.beta wk.x wk.u wk.z wk.lam wk.mu + (P.r wk.x).toReal := by
    rw [pplLagrangian_def,
      EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
        (mem_effDom_iff.mp hxk) (hr'.1.ne_bot wk.x),
      EReal.toReal_coe]
  have hL1 : (pplLagrangian P hp.alpha hp.beta wk1.x wk1.u wk1.z wk1.lam wk1.mu).toReal =
      reducedPplSmooth P hp.alpha hp.beta wk1.x wk1.u wk1.lam wk1.mu + (P.r wk1.x).toReal := by
    rw [pplLagrangian_def, hstep.2.2.2.2, pplSmooth_optZ_eq_reduced P halpha.ne' hab,
      EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
        (mem_effDom_iff.mp hxk1) (hr'.1.ne_bot wk1.x),
      EReal.toReal_coe]
  have hz_ge : reducedPplSmooth P hp.alpha hp.beta wk.x wk.u wk.lam wk.mu ≤
      pplSmooth P hp.alpha hp.beta wk.x wk.u wk.z wk.lam wk.mu := by
    rw [pplSmooth_eq_reduced_add_sq P halpha.ne' hab]
    linarith [mul_nonneg (half_pos halpha).le (sq_nonneg ‖wk.z - optZ hp.alpha wk.lam wk.mu‖)]
  have hp1 := lem_one_iter_ppl_part1 hr hLf htraj hxk hxk1 huk
  have hp2 := lem_one_iter_ppl_part2 hMg htraj hxk hxk1 hlamk
  dsimp only at hp2
  dsimp only [wk, wk1, rho] at hL0 hL1 hz_ge ⊢
  have hexp1 : -((1 / 2) * (1 / hp.eta - Lf - 3 * rhoParam hp.alpha hp.beta * Mg ^ 2)) *
      ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 =
      -((1 / 2) * (1 / hp.eta - Lf)) * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
        (1 / 2) * (3 * rhoParam hp.alpha hp.beta * Mg ^ 2 *
          ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2) := by ring
  have hexp2 : ((1 / 2) * (1 / hp.tau - 3 * rhoParam hp.alpha hp.beta)) *
      ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 =
      (1 / (2 * hp.tau)) * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 -
        (1 / 2) * (3 * rhoParam hp.alpha hp.beta * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) := by ring
  rw [hL1, hL0, hexp1, hexp2]
  linarith

/-- Primal subgradient inclusion and norm error bound for nonsmooth PLADA
(`lem_upper_bound_primal_gradient_plada`, `arxiv.tex:908-916`): under `IsProperClosedConvex P.r`,
`HasLipschitzGradF P Lf`, `HasBoundedDom P Dx`, and `HasBoundedSubgradG P Mg` (with no `C¹`
smoothness assumption on `P.g`), there exists a limiting subgradient
`zetaX ∈ ∂_x ℒ_{αβ}(w_{k+1})` such that `‖(zetaX, pladaUProjGrad wSeq k, 0)‖` satisfies the
exact `d1 * (‖x_{k+1} - x_k‖ + ‖u_{k+1} - u_k‖) + (Mg + 1) * δ_k` bound. -/
theorem lem_upper_bound_primal_gradient_plada {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Dx Mg : ℝ} {hp : PLADAParams Lf Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hDx : HasBoundedDom P Dx) (hMg : HasBoundedSubgradG P Mg)
    (htraj : IsPLADATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (k : ℕ) :
    let wk := wSeq k
    let wk1 := wSeq (k + 1)
    let rho := rhoParam hp.alpha hp.beta
    let d1 := max (Lf + 1 / hp.eta + rho * (Mg ^ 2 + Mg)) (rho * (Mg + 1) + 1 / hp.tau)
    0 < d1 ∧
      (∃ zetaX : EuclideanSpace ℝ (Fin n),
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) zetaX ∈
          VariationalAnalysis.limitingSubdiff
            (fun x ↦ pplLagrangian P hp.alpha hp.beta x wk1.u wk1.z wk1.lam wk1.mu) wk1.x ∧
        Real.sqrt (‖zetaX‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2) ≤
          d1 * (‖wk1.x - wk.x‖ + ‖wk1.u - wk.u‖) + (Mg + 1) * pladaDelta hp.kappa k) := by
  dsimp only
  set wk := wSeq k
  set wk1 := wSeq (k + 1)
  set rho := rhoParam hp.alpha hp.beta
  set delta := pladaDelta hp.kappa k
  set d1 := max (Lf + 1 / hp.eta + rho * (Mg ^ 2 + Mg)) (rho * (Mg + 1) + 1 / hp.tau)
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hr' := isProperClosedConvex_iff.mp hr
  have hLf' := hasLipschitzGradF_iff.mp hLf
  have hDx' := hasBoundedDom_iff.mp hDx
  have hMg' := hasBoundedSubgradG_iff.mp hMg
  have hLf_pos : 0 < Lf := hLf'.1
  have hMg_pos : 0 < Mg := hMg'.1
  have heta := hp.eta_pos
  have hd1 : 0 < d1 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hxk := plada_traj_mem_effDom htraj hx0 k
  have hxk1 := plada_traj_mem_effDom htraj hx0 (k + 1)
  have hlamk := plada_traj_lam_eq htraj hlam0 k
  have hstep := (isPLADATrajectory_iff P hp wSeq).mp htraj k
  set psi : EuclideanSpace ℝ (Fin n) → EReal :=
    fun x ↦ pplLagrangian P hp.alpha hp.beta x wk1.u wk1.z wk1.lam wk1.mu
  have hpsi_ne_bot : ∀ x, psi x ≠ ⊥ := fun x ↦ by
    dsimp only [psi]; rw [pplLagrangian_def]
    exact EReal.add_ne_bot_iff.mpr
      ⟨EReal.coe_ne_bot (pplSmooth P hp.alpha hp.beta x wk1.u wk1.z wk1.lam wk1.mu),
        hr'.1.ne_bot x⟩
  have hpsi_toReal : ∀ x ∈ effDom P.r, (psi x).toReal =
      pplSmooth P hp.alpha hp.beta x wk1.u wk1.z wk1.lam wk1.mu + (P.r x).toReal := fun x hx ↦ by
    simp only [psi, pplLagrangian_def]
    rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
      (mem_effDom_iff.mp hx) (hr'.1.ne_bot x), EReal.toReal_coe]
  set Lk : ℝ := (Lf + 1 / hp.eta) * ‖wk1.x - wk.x‖ + Mg * ‖wk1.lam - wk.lam‖
  set Kquad : ℝ := (1 / 2) * (Lf + 1 / hp.eta)
  have hLk_nn : 0 ≤ Lk := by positivity
  have hpsi_lb : ∀ x ∈ effDom P.r,
      (psi wk1.x).toReal - Lk * ‖x - wk1.x‖ - Kquad * ‖x - wk1.x‖ ^ 2 ≤ (psi x).toReal := by
    intro x hx
    have hle_er := hstep.1 (Set.mem_univ x)
    change pladaXSubprobObj P hp.eta wk.x wk.lam wk1.x ≤
      pladaXSubprobObj P hp.eta wk.x wk.lam x at hle_er
    rw [pladaXSubprobObj_def, pladaXSubprobObj_def] at hle_er
    have hrx_coe : ((P.r x).toReal : EReal) = P.r x :=
      EReal.coe_toReal (mem_effDom_iff.mp hx) (hr'.1.ne_bot x)
    have hrx1_coe : ((P.r wk1.x).toReal : EReal) = P.r wk1.x :=
      EReal.coe_toReal (mem_effDom_iff.mp hxk1) (hr'.1.ne_bot wk1.x)
    rw [← hrx1_coe, ← hrx_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_er
    have hr_diff : -⟪∇ P.f wk.x, x - wk1.x⟫_ℝ - ⟪wk.lam, P.g x - P.g wk1.x⟫_ℝ -
        (1 / (2 * hp.eta)) * (‖x - wk.x‖ ^ 2 - ‖wk1.x - wk.x‖ ^ 2) ≤
        (P.r x).toReal - (P.r wk1.x).toReal := by
      rw [inner_sub_right, inner_sub_right]; linarith
    have hnorm_id : ‖x - wk.x‖ ^ 2 - ‖wk1.x - wk.x‖ ^ 2 =
        ‖x - wk1.x‖ ^ 2 + 2 * ⟪x - wk1.x, wk1.x - wk.x⟫_ℝ := by
      rw [show x - wk.x = (x - wk1.x) + (wk1.x - wk.x) by abel, norm_add_sq_real]; ring
    have hf_lb := convex_descent_of_hasGradientAt (convex_effDom hr) hxk1 hx
      (fun z hz ↦ by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]
        exact (hasGradientAt_iff_hasFDerivAt.mp (hLf'.2.1 z hz).hasGradientAt).neg)
      (fun z hz z' hz' ↦ by
        rw [show -∇ P.f z - -∇ P.f z' = -(∇ P.f z - ∇ P.f z') by abel, norm_neg]
        exact hLf'.2.2 z hz z' hz')
    rw [Pi.neg_apply, Pi.neg_apply, inner_neg_left, sub_neg_eq_add, sub_neg_eq_add] at hf_lb
    have hpsi_diff : (psi x).toReal - (psi wk1.x).toReal =
        (P.f x - P.f wk1.x) + ⟪wk1.lam, P.g x - P.g wk1.x⟫_ℝ +
          ((P.r x).toReal - (P.r wk1.x).toReal) := by
      have hin : ⟪wk1.lam, P.g x + wk1.u - wk1.z⟫_ℝ -
          ⟪wk1.lam, P.g wk1.x + wk1.u - wk1.z⟫_ℝ = ⟪wk1.lam, P.g x - P.g wk1.x⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      rw [hpsi_toReal x hx, hpsi_toReal wk1.x hxk1, pplSmooth_def, pplSmooth_def]
      linarith
    have hcomb : (psi x).toReal - (psi wk1.x).toReal ≥
        ⟪∇ P.f wk1.x - ∇ P.f wk.x - (1 / hp.eta) • (wk1.x - wk.x), x - wk1.x⟫_ℝ +
          ⟪wk1.lam - wk.lam, P.g x - P.g wk1.x⟫_ℝ - Kquad * ‖x - wk1.x‖ ^ 2 := by
      rw [hpsi_diff, inner_sub_left, inner_sub_left, real_inner_smul_left,
        inner_sub_left wk1.lam wk.lam]
      have heta_eq : (1 / (2 * hp.eta)) * (‖x - wk.x‖ ^ 2 - ‖wk1.x - wk.x‖ ^ 2) =
          (1 / (2 * hp.eta)) * ‖x - wk1.x‖ ^ 2 +
            (1 / hp.eta) * ⟪wk1.x - wk.x, x - wk1.x⟫_ℝ := by
        rw [hnorm_id, real_inner_comm (x - wk1.x) (wk1.x - wk.x)]; field_simp [heta.ne']
      dsimp only [Kquad]
      dsimp only [wk, wk1] at hr_diff hf_lb hpsi_diff heta_eq ⊢
      have hhalf_eta : (1 / 2 : ℝ) * (Lf + 1 / hp.eta) * ‖x - (wSeq (k + 1)).x‖ ^ 2 =
          (Lf / 2) * ‖x - (wSeq (k + 1)).x‖ ^ 2 +
            (1 / (2 * hp.eta)) * ‖x - (wSeq (k + 1)).x‖ ^ 2 := by ring
      linarith
    have hvec_n : ‖∇ P.f wk1.x - ∇ P.f wk.x - (1 / hp.eta) • (wk1.x - wk.x)‖ ≤
        (Lf + 1 / hp.eta) * ‖wk1.x - wk.x‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr heta.le)]
      linarith [hLf'.2.2 _ hxk1 _ hxk]
    have hcs1 : -(Lf + 1 / hp.eta) * ‖wk1.x - wk.x‖ * ‖x - wk1.x‖ ≤
        ⟪∇ P.f wk1.x - ∇ P.f wk.x - (1 / hp.eta) • (wk1.x - wk.x), x - wk1.x⟫_ℝ := by
      have habs := abs_real_inner_le_norm
        (∇ P.f wk1.x - ∇ P.f wk.x - (1 / hp.eta) • (wk1.x - wk.x)) (x - wk1.x)
      have hneg := neg_le_abs
        ⟪∇ P.f wk1.x - ∇ P.f wk.x - (1 / hp.eta) • (wk1.x - wk.x), x - wk1.x⟫_ℝ
      have hmul := mul_le_mul_of_nonneg_right hvec_n (norm_nonneg (x - wk1.x))
      nlinarith
    have hcs2 : -(Mg * ‖wk1.lam - wk.lam‖) * ‖x - wk1.x‖ ≤
        ⟪wk1.lam - wk.lam, P.g x - P.g wk1.x⟫_ℝ := by
      have habs := abs_real_inner_le_norm (wk1.lam - wk.lam) (P.g x - P.g wk1.x)
      have hmul := mul_le_mul_of_nonneg_left (hMg'.2.2.2.2 _ hx _ hxk1)
        (norm_nonneg (wk1.lam - wk.lam))
      nlinarith [neg_le_abs ⟪wk1.lam - wk.lam, P.g x - P.g wk1.x⟫_ℝ]
    dsimp only [Lk]; linarith
  let epsFn : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  let h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦
    Lk * Real.sqrt (‖x - wk1.x‖ ^ 2 + (epsFn j) ^ 4) + (Kquad + 1 / 2) * ‖x - wk1.x‖ ^ 2
  let gradH : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun j x ↦
    (Lk / Real.sqrt (‖x - wk1.x‖ ^ 2 + (epsFn j) ^ 4)) • (x - wk1.x) +
      (2 * Kquad + 1) • (x - wk1.x)
  have heps_pos : ∀ j : ℕ, 0 < epsFn j := fun j ↦ by dsimp only [epsFn]; positivity
  have hgrad_h : ∀ j x, HasFDerivAt (h j)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradH j x)) x := fun j x ↦ by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - wk1.x‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • (x - wk1.x))) x :=
      hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_norm_sq_sub wk1.x x)
    have hs_pos : 0 < Real.sqrt (‖x - wk1.x‖ ^ 2 + (epsFn j) ^ 4) :=
      Real.sqrt_pos.mpr (by have he := heps_pos j; positivity)
    convert ((hsq.add_const ((epsFn j) ^ 4)).sqrt (by have he := heps_pos j; positivity)
      |>.const_mul Lk).add (hsq.const_mul (Kquad + 1 / 2)) using 1
    ext z
    simp only [gradH, add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left, real_inner_smul_left, smul_eq_mul]
    field_simp [hs_pos.ne']
  have hlsc : ∀ j : ℕ, LowerSemicontinuousOn (fun x ↦ (psi x).toReal + h j x) (effDom P.r) :=
    fun j x hx a ha ↦ by
      set eps0 : ℝ := ((psi x).toReal + h j x - a) / 3
      have heps0 : 0 < eps0 := by dsimp only [eps0]; linarith
      have hs_cont : ContinuousWithinAt
          (fun y ↦ pplSmooth P hp.alpha hp.beta y wk1.u wk1.z wk1.lam wk1.mu) (effDom P.r) x := by
        simp only [pplSmooth_def]
        exact ((((hLf'.2.1 x hx).continuousAt.continuousWithinAt.add
          (continuousWithinAt_const.inner
            (((hMg'.2.1 x hx).add continuousWithinAt_const).sub continuousWithinAt_const))).add
            continuousWithinAt_const).add continuousWithinAt_const).sub continuousWithinAt_const
      have hsh_cont : ContinuousWithinAt
          (fun y ↦ pplSmooth P hp.alpha hp.beta y wk1.u wk1.z wk1.lam wk1.mu + h j y)
          (effDom P.r) x :=
        hs_cont.add (hgrad_h j x).continuousAt.continuousWithinAt
      have hsh_lt : pplSmooth P hp.alpha hp.beta x wk1.u wk1.z wk1.lam wk1.mu + h j x - eps0 <
          pplSmooth P hp.alpha hp.beta x wk1.u wk1.z wk1.lam wk1.mu + h j x := by linarith
      have hrx_lt : (((P.r x).toReal - eps0 : ℝ) : EReal) < P.r x := by
        have hx_coe : ((P.r x).toReal : EReal) = P.r x :=
          EReal.coe_toReal (mem_effDom_iff.mp hx) (hr'.1.ne_bot x)
        conv_rhs => rw [← hx_coe]
        rw [EReal.coe_lt_coe_iff]; linarith
      filter_upwards [hsh_cont.tendsto.eventually (Ioi_mem_nhds hsh_lt),
        (hr'.2.1 x _ hrx_lt).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with y hshy hry hy
      have hy_coe : ((P.r y).toReal : EReal) = P.r y :=
        EReal.coe_toReal (mem_effDom_iff.mp hy) (hr'.1.ne_bot y)
      rw [← hy_coe] at hry
      have hry' : (P.r x).toReal - eps0 < (P.r y).toReal := EReal.coe_lt_coe_iff.mp hry
      have hpsi_x := hpsi_toReal x hx
      have hpsi_y := hpsi_toReal y hy
      dsimp only [eps0] at hshy hry' ⊢; linarith
  choose xSeq hxSeq_mem hxSeq_min using fun j ↦ (hlsc j).exists_isMinOn hDx'.1 hDx'.2.1
  have hpsi_top_iff : ∀ x, x ∈ effDom P.r → psi x ≠ ⊤ := fun x hx ↦ by
    dsimp only [psi]
    rw [pplLagrangian_def]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (mem_effDom_iff.mp hx)
  have hmin_univ : ∀ j : ℕ, IsMinOn (fun y ↦ psi y + (h j y : EReal)) Set.univ (xSeq j) :=
    fun j y _ ↦ by
      change psi (xSeq j) + (h j (xSeq j) : EReal) ≤ psi y + (h j y : EReal)
      by_cases hy : y ∈ effDom P.r
      · rw [← EReal.coe_toReal (hpsi_top_iff _ (hxSeq_mem j)) (hpsi_ne_bot _),
          ← EReal.coe_toReal (hpsi_top_iff _ hy) (hpsi_ne_bot _),
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hxSeq_min j hy
      · have hrx : P.r y = ⊤ := by simpa [mem_effDom_iff] using hy
        have hpy : psi y = ⊤ := by dsimp only [psi]; rw [pplLagrangian_def, hrx, EReal.coe_add_top]
        rw [hpy, EReal.top_add_coe]
        exact le_top
  have hfrechet : ∀ j : ℕ,
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-gradH j (xSeq j)) ∈
        VariationalAnalysis.frechetSubdiff psi (xSeq j) := fun j ↦ by
    have hbot : psi (xSeq j) + (h j (xSeq j) : EReal) ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨hpsi_ne_bot _, EReal.coe_ne_bot _⟩
    have htop : psi (xSeq j) + (h j (xSeq j) : EReal) ≠ ⊤ :=
      EReal.add_ne_top (hpsi_top_iff _ (hxSeq_mem j)) (EReal.coe_ne_top _)
    have h0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ∈
        VariationalAnalysis.frechetSubdiff (fun y ↦ psi y + (h j y : EReal)) (xSeq j) :=
      VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin hbot htop
        ((hmin_univ j).isLocalMin Filter.univ_mem)
    rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (f := psi) (ξ := 0) (hgrad_h j (xSeq j)), zero_sub, ← map_neg] at h0
    exact h0
  have hw_h : ∀ j : ℕ, h j wk1.x = Lk * (epsFn j) ^ 2 := fun j ↦ by
    have he := heps_pos j
    have hsq : Real.sqrt ((epsFn j) ^ 4) = (epsFn j) ^ 2 := by
      rw [show (epsFn j) ^ 4 = ((epsFn j) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    simp only [h, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, mul_zero, add_zero, hsq]
  have hmin_ineq : ∀ j : ℕ, (psi (xSeq j)).toReal + h j (xSeq j) ≤ (psi wk1.x).toReal + h j wk1.x :=
    fun j ↦ hxSeq_min j hxk1
  have hdist_sq : ∀ j : ℕ, (1 / 2) * ‖xSeq j - wk1.x‖ ^ 2 ≤ Lk * (epsFn j) ^ 2 := fun j ↦ by
    have hle_up := hmin_ineq j
    have hle_lo := hpsi_lb (xSeq j) (hxSeq_mem j)
    have hsqrt_ge : ‖xSeq j - wk1.x‖ ≤ Real.sqrt (‖xSeq j - wk1.x‖ ^ 2 + (epsFn j) ^ 4) :=
      Real.le_sqrt_of_sq_le (by linarith [pow_nonneg (heps_pos j).le 4])
    have hLk_diff : 0 ≤ Lk * Real.sqrt (‖xSeq j - wk1.x‖ ^ 2 + (epsFn j) ^ 4) -
        Lk * ‖xSeq j - wk1.x‖ := by
      rw [← mul_sub]
      exact mul_nonneg hLk_nn (sub_nonneg.mpr hsqrt_ge)
    have hj_eq : h j (xSeq j) =
        Lk * Real.sqrt (‖xSeq j - wk1.x‖ ^ 2 + (epsFn j) ^ 4) +
          (Kquad + 1 / 2) * ‖xSeq j - wk1.x‖ ^ 2 := rfl
    rw [hw_h j, hj_eq] at hle_up
    linarith
  have hgrad_bd : ∀ j : ℕ,
      ‖-gradH j (xSeq j)‖ ≤ Lk + (2 * Kquad + 1) * ‖xSeq j - wk1.x‖ := fun j ↦ by
    rw [norm_neg]
    set s := Real.sqrt (‖xSeq j - wk1.x‖ ^ 2 + (epsFn j) ^ 4)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by have he := heps_pos j; positivity)
    have hs_ge : ‖xSeq j - wk1.x‖ ≤ s :=
      Real.le_sqrt_of_sq_le (by linarith [pow_nonneg (heps_pos j).le 4])
    have h1 : ‖(Lk / s) • (xSeq j - wk1.x)‖ ≤ Lk := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hLk_nn hs_pos.le), div_mul_eq_mul_div,
        div_le_iff₀ hs_pos]
      exact mul_le_mul_of_nonneg_left hs_ge hLk_nn
    have h2 : ‖(2 * Kquad + 1) • (xSeq j - wk1.x)‖ = (2 * Kquad + 1) * ‖xSeq j - wk1.x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    change ‖(Lk / s) • (xSeq j - wk1.x) + (2 * Kquad + 1) • (xSeq j - wk1.x)‖ ≤ _
    linarith [norm_add_le ((Lk / s) • (xSeq j - wk1.x)) ((2 * Kquad + 1) • (xSeq j - wk1.x))]
  set R : ℝ := Lk + (2 * Kquad + 1) * Real.sqrt (2 * Lk)
  have hball : ∀ j : ℕ, -gradH j (xSeq j) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    fun j ↦ by
      have he1 : epsFn j ≤ 1 := by
        dsimp only [epsFn]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      have he2 : (epsFn j) ^ 2 ≤ 1 := by nlinarith [heps_pos j]
      have hx_unif : ‖xSeq j - wk1.x‖ ≤ Real.sqrt (2 * Lk) :=
        Real.le_sqrt_of_sq_le (by nlinarith [hdist_sq j])
      have hmul : (2 * Kquad + 1) * ‖xSeq j - wk1.x‖ ≤ (2 * Kquad + 1) * Real.sqrt (2 * Lk) :=
        mul_le_mul_of_nonneg_left hx_unif (by positivity)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hgrad_bd j).trans (add_le_add_right hmul Lk)
  obtain ⟨zetaX, _, φ, hφ, hzeta_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq hball
  have heps_tend : Tendsto epsFn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_norm_sq_tend : Tendsto (fun j ↦ ‖xSeq j - wk1.x‖ ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun j ↦ 2 * Lk * (epsFn j) ^ 2) atTop (𝓝 (2 * Lk * 0 ^ 2)) :=
      tendsto_const_nhds.mul (heps_tend.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hrhs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun j ↦ sq_nonneg _) (fun j ↦ by linarith [hdist_sq j])
  have hx_norm_tend : Tendsto (fun j ↦ ‖xSeq j - wk1.x‖) atTop (𝓝 0) := by
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hx_norm_sq_tend
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hrt
  have hpsi_tend : Tendsto (fun j ↦ (psi (xSeq j)).toReal) atTop (𝓝 (psi wk1.x).toReal) := by
    have hlo : Tendsto (fun j ↦ (psi wk1.x).toReal - Lk * ‖xSeq j - wk1.x‖ -
        Kquad * ‖xSeq j - wk1.x‖ ^ 2) atTop (𝓝 ((psi wk1.x).toReal - Lk * 0 - Kquad * 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hx_norm_tend)).sub
        (tendsto_const_nhds.mul hx_norm_sq_tend)
    have hhi : Tendsto (fun j ↦ (psi wk1.x).toReal + Lk * (epsFn j) ^ 2) atTop
        (𝓝 ((psi wk1.x).toReal + Lk * 0 ^ 2)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (heps_tend.pow 2))
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hlo hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun j ↦ hpsi_lb _ (hxSeq_mem j))
      fun j ↦ ?_
    have hle_up := hmin_ineq j
    have hj_nn : 0 ≤ h j (xSeq j) := by dsimp only [h]; positivity
    rw [hw_h j] at hle_up; linarith
  have hlim_sub : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) zetaX ∈
      VariationalAnalysis.limitingSubdiff psi wk1.x := by
    rw [VariationalAnalysis.mem_limitingSubdiff_iff]
    exact ⟨hpsi_ne_bot wk1.x, hpsi_top_iff _ hxk1, fun m ↦ xSeq (φ m),
      fun m ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-gradH (φ m) (xSeq (φ m))),
      fun m ↦ hfrechet (φ m), (tendsto_iff_norm_sub_tendsto_zero.mpr hx_norm_tend).comp
        hφ.tendsto_atTop, hpsi_tend.comp hφ.tendsto_atTop,
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.tendsto zetaX).comp
        hzeta_lim⟩
  have hzeta_le_Lk : ‖zetaX‖ ≤ Lk := by
    have hlim_rhs : Tendsto (fun m ↦ Lk + (2 * Kquad + 1) * ‖xSeq (φ m) - wk1.x‖)
        atTop (𝓝 (Lk + (2 * Kquad + 1) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (hx_norm_tend.comp hφ.tendsto_atTop))
    simp only [mul_zero, add_zero] at hlim_rhs
    exact le_of_tendsto_of_tendsto hzeta_lim.norm hlim_rhs
      (Eventually.of_forall fun m ↦ hgrad_bd (φ m))
  have hdelta : 0 ≤ delta := by
    dsimp only [delta]; rw [pladaDelta_def]; exact div_nonneg hp.kappa_pos.le (by positivity)
  have hmu_norm : ‖wk1.mu - wk.mu‖ ≤ delta := by
    have hhalf := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by linarith [(plada_mu_relations htraj k).2.1] : ‖wk1.mu - wk.mu‖ ^ 2 ≤ (delta / 2) ^ 2)
    linarith
  have hlam_norm : ‖wk1.lam - wk.lam‖ ≤
      rho * Mg * ‖wk1.x - wk.x‖ + rho * ‖wk1.u - wk.u‖ + delta := by
    rw [optLambda_def] at hlamk
    have hsplit : wk1.lam - wk.lam =
        (wk1.mu - wk.mu) + rho • (P.g wk1.x - P.g wk.x) + rho • (wk1.u - wk.u) := by
      rw [hstep.2.2.2.1, hlamk]; dsimp only [rho]; module
    have htri := (norm_add_le ((wk1.mu - wk.mu) + rho • (P.g wk1.x - P.g wk.x))
      (rho • (wk1.u - wk.u))).trans
      (add_le_add (norm_add_le (wk1.mu - wk.mu) (rho • (P.g wk1.x - P.g wk.x))) le_rfl)
    rw [← hsplit, norm_smul, norm_smul, Real.norm_of_nonneg hrho.le] at htri
    nlinarith [hMg'.2.2.2.2 _ hxk1 _ hxk]
  have hres1 : ‖zetaX‖ ≤ (Lf + 1 / hp.eta + rho * Mg ^ 2) * ‖wk1.x - wk.x‖ +
      rho * Mg * ‖wk1.u - wk.u‖ + Mg * delta := by
    dsimp only [Lk] at hzeta_le_Lk; nlinarith
  have hres2 : ‖pladaUProjGrad wSeq k‖ ≤
      rho * Mg * ‖wk1.x - wk.x‖ + (rho + 1 / hp.tau) * ‖wk1.u - wk.u‖ + delta := by
    rw [pladaUProjGrad_def]
    have hproj := metricProj_nonnegOrthant_sub_bound (g1 := wk1.lam) hp.tau_pos hstep.2.1
    rw [norm_sub_rev (wSeq k).lam (wSeq (k + 1)).lam] at hproj
    dsimp only [wk, wk1] at hlam_norm ⊢; linarith
  have hsqrt : Real.sqrt (‖zetaX‖ ^ 2 + ‖pladaUProjGrad wSeq k‖ ^ 2) ≤
      d1 * (‖wk1.x - wk.x‖ + ‖wk1.u - wk.u‖) + (Mg + 1) * delta := by
    have h1 := real_sqrt_add_sq_le (norm_nonneg zetaX) (norm_nonneg (pladaUProjGrad wSeq k))
    have hmul_x := mul_le_mul_of_nonneg_right
      (le_max_left _ _ : Lf + 1 / hp.eta + rho * (Mg ^ 2 + Mg) ≤ d1) (norm_nonneg (wk1.x - wk.x))
    have hmul_u := mul_le_mul_of_nonneg_right
      (le_max_right _ _ : rho * (Mg + 1) + 1 / hp.tau ≤ d1) (norm_nonneg (wk1.u - wk.u))
    nlinarith
  exact ⟨hd1, zetaX, hlim_sub, hsqrt⟩

end PLADALemmas

end Papers.arxiv_2406_17107
